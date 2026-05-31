"""
Structure-aware DIMACS mutators + occasional near-valid glitches & splicing

"""

import signal
import random
import subprocess
import tempfile
from pathlib import Path
from typing import List, Set, Type

from crash_handler import CrashHandler
from models import ExecutionResult, MutationStrategy, TestInput

INPUT_TIMEOUT = 2
from sabir_strategy import SabirStrategy
from eldar_strategy import EldarStrategy

strategy = SabirStrategy


class SimpleFuzzer:
    """
    :sut_path: Path to the system under test (SUT) directory
    :seed_dir: Directory containing initial seed inputs
    :seed: Random seed for reproducibility
    :corpus_size: Maximum size of the in-memory corpus.
    """

    def __init__(
        self,
        sut_path: Path,
        seed_dir: Path,
        seed: int,
        mutator: Type[MutationStrategy],
        corpus_size: int = 100,
    ):
        self.terminate = False
        signal.signal(signal.SIGTERM, self._termination_handler)
        self.sut_path = sut_path
        self.seed_dir = seed_dir
        self.corpus_size = corpus_size

        self.corpus: List[TestInput] = []
        self.coverage_count = {}
        self.iteration = 0

        self.rng = random.Random(seed)

        self.crash_handler = CrashHandler()
        self.mutator = mutator(self.rng)

        self.meta: dict[int, dict] = {}

        self.running_proc = None  # Track running subprocess

        self._initialize_corpus()

    def _termination_handler(self, signum, frame):
        self.terminate = True
        print(
            f"\nTermination signal received. Stopping after iteration {self.iteration}."
        )
        # If a subprocess is running, terminate it
        if self.running_proc and self.running_proc.poll() is None:
            try:
                self.running_proc.terminate()
            except Exception:
                pass

    def _initialize_corpus(self):
        for f in self.seed_dir.glob("*.cnf"):
            if self.terminate:
                break
            try:
                content = f.read_text()
                if not content:
                    continue
                ti = TestInput(content)
                result = self._eval(ti)
                if self.terminate:
                    break
                if self._looks_like_crash(result):
                    self.crash_handler.handle_crash(ti, result)

                ti.coverage = result.coverage
                if ti.coverage:
                    self._add_to_corpus(ti)
                    self.meta[id(ti)] = {
                        "bytes": len(ti.content.encode("utf-8")),
                        "last_gain": float(len(ti.coverage)),
                        "score": 1.0,
                    }
            except:
                continue

        if not self.corpus:
            minimal = "p cnf 2 2\n1 2 0\n-1 -2 0\n"
            ti = TestInput(minimal)
            result = self._eval(ti)

            if result.returncode != 0 and not result.timeout:
                self.crash_handler.handle_crash(ti, result)
            ti.coverage = result.coverage
            self._add_to_corpus(ti)
            self.meta[id(ti)] = {
                "bytes": len(ti.content.encode("utf-8")),
                "last_gain": float(len(ti.coverage)),
                "score": 1.0,
            }

    def _add_to_corpus(self, test_input: TestInput):
        """Add test input to corpus using a greedy coverage algorithm.
        If corpus is not full, just add it.
        If corpus is full, remove the "most redundant" test.
        TODO: We can change the pruning strategy later
        """

        if len(self.corpus) < self.corpus_size:
            self.corpus.append(test_input)
            for line in test_input.coverage:
                self.coverage_count[line] = self.coverage_count.get(line, 0) + 1
        else:
            new_lines = [
                line
                for line in test_input.coverage
                if self.coverage_count.get(line, 0) == 0
            ]

            for line in test_input.coverage:
                self.coverage_count[line] = self.coverage_count.get(line, 0) + 1

            min_loss = float("inf")
            min_idx = -1

            for i, old_test in enumerate(self.corpus):
                old_cov = old_test.coverage
                loss = sum(
                    1 for line in old_cov if self.coverage_count.get(line, 0) == 1
                )
                if loss < min_loss:
                    min_loss = loss
                    min_idx = i

            for line in test_input.coverage:
                self.coverage_count[line] -= 1
                if self.coverage_count[line] == 0:
                    del self.coverage_count[line]

            if len(new_lines) > min_loss:
                old_id = id(self.corpus[min_idx])
                if old_id in self.meta:
                    del self.meta[old_id]

                for line in self.corpus[min_idx].coverage:
                    self.coverage_count[line] -= 1
                    if self.coverage_count[line] == 0:
                        del self.coverage_count[line]

                self.corpus[min_idx] = test_input
                for line in test_input.coverage:
                    self.coverage_count[line] = self.coverage_count.get(line, 0) + 1

    def fuzz_loop(self):
        while not self.terminate:
            if self.iteration == 5000:
                print("Switching to EldarStrategy...")
                self.mutator = EldarStrategy(self.rng)
            self.iteration += 1

            parent = self._choose()
            if not parent:
                continue

            mutated: TestInput = self._mutate(parent)
            observation: ExecutionResult = self._eval(mutated)
            newcov_tag = ""
            crash_category = None
            is_new_crash = False
            if self._looks_like_crash(observation):
                is_new_crash, crash_category = self.crash_handler.handle_crash(
                    mutated, observation
                )

            if is_new_crash and not observation.timeout:
                newcov_tag = "✓ NEW_COV"
                mutated.coverage = observation.coverage
                self._add_to_corpus(mutated)

            status_parts = []
            if crash_category:
                status_parts.append(
                    f"CRASH:{crash_category}" + (" (new)" if is_new_crash else " (dup)")
                )
            if observation.timeout:
                status_parts.append("TIMEOUT")
            if newcov_tag:
                status_parts.append(newcov_tag)
            if not status_parts:
                status_parts.append("no new findings")

            total_crashes = sum(self.crash_handler.crash_counts.values())
            unique_types = len(self.crash_handler.crash_counts)
            print(
                f"[Iter {self.iteration}] {self.mutator.__class__.__name__} -> {' | '.join(status_parts)}"
            )
            print(
                f"  Stats: {total_crashes} crashes ({unique_types} types) | Coverage: {len(self.observations)} lines | Corpus: {len(self.corpus)}"
            )

            new_lines = [
                line
                for line in observation.coverage
                if self.coverage_count.get(line, 0) == 0
            ]
            last_gain = sum(1.0 / 1.0 for _ in new_lines)

            pm = self.meta.setdefault(
                id(parent),
                {
                    "bytes": len(parent.content.encode("utf-8")),
                    "last_gain": 0.0,
                    "score": 1.0,
                },
            )
            pm["last_gain"] = last_gain

    # TODO Do we really need this function?
    def _looks_like_crash(self, obs: ExecutionResult) -> bool:
        if obs.timeout:
            return True
        # t = (obs.stderr + "\n" + obs.stdout).lower()
        # if "addresssanitizer" in t or "asan" in t:
        #     return True
        # if "ubsanitizer" in t or "ubsan" in t or "runtime error" in t:
        #     return True
        # if "segmentation fault" in t or "segfault" in t or "abort trap" in t or "aborting" in t:
        #     return True
        # if obs.returncode != 0:
        #     return True
        return obs.returncode != 0 or obs.stderr

    # TODO: Implement selection strategy for the next candidate in the corpus for mutation
    def _choose(self) -> TestInput:
        if not self.corpus:
            return None

        # compute/update scores
        weights = []
        for ti in self.corpus:
            m = self.meta.get(id(ti))
            if not m:
                m = {
                    "bytes": len(ti.content.encode("utf-8")),
                    "last_gain": 1.0,
                    "score": 1.0,
                }
                self.meta[id(ti)] = m

            # rarity weighting: lines covered with low frequency are more valuable
            rarity_sum = 0.0
            for line in ti.coverage:
                freq = self.coverage_count.get(line, 1)
                rarity_sum += 1.0 / max(1, freq)
            # combine with last_gain and size penalty
            size_penalty = max(1.0, m["bytes"])
            score = (1.0 + rarity_sum + m.get("last_gain", 0.0)) / size_penalty
            # keep a smoother (EMA) to stabilise
            m["score"] = 0.7 * m.get("score", 1.0) + 0.3 * score
            weights.append(max(m["score"], 1e-9))

        # weighted sample
        chosen = self.rng.choices(self.corpus, weights=weights, k=1)[0]
        return chosen

    def _mutate(self, candidate: TestInput) -> TestInput:
        # 10% chance to splice with another random corpus member
        splice_text = None
        if self.corpus and self.rng.random() < 0.10:
            other = self.rng.choice(self.corpus)
            if other is not candidate:
                splice_text = other.content

        mutated_text = self.mutator.mutate(
            candidate.content, maybe_splice_text=splice_text
        )
        return TestInput(mutated_text)

    def _eval(self, test_input: TestInput) -> ExecutionResult:
        with tempfile.NamedTemporaryFile(mode="w", suffix=".cnf", delete=False) as tmp:
            tmp.write(test_input.content)
            tmp.flush()
            input_file = tmp.name

        try:
            self.running_proc = subprocess.Popen(
                ["./runsat.sh", input_file],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=False,
                cwd=str(self.sut_path),
            )
            try:
                proc = self.running_proc
                outs, errs = proc.communicate(timeout=INPUT_TIMEOUT + 1)
                returncode = proc.returncode
            except subprocess.TimeoutExpired:
                proc.terminate()
                try:
                    outs, errs = proc.communicate(timeout=0.5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    outs, errs = proc.communicate()
                return ExecutionResult(-1, "", "TIMEOUT", True, set())
            finally:
                self.running_proc = None

            # timeout returns 124 on SIGTERM, 137 on SIGKILL
            if returncode in (124, 137):
                return ExecutionResult(-1, "", "TIMEOUT", True, set())

            stdout = outs.decode(errors="ignore") if outs else ""
            stderr = errs.decode(errors="ignore") if errs else ""
            self._run_gcov()
            coverage = self._parse_coverage()
            return ExecutionResult(returncode, stdout, stderr, False, coverage)

        except Exception as e:
            return ExecutionResult(-1, "", f"ERROR: {e}", False, set())
        finally:
            try:
                Path(input_file).unlink(missing_ok=True)
            except Exception:
                pass

    def _run_gcov(self) -> None:
        """Generate gcov reports for source files in the target directory."""
        sources = [
            p.name
            for pattern in ("*.c", "*.cc")
            for p in self.sut_path.glob(pattern)
        ]
        if not sources:
            return

        try:
            subprocess.run(
                ["gcov", *sources],
                cwd=str(self.sut_path),
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                timeout=5,
                check=False,
            )
        except Exception:
            pass

    def _parse_coverage(self) -> Set[str]:
        """Parse gcov coverage data."""
        coverage = set()
        try:
            for gcov_file in self.sut_path.glob("*.gcov"):
                base_name = gcov_file.stem
                try:
                    with open(gcov_file, "r") as f:
                        for line in f:
                            if ":" in line:
                                parts = line.split(":", 2)
                                if len(parts) >= 2:
                                    exec_count = parts[0].strip()
                                    if exec_count.isdigit() and int(exec_count) > 0:
                                        line_num = parts[1].strip()
                                        coverage.add(f"{base_name}:{line_num}")
                except IOError:
                    continue
        except Exception:
            pass

        return coverage

    def _is_interesting(self, observation: ExecutionResult) -> bool:
        """Check if observation adds new coverage, i.e. if it otherwise expands the frontier of known coverage"""
        new_lines = [
            line
            for line in observation.coverage
            if self.coverage_count.get(line, 0) == 0
        ]
        return len(new_lines) > 0

    @property
    def observations(self) -> Set[str]:
        """Get current total coverage as union of all coverage in corpus"""
        return set(self.coverage_count.keys())


def main():
    import sys

    if len(sys.argv) != 4:
        print(f"Usage: {sys.argv[0]} /path/to/SUT /path/to/inputs seed")
        sys.exit(1)

    sut_path = Path(sys.argv[1])
    seed_dir = Path(sys.argv[2])
    seed = int(sys.argv[3])

    fuzzer = SimpleFuzzer(sut_path, seed_dir, seed, strategy)

    try:
        fuzzer.fuzz_loop()
    except KeyboardInterrupt:
        print(f"Stopped after {fuzzer.iteration} iterations")
        print(f"Coverage: {len(fuzzer.observations)} lines")
        print(f"corpus size: {len(fuzzer.corpus)}")
    # Remove sleep; cleanup is handled by signal and process management


if __name__ == "__main__":
    main()
