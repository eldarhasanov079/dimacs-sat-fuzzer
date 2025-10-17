"""
Minimal Greybox Fuzzer Implementation
Simple implementation of the canonical greybox fuzzing algorithm.
"""

from pathlib import Path
from typing import List, Set
import random
import subprocess
import tempfile


class TestInput:
    def __init__(self, content: str, coverage: Set[str] = None):
        self.content = content
        self.coverage = coverage or set()


class ExecutionResult:
    def __init__(
        self,
        returncode: int,
        stdout: str,
        stderr: str,
        timeout: bool,
        coverage: Set[str],
    ):
        self.returncode = returncode
        self.stdout = stdout
        self.stderr = stderr
        self.timeout = timeout
        self.coverage = coverage


class SimpleFuzzer:
    def __init__(self, sut_path: Path, seed_dir: Path, output_dir: Path, seed: int):
        self.sut_path = sut_path
        self.seed_dir = seed_dir
        self.output_dir = output_dir

        self.queue: List[TestInput] = []  # corpus queue
        self.observations: Set[str] = (
            set()
        )  # observed coverage, which is union of all observation.coverage seen so far
        self.iteration = 0

        random.seed(seed)
        self.output_dir.mkdir(exist_ok=True)
        self._initialize_corpus()

    def _initialize_corpus(self):
        """corpus = initial seed corpus"""
        # Simple approach: just load all seed files into queue
        # TODO: We can modularize this and allow different corpus loading strategies based on config
        for f in self.seed_dir.glob("*.cnf"):
            try:
                content = f.read_text().strip()
                if content:
                    self.queue.append(TestInput(content))
            except:
                continue

        # If no seeds found, we can just create a minimal hardcoded one
        if not self.queue:
            minimal_cnf = "p cnf 2 2\n1 2 0\n-1 -2 0\n"
            self.queue.append(TestInput(minimal_cnf))

    def fuzz_loop(self):
        """
        while notDone(observation, queue) do:
            candidate <- choose(queue, observation)
            mutated <- mutate(candidate, observation)
            observation <- eval(mutated)
            if isInteresting(observation, observations) then:
                queue <- queue ∪ mutated
                observations <- observations ∪ observation
            end if
        end while
        """
        while self._not_done():
            self.iteration += 1

            # candidate <- choose(queue, observation)
            candidate = self._choose()
            if not candidate:
                continue

            # mutated <- mutate(candidate, observation)
            # TODO: replace with option to generate instead of mutate
            mutated: TestInput = self._mutate(candidate)

            # run the SUT via runsat.sh to get an observation, which is an ExecutionResult
            observation: ExecutionResult = self._eval(mutated)

            # if isInteresting(observation, observations)
            if self._is_interesting(observation):
                # queue <- queue ∪ mutated
                mutated.coverage = observation.coverage
                self.queue.append(mutated)

                # observations <- observations ∪ observation
                self._update_observations(observation)

                # TODO: save interesting input to output_dir (and logic for output directory eviction management)

    def _not_done(self) -> bool:
        return True

    def _choose(self) -> TestInput:
        """candidate <- choose(queue, observation)"""
        if not self.queue:
            return None
        return random.choice(self.queue)

    # TODO: possibly replace this entire code chunk with a call to an external MutationStrategy class
    def _mutate(self, candidate: TestInput) -> TestInput:
        """mutated <- mutate(candidate, observation)"""
        lines = candidate.content.strip().split("\n")

        # Find clauses (non-header, non-comment lines)
        clauses = []
        header_idx = 0
        for i, line in enumerate(lines):
            line = line.strip()
            if line.startswith("p cnf"):
                header_idx = i
            elif line and not line.startswith("c"):
                clauses.append(line)

        if not clauses:
            return TestInput(candidate.content)

        # Simple mutation: flip a random literal
        mutated_clauses = clauses.copy()
        clause_idx = random.randint(0, len(mutated_clauses) - 1)
        literals = mutated_clauses[clause_idx].split()

        if literals and literals[-1] == "0":
            literals = literals[:-1]

        if literals:
            lit_idx = random.randint(0, len(literals) - 1)
            lit = literals[lit_idx]
            if lit.lstrip("-").isdigit():
                if lit.startswith("-"):
                    literals[lit_idx] = lit[1:]
                else:
                    literals[lit_idx] = "-" + lit
            mutated_clauses[clause_idx] = " ".join(literals) + " 0"

        # Rebuild content
        new_lines = lines[: header_idx + 1] + mutated_clauses
        return TestInput("\n".join(new_lines) + "\n")

    # Run the SUT via runsat.sh
    def _eval(self, input: TestInput) -> ExecutionResult:
        """observation <- eval(mutated)"""
        with tempfile.NamedTemporaryFile(mode="w", suffix=".cnf", delete=False) as f:
            f.write(input.content)
            input_file = f.name

        try:
            result = subprocess.run(
                ["bash", "./runsat.sh", input_file],
                capture_output=True,
                text=True,
                timeout=5.0,
                cwd=str(self.sut_path),
            )

            coverage = self._parse_coverage()

            return ExecutionResult(
                returncode=result.returncode,
                stdout=result.stdout,
                stderr=result.stderr,
                timeout=False,
                coverage=coverage,
            )
        except subprocess.TimeoutExpired:
            return ExecutionResult(-1, "", "TIMEOUT", True, set())
        finally:
            Path(input_file).unlink(missing_ok=True)

    # TODO: replace with gcovr library calls rather than invoking gcov via subprocess
    def _parse_coverage(self) -> Set[str]:
        """Parse gcov coverage data"""
        coverage = set()
        for gcda_file in self.sut_path.glob("*.gcda"):
            try:
                subprocess.run(
                    ["gcov", "-b", str(gcda_file.name)],
                    cwd=str(self.sut_path),
                    capture_output=True,
                    timeout=5,
                )

                base_name = gcda_file.stem
                for gcov_file in self.sut_path.glob(f"{base_name}.c.gcov"):
                    with open(gcov_file, "r") as f:
                        for line in f:
                            parts = line.split(":", 2)
                            if len(parts) >= 2:
                                exec_count = parts[0].strip()
                                line_num = parts[1].strip()
                                if exec_count.isdigit() and int(exec_count) > 0:
                                    coverage.add(f"{base_name}.c:{line_num}")
                    gcov_file.unlink(missing_ok=True)
            except:
                continue
        return coverage

    # TODO: write a better algorithm for determining interestingness
    def _is_interesting(self, observation: ExecutionResult) -> bool:
        """if isInteresting(observation, observations)"""
        return bool(observation.coverage - self.observations)

    def _update_observations(self, observation: ExecutionResult):
        """observations <- observations ∪ observation"""
        self.observations.update(observation.coverage)


def main():
    import sys

    if len(sys.argv) != 4:
        print(f"Usage: {sys.argv[0]} /path/to/SUT /path/to/inputs seed")
        sys.exit(1)

    sut_path = Path(sys.argv[1])
    seed_dir = Path(sys.argv[2])
    seed = int(sys.argv[3])
    output_dir = Path("fuzzed-tests")

    fuzzer = SimpleFuzzer(sut_path, seed_dir, output_dir, seed)

    try:
        fuzzer.fuzz_loop()
    except KeyboardInterrupt:
        print(f"Stopped after {fuzzer.iteration} iterations")
        print(f"Coverage: {len(fuzzer.observations)} lines")
        print(f"Queue size: {len(fuzzer.queue)}")


if __name__ == "__main__":
    main()
