"""
Structure-aware DIMACS mutators + occasional near-valid glitches & splicing

"""

from pathlib import Path
from typing import List, Set
import random
import subprocess
import tempfile

from models import TestInput, ExecutionResult
from crash_handler import CrashHandler

INPUT_TIMEOUT = 20  



class MutationStrategy:
    def __init__(self, rng: random.Random):
        self.rng = rng

    def mutate(self, candidate_text: str, maybe_splice_text: str | None = None) -> str:
        lines = candidate_text.strip().split("\n")
        header_idx, header, clauses, comments = self._split_dimacs(lines)

        # we choose one from here at random
        op = self._weighted_choice({
            "flip_literal_sign": 0.18,
            "insert_literal":    0.10,
            "remove_literal":    0.09,
            "duplicate_clause":  0.07,
            "dedup_literals":    0.07,
            "unit_burst":        0.09,
            "fat_clause":        0.07,
            "inject_tautology":  0.06,
            "shuffle_clauses":   0.06,
            "header_nudge":      0.05,
            "header_glitch":     0.04,
            "splice":            0.04,
            "header_negative":   0.03,
            "header_huge":       0.03,
            "drop_terminator":   0.03,
            "literal_zero":      0.02,
            "empty_clause":      0.01,
        })

        if op == "splice" and maybe_splice_text:
            clauses = self._op_splice(clauses, maybe_splice_text)

        elif op == "flip_literal_sign":
            clauses = self._op_flip_literal_sign(clauses)

        elif op == "insert_literal":
            clauses = self._op_insert_literal(clauses, header)

        elif op == "remove_literal":
            clauses = self._op_remove_literal(clauses)

        elif op == "duplicate_clause":
            clauses = self._op_duplicate_clause(clauses)

        elif op == "dedup_literals":
            clauses = self._op_dedup_literals(clauses)

        elif op == "unit_burst":
            clauses = self._op_unit_burst(clauses)

        elif op == "fat_clause":
            clauses = self._op_fat_clause(clauses, header)

        elif op == "inject_tautology":
            clauses = self._op_inject_tautology(clauses, header)

        elif op == "shuffle_clauses":
            self.rng.shuffle(clauses)

        elif op == "header_nudge":
            header = self._op_header_nudge(header, clauses)

        elif op == "header_glitch":
            header = self._op_header_glitch(header, clauses)

        elif op == "header_negative":
            header = self._op_header_negative(header, clauses)

        elif op == "header_huge":
            header = self._op_header_huge(header, clauses)

        elif op == "drop_terminator":
            clauses = self._op_drop_terminator(clauses)

        elif op == "literal_zero":
            clauses = self._op_literal_zero(clauses)

        elif op == "empty_clause":
            clauses = self._op_empty_clause(clauses)

        rebuilt = []
        rebuilt.extend([f"c mutated op={op}"])
        if header_idx is not None:
            rebuilt.append(self._format_header(header))
        rebuilt.extend(clauses)
        if not rebuilt or not rebuilt[-1].endswith("\n"):
            return "\n".join(rebuilt) + "\n"
        return "\n".join(rebuilt)

    
    def _split_dimacs(self, lines):
        header_idx, header, clauses, comments = None, (0,0), [], []
        for i, raw in enumerate(lines):
            s = raw.strip()
            if not s:
                continue
            if s.startswith("c"):
                comments.append(s)
            elif s.startswith("p cnf"):
                header_idx = i
                parts = s.split()
                v = int(parts[2]) if len(parts) > 2 and parts[2].lstrip("-").isdigit() else 0
                c = int(parts[3]) if len(parts) > 3 and parts[3].lstrip("-").isdigit() else 0
                header = (v, c)
            else:
                clauses.append(s if s.endswith(" 0") or s.endswith("\t0") or s.endswith(" 0 ") else (s + " 0").replace(" 0 0", " 0"))
        return header_idx, header, clauses, comments

    def _format_header(self, header):
        v, c = header
        v = max(v, 0); c = max(c, 0)
        return f"p cnf {v} {c}"

    def _weighted_choice(self, table: dict[str, float]) -> str:
        keys, weights = zip(*table.items())
        return self.rng.choices(keys, weights=weights, k=1)[0]

    def _parse_clause(self, clause: str) -> list[int]:
        toks = [t for t in clause.strip().split() if t != "0"]
        lits = []
        for t in toks:
            if t.lstrip("-").isdigit():
                lits.append(int(t))
        return lits

    def _fmt_clause(self, lits: list[int]) -> str:
        return (" ".join(str(x) for x in lits) + " 0").strip()

    def _max_var_in(self, clauses: list[str]) -> int:
        m = 0
        for cl in clauses:
            for lit in self._parse_clause(cl):
                m = max(m, abs(lit))
        return m

    def _op_flip_literal_sign(self, clauses: list[str]) -> list[str]:
        if not clauses: return clauses
        i = self.rng.randrange(len(clauses))
        lits = self._parse_clause(clauses[i])
        if not lits: return clauses
        j = self.rng.randrange(len(lits))
        lits[j] = -lits[j]
        clauses[i] = self._fmt_clause(lits)
        return clauses

    def _op_insert_literal(self, clauses, header):
        if not clauses: return clauses
        i = self.rng.randrange(len(clauses))
        lits = self._parse_clause(clauses[i])
        V, _ = header
        maxv = max(V, self._max_var_in(clauses), 1)
        newv = self.rng.randint(1, max(1, min(maxv * 2, maxv + 16)))
        if self.rng.random() < 0.5: newv = -newv
        lits.append(newv)
        clauses[i] = self._fmt_clause(lits)
        return clauses

    def _op_remove_literal(self, clauses):
        if not clauses: return clauses
        i = self.rng.randrange(len(clauses))
        lits = self._parse_clause(clauses[i])
        if not lits: return clauses
        j = self.rng.randrange(len(lits))
        del lits[j]
        clauses[i] = self._fmt_clause(lits)
        return clauses

    def _op_duplicate_clause(self, clauses):
        if not clauses: return clauses
        i = self.rng.randrange(len(clauses))
        clauses.insert(self.rng.randrange(len(clauses)+1), clauses[i])
        return clauses

    def _op_dedup_literals(self, clauses):
        if not clauses: return clauses
        i = self.rng.randrange(len(clauses))
        lits = self._parse_clause(clauses[i])
        unique = []
        seen = set()
        for lit in lits:
            if lit not in seen:
                unique.append(lit); seen.add(lit)
        clauses[i] = self._fmt_clause(unique)
        return clauses

    def _op_unit_burst(self, clauses):
        if not clauses: return clauses
        k = max(1, len(clauses)//10)
        idxs = self.rng.sample(range(len(clauses)), k=min(k, len(clauses)))
        for i in idxs:
            lits = self._parse_clause(clauses[i])
            if lits:
                clauses[i] = self._fmt_clause([self.rng.choice(lits)])
        return clauses

    def _op_fat_clause(self, clauses, header):
        if not clauses: return clauses
        i = self.rng.randrange(len(clauses))
        lits = self._parse_clause(clauses[i])
        V, _ = header
        maxv = max(V, self._max_var_in(clauses), 1)
        target_len = min(len(lits) + self.rng.randint(5, 20), maxv + 5)
        while len(lits) < target_len:
            v = self.rng.randint(1, max(1, min(maxv * 2, maxv + 64)))
            if self.rng.random() < 0.5: v = -v
            lits.append(v)
        clauses[i] = self._fmt_clause(lits)
        return clauses

    def _op_inject_tautology(self, clauses, header):
        if not clauses: return clauses
        i = self.rng.randrange(len(clauses))
        lits = self._parse_clause(clauses[i])
        if not lits:
            v = self.rng.randint(1, max(1, self._max_var_in(clauses) or 1))
            lits = [v, -v]
        else:
            v = self.rng.choice([abs(x) for x in lits])
            lits.extend([v, -v])
        clauses[i] = self._fmt_clause(lits)
        return clauses

    def _op_header_nudge(self, header, clauses):
        V, C = header
        maxv = max(self._max_var_in(clauses), 1)
        V = max(1, maxv + self.rng.randint(-2, 2))
        C = max(0, len(clauses) + self.rng.randint(-2, 2))
        return (V, C)

    def _op_header_glitch(self, header, clauses):
        V, C = header
        maxv = max(self._max_var_in(clauses), 1)
        if self.rng.random() < 0.5:
            V = max(0, maxv - self.rng.randint(1, 3))   
        else:
            C = max(0, len(clauses) + self.rng.choice([-1, +1]))
        return (V, C)

    def _op_splice(self, target_clauses, other_text: str):
        _, _, other_clauses, _ = self._split_dimacs(other_text.strip().split("\n"))
        if not other_clauses or not target_clauses:
            return target_clauses
        k = max(1, len(target_clauses)//8)
        pick = self.rng.sample(other_clauses, k=min(k, len(other_clauses)))
        insert_at = self.rng.randrange(len(target_clauses)+1)
        return target_clauses[:insert_at] + pick + target_clauses[insert_at:]
    
    def _op_header_negative(self, header, clauses):
        V, C = header
        if self.rng.random() < 0.5:
            V = -self.rng.randint(1, 3)
        else:
            C = -self.rng.randint(1, 3)
        return (V, C)

    def _op_header_huge(self, header, clauses):
        V, C = header
        maxv = max(self._max_var_in(clauses), 1)
        V = max(V, maxv) * self.rng.choice([1000, 10000, 100000])
        C = max(1, len(clauses)) * self.rng.choice([1000, 10000, 100000])
        return (V, C)

    def _op_drop_terminator(self, clauses):
        if not clauses: return clauses
        i = self.rng.randrange(len(clauses))
        cl = clauses[i]
        if cl.endswith(" 0"):
            clauses[i] = cl[:-2]   
        elif cl.endswith("\t0"):
            clauses[i] = cl[:-2]
        return clauses

    def _op_literal_zero(self, clauses):
        if not clauses: return clauses
        i = self.rng.randrange(len(clauses))
        lits = self._parse_clause(clauses[i])
        lits.append(0)  
        clauses[i] = self._fmt_clause(lits) 
        return clauses

    def _op_empty_clause(self, clauses):
        if not clauses: return clauses
        i = self.rng.randrange(len(clauses))
        clauses[i] = "0"
        return clauses



class SimpleFuzzer:
    """
    :sut_path: Path to the system under test (SUT) directory
    :seed_dir: Directory containing initial seed inputs
    :seed: Random seed for reproducibility
    :corpus_size: Maximum size of the corpus; not the same as the 20 we keep for submission
    """

    def __init__(self, sut_path: Path, seed_dir: Path, seed: int, corpus_size: int = 100):
        print("[DEBUG] Running enhanced SimpleFuzzer with MutationStrategy v2")
        self.sut_path = sut_path
        self.seed_dir = seed_dir
        self.corpus_size = corpus_size

        self.corpus: List[TestInput] = []
        self.coverage_count = {}
        self.iteration = 0

        self.rng = random.Random(seed)
        random.seed(seed) 
        self.crash_handler = CrashHandler()
        self.mutator = MutationStrategy(self.rng)

        self.meta: dict[int, dict] = {}

        self._initialize_corpus()

    def _initialize_corpus(self):
        for f in self.seed_dir.glob("*.cnf"):
            try:
                content = f.read_text()
                if not content:
                    continue
                ti = TestInput(content)
                result = self._eval(ti)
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
                for line in self.corpus[min_idx].coverage:
                    self.coverage_count[line] -= 1
                    if self.coverage_count[line] == 0:
                        del self.coverage_count[line]

                self.corpus[min_idx] = test_input
                for line in test_input.coverage:
                    self.coverage_count[line] = self.coverage_count.get(line, 0) + 1

    def fuzz_loop(self):
        while self._not_done():
            self.iteration += 1

            parent = self._choose()
            if not parent:
                continue

            mutated: TestInput = self._mutate(parent)
            observation: ExecutionResult = self._eval(mutated)

            if self._looks_like_crash(observation):
                self.crash_handler.handle_crash(mutated, observation)

            new_lines = [line for line in observation.coverage if self.coverage_count.get(line, 0) == 0]
            last_gain = sum(1.0 / 1.0 for _ in new_lines)  

            if self._is_interesting(observation):
                mutated.coverage = observation.coverage
                self._add_to_corpus(mutated)

            pm = self.meta.setdefault(id(parent), {
                "bytes": len(parent.content.encode("utf-8")),
                "last_gain": 0.0,
                "score": 1.0
            })
            pm["last_gain"] = last_gain


    def _looks_like_crash(self, obs: ExecutionResult) -> bool:
        if obs.timeout:
            return True
        t = (obs.stderr + "\n" + obs.stdout).lower()
        if "addresssanitizer" in t or "asan" in t:
            return True
        if "ubsanitizer" in t or "ubsan" in t or "runtime error" in t:
            return True
        if "segmentation fault" in t or "segfault" in t or "abort trap" in t or "aborting" in t:
            return True
        if obs.returncode != 0:
            return True
        return False



    def _not_done(self) -> bool:
        return True

    # TODO: Implement selection strategy for the next candidate in the corpus for mutation
    def _choose(self) -> TestInput:
        if not self.corpus:
            return None

        # compute/update scores
        weights = []
        for ti in self.corpus:
            m = self.meta.get(id(ti))
            if not m:
                m = {"bytes": len(ti.content.encode("utf-8")), "last_gain": 1.0, "score": 1.0}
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

        mutated_text = self.mutator.mutate(candidate.content, maybe_splice_text=splice_text)
        return TestInput(mutated_text)



    def _eval(self, input: TestInput) -> ExecutionResult:
        with tempfile.NamedTemporaryFile(mode="w", suffix=".cnf", delete=False) as f:
            f.write(input.content)
            input_file = f.name

        try:
            # Preserve runsat.sh exit code even after running gcov.
            cmd = (
                f'./runsat.sh "{input_file}"; '
                f'rc=$?; '
                f'gcov *.c >/dev/null 2>&1; '
                f'exit $rc'
            )
            result = subprocess.run(
                ["bash", "-lc", cmd],
                capture_output=True,
                text=True,
                timeout=INPUT_TIMEOUT,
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



    def _parse_coverage(self) -> Set[str]:
        """Parse gcov coverage data."""
        coverage = set()

        try:
            for gcov_file in self.sut_path.glob("*.gcov"):
                base_name = gcov_file.stem.replace(".c", "")
                try:
                    with open(gcov_file, "r") as f:
                        for line in f:
                            if ":" in line:
                                parts = line.split(":", 2)
                                if len(parts) >= 2:
                                    exec_count = parts[0].strip()
                                    if exec_count.isdigit() and int(exec_count) > 0:
                                        line_num = parts[1].strip()
                                        coverage.add(f"{base_name}.c:{line_num}")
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

    fuzzer = SimpleFuzzer(sut_path, seed_dir, seed)



    try:
        fuzzer.fuzz_loop()
    except KeyboardInterrupt:
        print(f"Stopped after {fuzzer.iteration} iterations")
        print(f"Coverage: {len(fuzzer.observations)} lines")
        print(f"corpus size: {len(fuzzer.corpus)}")


if __name__ == "__main__":
    main()
