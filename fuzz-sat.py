"""
Minimal Greybox Fuzzer Implementation
Simple implementation of the canonical greybox fuzzing algorithm.
"""

from pathlib import Path
from typing import List, Set
import random
import subprocess
import tempfile

INPUT_TIMEOUT = 30  # Wait a max of 30 seconds for each input to execute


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
    """
    :sut_path: Path to the system under test (SUT) directory
    :seed_dir: Directory containing initial seed inputs
    :output_dir: Directory to save interesting inputs
    :seed: Random seed for reproducibility
    :corpus_size: Maximum size of the corpus; not the same as the 20 we keep for submission
    """

    def __init__(
        self,
        sut_path: Path,
        seed_dir: Path,
        output_dir: Path,
        seed: int,
        corpus_size: int = 100,
    ):
        self.sut_path = sut_path
        self.seed_dir = seed_dir
        self.output_dir = output_dir
        self.corpus_size = corpus_size

        self.corpus: List[TestInput] = []  # corpus of interesting inputs
        self.coverage_count = {}  # Map line no. to number of tests covering it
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
                    test_input = TestInput(content)
                    result = self._eval(test_input)
                    test_input.coverage = result.coverage
                    if test_input.coverage:
                        self._add_to_corpus(test_input)
            except:
                continue

        # If no seeds found, we create a minimal hardcoded one. TODO: change later
        if not self.corpus:
            minimal_cnf = "p cnf 2 2\n1 2 0\n-1 -2 0\n"
            test_input = TestInput(minimal_cnf)
            result = self._eval(test_input)
            test_input.coverage = result.coverage
            self._add_to_corpus(test_input)

    def _add_to_corpus(self, test_input: TestInput):
        """Add test input to corpus using a greedy coverage algorithm.
        If corpus is not full, just add it.
        If corpus is full, remove the "most redundant" test.
        TODO: We can change the pruning strategy later. Maybe redundancy is not the best metric for predicting usefulness of an input
        """

        if len(self.corpus) < self.corpus_size:
            self.corpus.append(test_input)
            for line in test_input.coverage:
                self.coverage_count[line] = self.coverage_count.get(line, 0) + 1
        else:  # corpus full, need to evict one test
            # Calculate new lines this input would contribute (i.e. these not yet covered)
            new_lines = [
                line
                for line in test_input.coverage
                if self.coverage_count.get(line, 0) == 0
            ]

            # Temporarily add the new input's coverage to get fair comparison
            for line in test_input.coverage:
                self.coverage_count[line] = self.coverage_count.get(line, 0) + 1

            # Find the test whose removal hurts the least (with new input's coverage considered)
            min_loss = float("inf")
            min_idx = -1

            # Calculate how much coverage would be lost if we removed each test
            # (accounting for the new input's coverage contribution)
            for i, old_test in enumerate(self.corpus):
                old_cov = old_test.coverage
                # Count lines that would be lost (covered only by this test after adding new input)
                loss = sum(
                    1 for line in old_cov if self.coverage_count.get(line, 0) == 1
                )
                if loss < min_loss:
                    min_loss = loss
                    min_idx = i

            # Reverse the temporary addition
            for line in test_input.coverage:
                self.coverage_count[line] -= 1
                if self.coverage_count[line] == 0:
                    del self.coverage_count[line]

            # Only replace if new input provides more new lines covered than old test would lose
            if len(new_lines) > min_loss:
                # Remove worst test
                for line in self.corpus[min_idx].coverage:
                    self.coverage_count[line] -= 1
                    if self.coverage_count[line] == 0:
                        del self.coverage_count[line]

                # Add new test
                self.corpus[min_idx] = test_input
                for line in test_input.coverage:
                    self.coverage_count[line] = self.coverage_count.get(line, 0) + 1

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
                # Copy coverage data to the test input object
                mutated.coverage = observation.coverage
                self._add_to_corpus(mutated)

                # TODO: save interesting input to output_dir (and logic for output directory eviction management)

    def _not_done(self) -> bool:
        return True

    # TODO: Implement selection strategy for the next candidate in the corpus for mutation
    def _choose(self) -> TestInput:
        """candidate <- choose(queue, observation)"""
        if not self.corpus:
            return None
        return random.choice(self.corpus)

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
    # TODO: extract eval into a TestExecutor class to reduce code size here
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

    def _parse_coverage(self) -> Set[str]:
        """Parse gcov coverage data."""
        coverage = set()
        gcda_files = list(self.sut_path.glob("*.gcda"))
        if not gcda_files:
            return coverage

        try:
            # can potentially try using branch info, but need to figure out how.
            gcov_args = ["gcov"] + [str(f) for f in gcda_files]
            # Call gcov once for all .gcda files since subprocess overhead is high
            subprocess.run(
                gcov_args,
                cwd=str(self.sut_path),
                check=True,
                timeout=10,
                capture_output=False,
            )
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
        except subprocess.CalledProcessError:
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
    output_dir = Path("fuzzed-tests")

    fuzzer = SimpleFuzzer(sut_path, seed_dir, output_dir, seed)

    try:
        fuzzer.fuzz_loop()
    except KeyboardInterrupt:
        print(f"Stopped after {fuzzer.iteration} iterations")
        print(f"Coverage: {len(fuzzer.observations)} lines")
        print(f"corpus size: {len(fuzzer.corpus)}")


if __name__ == "__main__":
    main()
