"""
Modular SAT Fuzzer Architecture
A generic, extensible fuzzer framework where team members can implement
different strategies for mutation, input generation, eviction, and bug detection.
"""

from abc import ABC, abstractmethod
from typing import List, Optional, Set, Tuple
from dataclasses import dataclass
from pathlib import Path
import random


# ============================================================================
# DATA STRUCTURES
# ============================================================================

@dataclass
class TestInput:
    """Represents a fuzzed test input"""
    content: str
    path: Optional[Path] = None
    coverage: Optional[Set[str]] = None
    metadata: dict = None
    
    def __post_init__(self):
        if self.metadata is None:
            self.metadata = {}


@dataclass
class ExecutionResult:
    """Result of executing the SUT on an input"""
    returncode: int
    stdout: str
    stderr: str
    timeout: bool
    coverage: Set[str]
    gcov_data: Optional[dict] = None


@dataclass
class Bug:
    """Represents a detected bug"""
    input: TestInput
    bug_type: str  # e.g., "asan-heap-overflow", "ubsan-null-pointer"
    location: str  # source file and line
    message: str
    severity: int = 0


# ============================================================================
# ABSTRACT BASE CLASSES
# ============================================================================

class InputGenerator(ABC):
    """Base class for input generation strategies"""
    
    @abstractmethod
    def generate(self, seed_inputs: List[TestInput]) -> TestInput:
        """Generate a new test input"""
        pass
    
    @abstractmethod
    def initialize(self, seed_dir: Path):
        """Initialize the generator with seed inputs"""
        pass


class Mutator(ABC):
    """Base class for mutation strategies"""
    
    @abstractmethod
    def mutate(self, input: TestInput) -> TestInput:
        """Mutate an existing input"""
        pass


class CoverageTracker(ABC):
    """Base class for coverage tracking strategies"""
    
    @abstractmethod
    def parse_coverage(self, sut_path: Path) -> Set[str]:
        """Parse coverage information from gcov files"""
        pass
    
    @abstractmethod
    def is_new_coverage(self, coverage: Set[str]) -> bool:
        """Check if this coverage includes new edges/lines"""
        pass
    
    @abstractmethod
    def update(self, coverage: Set[str]):
        """Update internal coverage state"""
        pass


class BugDetector(ABC):
    """Base class for bug detection strategies"""
    
    @abstractmethod
    def detect(self, result: ExecutionResult) -> Optional[Bug]:
        """Detect if execution result contains a bug"""
        pass


class EvictionPolicy(ABC):
    """Base class for test case eviction strategies"""
    
    @abstractmethod
    def should_save(self, new_bug: Bug, saved_bugs: List[Bug]) -> bool:
        """Decide if new bug should be saved"""
        pass
    
    @abstractmethod
    def evict(self, new_bug: Bug, saved_bugs: List[Bug]) -> Optional[int]:
        """
        Decide which bug to evict (if any) to make room for new bug.
        Returns index to evict, or None if new bug should not be saved.
        """
        pass


class Scheduler(ABC):
    """Base class for input scheduling strategies"""
    
    @abstractmethod
    def select_input(self, corpus: List[TestInput]) -> TestInput:
        """Select next input from corpus to mutate/use"""
        pass
    
    @abstractmethod
    def add_to_corpus(self, input: TestInput):
        """Add interesting input to corpus"""
        pass


class SUTRunner(ABC):
    """Base class for SUT execution strategies"""
    
    @abstractmethod
    def run(self, sut_path: Path, input: TestInput, timeout: float) -> ExecutionResult:
        """Execute the SUT on given input"""
        pass


# ============================================================================
# FUZZER ENGINE
# ============================================================================

class FuzzerEngine:
    """Main fuzzer orchestration engine"""
    
    def __init__(
        self,
        sut_path: Path,
        seed_dir: Path,
        output_dir: Path,
        seed: int,
        generator: InputGenerator,
        mutator: Mutator,
        coverage_tracker: CoverageTracker,
        bug_detector: BugDetector,
        eviction_policy: EvictionPolicy,
        scheduler: Scheduler,
        runner: SUTRunner,
        max_saved_tests: int = 20,
        timeout: float = 5.0
    ):
        self.sut_path = sut_path
        self.seed_dir = seed_dir
        self.output_dir = output_dir
        self.max_saved_tests = max_saved_tests
        self.timeout = timeout
        
        # Strategy components
        self.generator = generator
        self.mutator = mutator
        self.coverage_tracker = coverage_tracker
        self.bug_detector = bug_detector
        self.eviction_policy = eviction_policy
        self.scheduler = scheduler
        self.runner = runner
        
        # State
        self.saved_bugs: List[Bug] = []
        self.iteration = 0
        
        # Initialize
        random.seed(seed)
        self.output_dir.mkdir(exist_ok=True)
        self.generator.initialize(seed_dir)
    
    def fuzz_loop(self):
        """Main fuzzing loop"""
        while True:
            self.iteration += 1
            
            # Step 1: Produce an input
            test_input = self._produce_input()
            
            # Print what we're running
            print(f"\n[Iteration {self.iteration}] Running input:")
            print(f"  First 100 chars: {test_input.content[:100]}")
            if test_input.metadata.get('mutated'):
                print(f"  Mutation strategy: {test_input.metadata.get('strategy', 'unknown')}")
            if test_input.metadata.get('source'):
                print(f"  Source: {test_input.metadata['source']}")

            # Step 2: Run the SUT
            result = self.runner.run(self.sut_path, test_input, self.timeout)

            # Print execution result
            print(f"  Return code: {result.returncode}")
            print(f"  Timeout: {result.timeout}")
            if result.stdout:
                print(f"  STDOUT: {result.stdout[:200]}")
            if result.stderr:
                print(f"  STDERR: {result.stderr[:500]}")

            # Print coverage info
            print(f"  Coverage: {len(result.coverage)} lines executed")
            if result.coverage:
                # Show first few coverage entries as example
                sample = list(result.coverage)[:5]
                print(f"  Sample coverage: {sample}")

            # Update coverage
            if result.coverage:
                is_new = self.coverage_tracker.is_new_coverage(result.coverage)
                new_lines = result.coverage - self.coverage_tracker.seen_coverage if is_new else set()
                self.coverage_tracker.update(result.coverage)

                # Print coverage details
                print(f"  New coverage: {'YES' if is_new else 'NO'}")
                if is_new:
                    print(f"  New lines discovered: {len(new_lines)}")
                    if new_lines:
                        sample_new = list(new_lines)[:3]
                        print(f"  Sample new lines: {sample_new}")

                # Update scheduler/corpus if interesting
                if is_new:
                    test_input.coverage = result.coverage
                    self.scheduler.add_to_corpus(test_input)
                    print(f"  ✓ Added to corpus!")

            # Step 3: Check for bugs
            bug = self.bug_detector.detect(result)
            if bug:
                print(f"  🐛 BUG FOUND: {bug.bug_type} at {bug.location}")
                bug.input = test_input  # Attach the input to the bug
                self._handle_bug(bug)
            else:
                print(f"  ✓ No bug detected")

            # Print summary
            print(f"  Total coverage: {len(self.coverage_tracker.seen_coverage)} lines")
            print(f"  Total bugs: {len(self.saved_bugs)}")
            if self.saved_bugs:
                # Show bug type distribution
                bug_types = {}
                bug_locations = {}
                for b in self.saved_bugs:
                    bug_types[b.bug_type] = bug_types.get(b.bug_type, 0) + 1
                    bug_locations[b.location] = bug_locations.get(b.location, 0) + 1

                print(f"  Bug types: {dict(bug_types)}")
                print(f"  Unique locations: {len(bug_locations)}")

                # Show all saved bugs with their details
                print(f"\n  📋 Saved bugs ({len(self.saved_bugs)}):")
                for i, b in enumerate(self.saved_bugs):
                    print(f"    [{i}] {b.bug_type} @ {b.location}")
                    # Show first line of error message
                    first_line = b.message.split('\n')[0][:80]
                    print(f"        Error: {first_line}")
            print(f"  Corpus size: {len(self.scheduler.corpus)}")

    def _produce_input(self) -> TestInput:
        """Produce a new input using generator or mutator"""
        # Strategy mix:
        # - 70% mutate from corpus (coverage-guided)
        # - 20% mutate from seed inputs (diversity)
        # - 10% generate from scratch

        rand = random.random()

        if rand < 0.7 and self.scheduler.corpus:
            # Mutate from corpus (prioritize high-coverage inputs)
            corpus_input = self.scheduler.select_input(self.scheduler.corpus)
            if corpus_input:
                return self.mutator.mutate(corpus_input)

        elif rand < 0.9 and self.generator.seed_inputs:
            # Mutate from original seed inputs for diversity
            seed_input = random.choice(self.generator.seed_inputs)
            mutated = self.mutator.mutate(seed_input)
            mutated.metadata['source'] = 'seed_mutation'
            return mutated

        # Fallback: generate or return seed input
        return self.generator.generate([])

    def _handle_bug(self, bug: Bug):
        """Handle a detected bug"""
        # Set the input for the bug
        bug.input = TestInput(content=bug.input.content) if bug.input.content else TestInput(content="")

        # Check if this bug is a duplicate
        bug_key = (bug.bug_type, bug.location)
        is_duplicate = any((b.bug_type, b.location) == bug_key for b in self.saved_bugs)

        if len(self.saved_bugs) < self.max_saved_tests:
            # Still have room
            if not is_duplicate:
                self.saved_bugs.append(bug)
                self._save_bug_to_disk(bug, len(self.saved_bugs) - 1)
                print(f"  💾 Saved bug to slot {len(self.saved_bugs) - 1}")
            else:
                print(f"  ⏭️  Skipped duplicate bug: {bug.bug_type} @ {bug.location}")
        else:
            # Need to decide whether to evict
            evict_idx = self.eviction_policy.evict(bug, self.saved_bugs)
            if evict_idx is not None:
                # Remove old bug and save new one
                old_bug = self.saved_bugs[evict_idx]
                print(f"  🔄 Evicting bug at slot {evict_idx}: {old_bug.bug_type} @ {old_bug.location}")
                print(f"  💾 Saving new bug: {bug.bug_type} @ {bug.location}")
                self.saved_bugs[evict_idx] = bug
                self._save_bug_to_disk(bug, evict_idx)
            else:
                print(f"  ⏭️  Skipped duplicate bug: {bug.bug_type} @ {bug.location}")

    def _save_bug_to_disk(self, bug: Bug, index: int):
        """Save bug-triggering input to fuzzed-tests directory"""
        filename = self.output_dir / f"test_{index:03d}.cnf"
        with open(filename, 'w') as f:
            f.write(bug.input.content)


# ============================================================================
# EXAMPLE CONCRETE IMPLEMENTATIONS
# ============================================================================

class RandomGenerator(InputGenerator):
    """Random CNF generator and seed input selector"""

    def initialize(self, seed_dir: Path):
        """Load all seed inputs from directory"""
        self.seed_inputs = []
        for f in seed_dir.glob("*.cnf"):
            try:
                with open(f) as fp:
                    content = fp.read()
                    if content.strip():  # Non-empty file
                        self.seed_inputs.append(TestInput(content=content, path=f))
            except Exception as e:
                print(f"Warning: Could not load {f}: {e}")

        print(f"Loaded {len(self.seed_inputs)} seed inputs")

    def generate(self, seed_inputs: List[TestInput]) -> TestInput:
        """
        Generate a new input.
        Simple strategy: return random seed input.
        Advanced strategy: generate minimal random CNF.
        """
        if not self.seed_inputs:
            # Fallback: generate minimal CNF
            num_vars = random.randint(1, 10)
            num_clauses = random.randint(1, 5)
            clauses = []
            for _ in range(num_clauses):
                clause_len = random.randint(1, 3)
                literals = []
                for _ in range(clause_len):
                    var = random.randint(1, num_vars)
                    if random.random() < 0.5:
                        var = -var
                    literals.append(str(var))
                clauses.append(' '.join(literals) + ' 0')

            content = f"p cnf {num_vars} {num_clauses}\n" + '\n'.join(clauses) + '\n'
            return TestInput(content=content, metadata={'generated': True})

        # Return random seed input
        return random.choice(self.seed_inputs)


class SimpleMutator(Mutator):
    """DIMACS-aware mutator with various mutation strategies"""

    def mutate(self, input: TestInput) -> TestInput:
        """Apply random mutation to DIMACS CNF input"""
        content = input.content

        # Parse DIMACS format
        lines = content.strip().split('\n')

        # Find header and clauses
        header_line = None
        header_idx = 0
        clauses = []

        for i, line in enumerate(lines):
            line = line.strip()
            if line.startswith('p cnf'):
                header_line = line
                header_idx = i
            elif line and not line.startswith('c'):
                # It's a clause
                clauses.append(line)

        if not header_line or not clauses:
            # Invalid format, return unchanged
            return TestInput(content=content)

        # Choose random mutation strategy
        strategy = random.choice([
            'flip_literal',      # Flip sign of a literal
            'delete_clause',     # Remove a clause
            'duplicate_clause',  # Duplicate a clause
            'add_literal',       # Add literal to clause
            'remove_literal',    # Remove literal from clause
            'shuffle_clause',    # Shuffle literals in clause
            'change_variable',   # Change variable number
            'add_random_clause', # Add new random clause
        ])

        mutated_clauses = clauses.copy()

        if strategy == 'flip_literal' and clauses:
            # Flip the sign of a random literal
            clause_idx = random.randint(0, len(mutated_clauses) - 1)
            literals = mutated_clauses[clause_idx].split()
            if literals and literals[-1] == '0':
                literals = literals[:-1]  # Remove trailing 0
            if literals:
                lit_idx = random.randint(0, len(literals) - 1)
                lit = literals[lit_idx]
                if lit.lstrip('-').isdigit():
                    # Flip sign
                    if lit.startswith('-'):
                        literals[lit_idx] = lit[1:]
                    else:
                        literals[lit_idx] = '-' + lit
                mutated_clauses[clause_idx] = ' '.join(literals) + ' 0'

        elif strategy == 'delete_clause' and len(clauses) > 1:
            # Remove a random clause
            idx = random.randint(0, len(mutated_clauses) - 1)
            mutated_clauses.pop(idx)

        elif strategy == 'duplicate_clause' and clauses:
            # Duplicate a random clause
            idx = random.randint(0, len(mutated_clauses) - 1)
            mutated_clauses.append(mutated_clauses[idx])

        elif strategy == 'add_literal' and clauses:
            # Add a random literal to a random clause
            clause_idx = random.randint(0, len(mutated_clauses) - 1)
            literals = mutated_clauses[clause_idx].split()
            if literals and literals[-1] == '0':
                literals = literals[:-1]

            # Extract variable count from header
            try:
                parts = header_line.split()
                num_vars = int(parts[2])
                new_lit = random.randint(1, num_vars)
                if random.random() < 0.5:
                    new_lit = -new_lit
                literals.append(str(new_lit))
                mutated_clauses[clause_idx] = ' '.join(literals) + ' 0'
            except:
                pass

        elif strategy == 'remove_literal' and clauses:
            # Remove a random literal from a clause
            clause_idx = random.randint(0, len(mutated_clauses) - 1)
            literals = mutated_clauses[clause_idx].split()
            if literals and literals[-1] == '0':
                literals = literals[:-1]
            if len(literals) > 1:  # Keep at least one literal
                lit_idx = random.randint(0, len(literals) - 1)
                literals.pop(lit_idx)
                mutated_clauses[clause_idx] = ' '.join(literals) + ' 0'

        elif strategy == 'shuffle_clause' and clauses:
            # Shuffle literals in a clause
            clause_idx = random.randint(0, len(mutated_clauses) - 1)
            literals = mutated_clauses[clause_idx].split()
            if literals and literals[-1] == '0':
                literals = literals[:-1]
            random.shuffle(literals)
            mutated_clauses[clause_idx] = ' '.join(literals) + ' 0'

        elif strategy == 'change_variable' and clauses:
            # Change a variable number to a different one
            clause_idx = random.randint(0, len(mutated_clauses) - 1)
            literals = mutated_clauses[clause_idx].split()
            if literals and literals[-1] == '0':
                literals = literals[:-1]
            if literals:
                try:
                    parts = header_line.split()
                    num_vars = int(parts[2])
                    lit_idx = random.randint(0, len(literals) - 1)
                    old_lit = literals[lit_idx]
                    sign = '-' if old_lit.startswith('-') else ''
                    new_var = random.randint(1, num_vars)
                    literals[lit_idx] = sign + str(new_var)
                    mutated_clauses[clause_idx] = ' '.join(literals) + ' 0'
                except:
                    pass

        elif strategy == 'add_random_clause':
            # Add a completely new random clause
            try:
                parts = header_line.split()
                num_vars = int(parts[2])
                clause_len = random.randint(1, 5)
                new_literals = []
                for _ in range(clause_len):
                    var = random.randint(1, num_vars)
                    if random.random() < 0.5:
                        var = -var
                    new_literals.append(str(var))
                mutated_clauses.append(' '.join(new_literals) + ' 0')
            except:
                pass

        # Reconstruct DIMACS file
        # Update header with new clause count
        try:
            parts = header_line.split()
            parts[3] = str(len(mutated_clauses))
            new_header = ' '.join(parts)
        except:
            new_header = header_line

        # Rebuild content
        new_lines = lines[:header_idx] + [new_header] + mutated_clauses
        new_content = '\n'.join(new_lines) + '\n'

        return TestInput(content=new_content, metadata={'mutated': True, 'strategy': strategy})


class GcovCoverageTracker(CoverageTracker):
    """Coverage tracker using gcov data files"""

    def __init__(self):
        self.seen_coverage: Set[str] = set()

    def parse_coverage(self, sut_path: Path) -> Set[str]:
        """
        Parse .gcda files to extract coverage information.
        Returns set of "filename:line" strings for executed lines.
        """
        import subprocess
        coverage = set()

        # Find all .gcda files (generated during execution)
        gcda_files = list(sut_path.glob("*.gcda"))

        if not gcda_files:
            return coverage

        # Run gcov on each .gcda file to get human-readable coverage
        for gcda_file in gcda_files:
            try:
                # Run gcov to generate .gcov output files
                # -b: branch probabilities, -c: branch counts
                result = subprocess.run(
                    ["gcov", "-b", str(gcda_file.name)],
                    cwd=str(sut_path),
                    capture_output=True,
                    text=True,
                    timeout=5
                )

                # Parse the generated .gcov files
                base_name = gcda_file.stem  # e.g., "sat" from "sat.gcda"
                gcov_files = list(sut_path.glob(f"{base_name}.c.gcov"))

                for gcov_file in gcov_files:
                    with open(gcov_file, 'r') as f:
                        for line in f:
                            # gcov format: "execution_count:line_number:source_code"
                            parts = line.split(':', 2)
                            if len(parts) >= 2:
                                exec_count = parts[0].strip()
                                line_num = parts[1].strip()

                                # Skip lines that weren't executed
                                # Format: number (executed), "-" (not executable), "#####" (not executed)
                                if exec_count.isdigit() and int(exec_count) > 0:
                                    # This line was executed
                                    coverage.add(f"{base_name}.c:{line_num}")

                    # Clean up .gcov file
                    gcov_file.unlink(missing_ok=True)

            except Exception as e:
                # If gcov fails, just skip this file
                pass

        return coverage

    def is_new_coverage(self, coverage: Set[str]) -> bool:
        """Check if any new coverage elements"""
        return bool(coverage - self.seen_coverage)

    def update(self, coverage: Set[str]):
        """Add to seen coverage"""
        self.seen_coverage.update(coverage)


class SanitizerBugDetector(BugDetector):
    """Example: Detect bugs from sanitizer stderr output"""

    def detect(self, result: ExecutionResult) -> Optional[Bug]:
        """Look for sanitizer keywords in stderr"""
        stderr = result.stderr
        stderr_lower = stderr.lower()

        # Check if there's any sanitizer output
        if not stderr or ("runtime error" not in stderr_lower and "asan" not in stderr_lower):
            return None

        # Extract bug type from the error message
        bug_type = "unknown"
        location = "unknown"

        # Look for UBSan patterns
        if "runtime error" in stderr_lower:
            # Extract the specific error type
            for line in stderr.split('\n'):
                if "runtime error:" in line.lower():
                    # Extract location (file:line:col)
                    if '.c:' in line:
                        parts = line.split()
                        for part in parts:
                            if '.c:' in part:
                                location = part.split(':runtime')[0] if ':runtime' in part else part
                                break

                    # Extract error type
                    if "runtime error:" in line:
                        error_msg = line.split("runtime error:")[1].strip()
                        # Simplify the error type
                        if "null pointer" in error_msg.lower():
                            bug_type = "ubsan-null-pointer"
                        elif "division by zero" in error_msg.lower():
                            bug_type = "ubsan-division-by-zero"
                        elif "integer overflow" in error_msg.lower():
                            bug_type = "ubsan-integer-overflow"
                        elif "array bound" in error_msg.lower() or "non-positive value" in error_msg.lower():
                            bug_type = "ubsan-vla-bound"
                        elif "shift" in error_msg.lower():
                            bug_type = "ubsan-shift"
                        elif "float cast overflow" in error_msg.lower():
                            bug_type = "ubsan-float-cast-overflow"
                        else:
                            bug_type = "ubsan-undefined-behavior"
                    break

        # Look for ASan patterns
        elif "addresssanitizer" in stderr_lower or "asan" in stderr_lower:
            if "heap-buffer-overflow" in stderr_lower:
                bug_type = "asan-heap-buffer-overflow"
            elif "stack-buffer-overflow" in stderr_lower:
                bug_type = "asan-stack-buffer-overflow"
            elif "heap-use-after-free" in stderr_lower:
                bug_type = "asan-heap-use-after-free"
            elif "double-free" in stderr_lower:
                bug_type = "asan-double-free"
            else:
                bug_type = "asan-memory-error"

            # Extract location
            for line in stderr.split('\n'):
                if '.c:' in line and '#' in line:
                    parts = line.split()
                    for part in parts:
                        if '.c:' in part:
                            location = part
                            break
                    break

        if bug_type != "unknown":
            return Bug(
                input=TestInput(content=""),  # Will be filled by caller
                bug_type=bug_type,
                location=location,
                message=stderr[:300],  # First 300 chars
                severity=1
            )

        return None


class DiversityEvictionPolicy(EvictionPolicy):
    """Example: Evict bugs with most common type+location combo"""

    def should_save(self, new_bug: Bug, saved_bugs: List[Bug]) -> bool:
        """Always save if there's room or it's a new type"""
        return True

    def evict(self, new_bug: Bug, saved_bugs: List[Bug]) -> Optional[int]:
        """
        Evict the bug whose (type, location) combination is most common.
        This maximizes diversity of bug types and locations.
        """
        if not saved_bugs:
            return None

        # Count occurrences of each (type, location) pair
        type_loc_counts = {}
        for i, bug in enumerate(saved_bugs):
            key = (bug.bug_type, bug.location)
            if key not in type_loc_counts:
                type_loc_counts[key] = []
            type_loc_counts[key].append(i)

        # Find the most common combination
        max_count = 0
        evict_candidates = []
        for key, indices in type_loc_counts.items():
            if len(indices) > max_count:
                max_count = len(indices)
                evict_candidates = indices

        # If new bug is unique, evict one of the duplicates
        new_key = (new_bug.bug_type, new_bug.location)
        if new_key not in type_loc_counts and evict_candidates:
            return evict_candidates[0]

        # Otherwise, evict the first saved bug (FIFO)
        return 0


class RandomScheduler(Scheduler):
    """Random input selection with energy-based weighting"""

    def __init__(self):
        self.corpus: List[TestInput] = []

    def select_input(self, corpus: List[TestInput]) -> Optional[TestInput]:
        """Select random input, prefer ones with more coverage"""
        if not self.corpus:
            return None

        # Simple strategy: just pick randomly
        # More advanced: weight by coverage size
        if random.random() < 0.8:
            # 80% of time: pick any random input
            return random.choice(self.corpus)
        else:
            # 20% of time: pick one with most coverage
            if self.corpus:
                best = max(self.corpus, key=lambda x: len(x.coverage) if x.coverage else 0)
                return best
            return random.choice(self.corpus)

    def add_to_corpus(self, input: TestInput):
        """Add input to corpus, with simple deduplication"""
        # Simple strategy: just add it
        # More advanced: deduplicate based on coverage similarity

        # Basic deduplication: check if exact same content exists
        for existing in self.corpus:
            if existing.content == input.content:
                return  # Already have this input

        self.corpus.append(input)

        # Keep corpus from growing too large (optional)
        max_corpus_size = 1000
        if len(self.corpus) > max_corpus_size:
            # Remove random old entry
            self.corpus.pop(random.randint(0, len(self.corpus) - 1))


class SubprocessRunner(SUTRunner):
    """Example: Run SUT using subprocess with runsat.sh"""
    
    def parse_coverage_from_sut(self, sut_path: Path) -> Set[str]:
        """Helper to parse coverage from gcda files"""
        import subprocess
        coverage = set()
        
        gcda_files = list(sut_path.glob("*.gcda"))
        if not gcda_files:
            return coverage
        
        for gcda_file in gcda_files:
            try:
                # Run gcov
                subprocess.run(
                    ["gcov", "-b", str(gcda_file.name)],
                    cwd=str(sut_path),
                    capture_output=True,
                    timeout=5
                )
                
                # Parse .gcov files
                base_name = gcda_file.stem
                gcov_files = list(sut_path.glob(f"{base_name}.c.gcov"))
                
                for gcov_file in gcov_files:
                    with open(gcov_file, 'r') as f:
                        for line in f:
                            parts = line.split(':', 2)
                            if len(parts) >= 2:
                                exec_count = parts[0].strip()
                                line_num = parts[1].strip()
                                if exec_count.isdigit() and int(exec_count) > 0:
                                    coverage.add(f"{base_name}.c:{line_num}")
                    gcov_file.unlink(missing_ok=True)
            except:
                pass
        
        return coverage
    
    def run(self, sut_path: Path, input: TestInput, timeout: float) -> ExecutionResult:
        """Execute SUT and capture results"""
        import subprocess
        import tempfile
        
        # Write input to temporary file
        with tempfile.NamedTemporaryFile(mode='w', suffix='.cnf', delete=False) as f:
            f.write(input.content)
            input_file = f.name
        
        try:
            # Run the SUT via runsat.sh (use bash explicitly to avoid permission issues)
            # Use just the script name since we're running from SUT directory
            runsat_script = sut_path / "runsat.sh"
            
            result = subprocess.run(
                ["bash", "./runsat.sh", input_file],
                capture_output=True,
                text=True,
                timeout=timeout,
                cwd=str(sut_path)
            )
            
            # Parse coverage (simplistic - just check for .gcda files)
            coverage = self.parse_coverage_from_sut(sut_path)
            
            return ExecutionResult(
                returncode=result.returncode,
                stdout=result.stdout,
                stderr=result.stderr,
                timeout=False,
                coverage=coverage
            )
            
        except subprocess.TimeoutExpired:
            # Timeout occurred - kill with SIGTERM to get coverage
            return ExecutionResult(
                returncode=-1,
                stdout="",
                stderr="TIMEOUT",
                timeout=True,
                coverage=set()
            )
        finally:
            # Clean up temp file
            Path(input_file).unlink(missing_ok=True)


# ============================================================================
# MAIN ENTRY POINT
# ============================================================================

def main():
    import sys
    
    if len(sys.argv) != 4:
        print(f"Usage: {sys.argv[0]} /path/to/SUT /path/to/inputs seed")
        sys.exit(1)
    
    sut_path = Path(sys.argv[1])
    seed_dir = Path(sys.argv[2])
    seed = int(sys.argv[3])
    output_dir = Path("fuzzed-tests")
    
    # Instantiate concrete implementations
    # TEAM MEMBERS: Replace these with your implementations
    fuzzer = FuzzerEngine(
        sut_path=sut_path,
        seed_dir=seed_dir,
        output_dir=output_dir,
        seed=seed,
        generator=RandomGenerator(),
        mutator=SimpleMutator(),
        coverage_tracker=GcovCoverageTracker(),
        bug_detector=SanitizerBugDetector(),
        eviction_policy=DiversityEvictionPolicy(),
        scheduler=RandomScheduler(),
        runner=SubprocessRunner(),
        max_saved_tests=20,
        timeout=5.0
    )
    
    # Start fuzzing
    try:
        fuzzer.fuzz_loop()
    except KeyboardInterrupt:
        print(f"\nFuzzing stopped after {fuzzer.iteration} iterations")
        print(f"Found {len(fuzzer.saved_bugs)} unique bugs")


if __name__ == "__main__":
    main()