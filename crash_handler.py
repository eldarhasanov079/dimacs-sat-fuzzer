from pathlib import Path
import shutil
from models import TestInput, ExecutionResult


class CrashHandler:
    """
    Handles crashes detected during fuzzing by saving the inputs that caused them.
    TODO: Class will also be responsible for crash deduplication / test case eviction
    """

    def __init__(self):
        self.crash_dir = Path("fuzzed-tests")
        if self.crash_dir.exists():
            shutil.rmtree(self.crash_dir)
        self.crash_dir.mkdir(exist_ok=True)
        self.cnt = 0

    def handle_crash(self, test_input: TestInput, observation: ExecutionResult):
        """Handle a crash detected during fuzzing."""
        self.cnt += 1
        filename = f"crash_{observation.returncode}_{self.cnt}.cnf"
        (self.crash_dir / filename).write_text(test_input.content)
