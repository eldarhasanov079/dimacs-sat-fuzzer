from pathlib import Path
import shutil
from models import TestInput, ExecutionResult

MAX_ERRORS_PER_CATEGORY = 20


class CrashHandler:
    """
    Handles crashes detected during fuzzing by saving the inputs that caused them.
    Categorizes crashes into buckets for easier analysis and deduplication.
    TODO: de-duplicate crashes past 20
    """

    def __init__(self):
        self.crash_dir = Path("fuzzed-tests")
        if self.crash_dir.exists():
            shutil.rmtree(self.crash_dir)
        self.crash_dir.mkdir(exist_ok=True)
        self.crash_counts = {}  # Track count per category
        self.max_errors_per_category = MAX_ERRORS_PER_CATEGORY

    def _categorize_crash(self, observation: ExecutionResult) -> str:
        """
        Categorize crash based on execution result using simple string matching.
        """
        returncode = observation.returncode
        stderr = (observation.stderr + "\n" + observation.stdout).lower()

        if observation.timeout:
            return "timeout"

        # https://github.com/llvm/llvm-project/blob/main/compiler-rt/lib/asan/asan_errors.h
        # https://learn.microsoft.com/en-us/cpp/sanitizers/asan-error-examples?view=msvc-170
        # seems like its pretty hard to find all possible ASan/UBSan errors, not sure if you can find more
        if "addresssanitizer" in stderr or "asan" in stderr:
            # AddressSanitizer specific errors
            if "allocation-size-too-big" in stderr:
                return "asan_alloc_too_big"
            elif "calloc-overflow" in stderr:
                return "asan_calloc_overflow"
            elif "container-overflow" in stderr:
                return "asan_container_overflow"
            elif "heap-buffer-overflow" in stderr:
                return "asan_heap_overflow"
            elif "stack-buffer-overflow" in stderr:
                return "asan_stack_overflow"
            elif "dynamic-stack-buffer-overflow" in stderr:
                return "asan_dynamic_stack_overflow"
            elif "stack-buffer-underflow" in stderr:
                return "asan_stack_underflow"
            elif "global-buffer-overflow" in stderr:
                return "asan_global_overflow"
            elif "heap-use-after-free" in stderr:
                return "asan_use_after_free"
            elif "stack-use-after-return" in stderr:
                return "asan_use_after_return"
            elif "stack-use-after-scope" in stderr:
                return "asan_use_after_scope"
            elif "use-after-poison" in stderr:
                return "asan_use_after_poison"
            elif "double-free" in stderr:
                return "asan_double_free"
            elif "alloc-dealloc-mismatch" in stderr:
                return "asan_alloc_mismatch"
            elif "new-delete-type-mismatch" in stderr:
                return "asan_new_delete_mismatch"
            elif "invalid-allocation-alignment" in stderr:
                return "asan_invalid_alignment"
            elif "memcpy-param-overlap" in stderr or "param-overlap" in stderr:
                return "asan_param_overlap"
            elif "strncat-param-overlap" in stderr:
                return "asan_strncat_overlap"
            elif "null-dereference" in stderr:
                return "asan_null_deref"
            else:
                print(
                    "\nAddressSanitizer error not categorized!!!!!\n" + stderr + "\n\n"
                )
                return "asan_other"

        # UndefinedBehaviorSanitizer specific errors
        # see https://github.com/llvm/llvm-project/blob/main/compiler-rt/lib/ubsan/ubsan_checks.inc
        if "ubsanitizer" in stderr or "ubsan" in stderr or "runtime error" in stderr:
            if "signed-integer-overflow" in stderr:
                return "ubsan_signed_overflow"
            elif "unsigned-integer-overflow" in stderr:
                return "ubsan_unsigned_overflow"
            elif "implicit-unsigned-integer-truncation" in stderr:
                return "ubsan_implicit_unsigned_trunc"
            elif "implicit-signed-integer-truncation" in stderr:
                return "ubsan_implicit_signed_trunc"
            elif "implicit-integer-sign-change" in stderr:
                return "ubsan_implicit_sign_change"
            elif "integer-divide-by-zero" in stderr or "division by zero" in stderr:
                return "ubsan_div_by_zero"
            elif "float-divide-by-zero" in stderr:
                return "ubsan_float_div_by_zero"
            elif "float-cast-overflow" in stderr:
                return "ubsan_float_cast_overflow"
            elif "shift exponent" in stderr and "out of bounds" in stderr:
                return "ubsan_shift_overflow"
            elif "invalid-shift-base" in stderr:
                return "ubsan_invalid_shift_base"
            elif "invalid-shift-exponent" in stderr:
                return "ubsan_invalid_shift_exponent"
            elif "pointer-overflow" in stderr:
                return "ubsan_pointer_overflow"
            elif "nullptr-with-offset" in stderr:
                return "ubsan_nullptr_offset"
            elif "nullptr-with-nonzero-offset" in stderr:
                return "ubsan_nullptr_nonzero_offset"
            elif "nullptr-after-nonzero-offset" in stderr:
                return "ubsan_nullptr_after_offset"
            elif "null-pointer-use" in stderr or (
                "null pointer" in stderr and ("load" in stderr or "store" in stderr)
            ):
                return "ubsan_null_deref"
            elif "misaligned-pointer-use" in stderr or "misaligned address" in stderr:
                return "ubsan_misaligned"
            elif "alignment-assumption" in stderr:
                return "ubsan_alignment_assumption"
            elif "insufficient-object-size" in stderr:
                return "ubsan_insufficient_object_size"
            elif "out-of-bounds-index" in stderr or "index out of bounds" in stderr:
                return "ubsan_bounds"
            elif "local-out-of-bounds" in stderr:
                return "ubsan_local_bounds"
            elif (
                "non-positive-vla-index" in stderr
                or "variable length array bound" in stderr
            ):
                return "ubsan_vla_bound"
            elif "invalid-bool-load" in stderr:
                return "ubsan_invalid_bool"
            elif "invalid-enum-load" in stderr:
                return "ubsan_invalid_enum"
            elif "function-type-mismatch" in stderr or (
                "call to function" in stderr and "invalid" in stderr
            ):
                return "ubsan_function_type_mismatch"
            elif "invalid-null-return" in stderr:
                return "ubsan_invalid_null_return"
            elif "invalid-null-argument" in stderr:
                return "ubsan_invalid_null_arg"
            elif "dynamic-type-mismatch" in stderr:
                return "ubsan_dynamic_type_mismatch"
            elif "cfi-bad-type" in stderr:
                return "ubsan_cfi_bad_type"
            elif "invalid-builtin-use" in stderr:
                return "ubsan_invalid_builtin"
            elif "invalid-objc-cast" in stderr:
                return "ubsan_invalid_objc_cast"
            elif "unreachable-call" in stderr:
                return "ubsan_unreachable"
            elif "missing-return" in stderr:
                return "ubsan_missing_return"
            else:
                print("UBSanitizer error not categorized!")
                return "ubsan_other"

        # Non-sanitizer crashes
        if "segmentation fault" in stderr or "segfault" in stderr:
            return "segfault_no_sanitizer"
        elif "assertion" in stderr or "assert" in stderr:
            return "assertion"
        elif "abort" in stderr:
            return "abort_no_sanitizer"

        # Signal-based categorization as fallback
        if returncode == 139:  # SIGSEGV
            return "signal_segv"
        elif returncode == 134:  # SIGABRT (common with sanitizer aborts)
            return "signal_abrt"
        elif returncode == 136:  # SIGFPE
            return "signal_fpe"
        elif returncode == 6:  # SIGABRT
            return "signal_abrt"

        return f"exit_code_{returncode}"

    def handle_crash(self, test_input: TestInput, observation: ExecutionResult):
        """Categorize crash input and save it."""
        category: str = self._categorize_crash(observation)

        # Update count for this category
        self.crash_counts[category] = self.crash_counts.get(category, 0) + 1

        # simple logic to limit crashes per category
        if self.crash_counts[category] > self.max_errors_per_category:
            return

        filename = f"{category}_{self.crash_counts[category]}.cnf"
        crash_file = self.crash_dir / filename
        crash_file.write_text(test_input.content)
