from pathlib import Path
import shutil
import json
import hashlib
import re
from datetime import datetime
from typing import Set

MAX_ERRORS_PER_CATEGORY = 20


class CrashHandler:
    """
    Handles crashes detected during fuzzing by saving the inputs that caused them.
    Categorizes crashes into buckets for easier analysis and deduplication.
    TODO: de-duplicate crashes past 20
    """

    def __init__(self):
        # separate metadata and crash inputs for testing, since LabTS complains about too many files
        self.crash_metadata_dir = Path("crash-metadata")
        if self.crash_metadata_dir.exists():
            shutil.rmtree(self.crash_metadata_dir)
        self.crash_metadata_dir.mkdir(exist_ok=True)

        self.crash_dir = Path("fuzzed-tests")
        if self.crash_dir.exists():
            shutil.rmtree(self.crash_dir)
        self.crash_dir.mkdir(exist_ok=True)
        self.crash_counts = {}  # Track count per category
        self.max_errors_per_category = MAX_ERRORS_PER_CATEGORY
        self.seen_fingerprints: Set[str] = set()

    def _normalize_sanitizer_output(self, text: str) -> str:
        """
        Replace any run-time specific values(memory adresses, thread IDs, etc. with default values)
        """
        if not text:
            return ""

        # Remove hex addresses (0x.....)
        normalized = re.sub(r"0x[0-9a-fA-F]+", "0xADDR", text)

        # Remove memory addresses in different formats
        normalized = re.sub(r"\b[0-9a-fA-F]{8,16}\b", "ADDR", normalized)

        # Remove thread IDs
        normalized = re.sub(r"T\d+", "T#", normalized)
        normalized = re.sub(r"thread \d+", "thread #", normalized, flags=re.IGNORECASE)

        # Remove ASan process IDs (==6654==)
        normalized = re.sub(r"==\d+==", "==PID==", normalized)
        # Remove PID
        normalized = re.sub(r"pid \d+", "pid #", normalized, flags=re.IGNORECASE)
        normalized = re.sub(
            r"process \d+", "process #", normalized, flags=re.IGNORECASE
        )

        # Remove specific byte sizes that vary
        normalized = re.sub(r"\b\d+ byte(s)?\b", "N bytes", normalized)

        # Remove allocation/deallocation addresses
        normalized = re.sub(
            r"allocated by thread T\d+ here:",
            "allocated by thread T# here:",
            normalized,
        )
        normalized = re.sub(
            r"freed by thread T\d+ here:", "freed by thread T# here:", normalized
        )

        # Remove stack frame numbers
        normalized = re.sub(r"#\d+\s+0x[0-9a-fA-F]+", "#N 0xADDR", normalized)

        # Keep only the first few lines of stack traces for signature
        lines = normalized.splitlines()
        signature_lines = []
        stack_depth = 0
        for line in lines:
            # Include error messages and first few stack frames
            if any(
                kw in line.lower()
                for kw in [
                    "error",
                    "overflow",
                    "sanitizer",
                    "violation",
                    "free",
                    "alloc",
                ]
            ):
                signature_lines.append(line)
            elif "#N" in line and stack_depth < 5:  # Keep first 5 stack frames
                signature_lines.append(line)
                stack_depth += 1

        return "\n".join(signature_lines)

    def _categorize_crash(self, observation) -> str:
        """
        Categorize crash based on execution result using inclusive string matching.
        Returns a short category string.
        """
        returncode = getattr(observation, "returncode", None)
        stderr = getattr(observation, "stderr", "") or ""
        s = stderr.lower()

        if getattr(observation, "timeout", False):
            return "timeout"

        # https://github.com/llvm/llvm-project/blob/main/compiler-rt/lib/asan/asan_errors.h
        # https://learn.microsoft.com/en-us/cpp/sanitizers/asan-error-examples?view=msvc-170
        # seems like its pretty hard to find all possible ASan/UBSan errors, not sure if you can find more
        if (
            "addresssanitizer" in stderr
            or "asan" in stderr
            or "address sanitizer" in stderr
        ):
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
            elif "implicit-integer-sign-change.py" in stderr:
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

        # Memory / Thread sanitizers
        if "msan" in s or "memorysanitizer" in s or "memory sanitizer" in s:
            print("memory sanitizer error")
            return "msan"
        if "tsan" in s or "threadsanitizer" in s or "thread sanitizer" in s:
            print("thread sanitizer error")
            return "tsan"

        # Non-sanitizer crashes
        if "segmentation fault" in s or "segfault" in s:
            return "segfault_no_sanitizer"
        if "stack overflow" in s:
            return "stack_overflow"
        if "assertion" in s or "assert " in s:
            return "assertion"
        if "abort" in s:
            return "abort_no_sanitizer"
        if "floating point exception" in s or "fpe" in s:
            return "fpe"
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

    def _make_fingerprint(self, category: str, observation, test_input) -> str:
        """
        Build a dedupe fingerprint from category and normalized sanitizer signature.
        This ensures bugs with different addresses/line numbers are recognized as same.
        """
        stderr = getattr(observation, "stderr", "") or ""
        normalized_sig = self._normalize_sanitizer_output(stderr)

        # Hash only the category and normalized signature
        h = hashlib.sha1()
        h.update(category.encode("utf8"))
        h.update(b"|")
        h.update(normalized_sig.encode("utf8", "ignore"))

        return h.hexdigest()

    def _next_index_for_category(self, category_dir: Path) -> int:
        """Return next index (1-based) for files in category directory."""
        if not category_dir.exists():
            return 1
        max_idx = 0
        for p in category_dir.iterdir():
            name = p.name
            try:
                idx = int(name.lstrip("0") or "0")
                if idx > max_idx:
                    max_idx = idx
            except Exception:
                continue
        return max_idx + 1

    def handle_crash(self, test_input, observation) -> (bool, str):
        """
        Categorize crash input, deduplicate, and save metadata and artifacts.
        Returns True if this is a new crash that was saved, False if duplicate/capped.
        """
        try:
            category = self._categorize_crash(observation)
        except Exception:
            category = "uncategorized"

        # Build fingerprint for dedupe
        try:
            fingerprint = self._make_fingerprint(category, observation, test_input)
        except Exception:
            fingerprint = None
            print("Failed to build fingerprint")

        # If we've seen this fingerprint, skip saving duplicates (but still update counts)
        if fingerprint and fingerprint in self.seen_fingerprints:
            self.crash_counts[category] = self.crash_counts.get(category, 0) + 1
            return False, category  # Duplicate

        # Respect per-category cap
        self.crash_counts[category] = self.crash_counts.get(category, 0) + 1
        if self.crash_counts[category] > self.max_errors_per_category:
            return False, category  # At cap

        # Mark fingerprint as seen
        self.seen_fingerprints.add(fingerprint)

        # Prepare category directory and index
        category_dir = self.crash_dir / category
        category_dir.mkdir(parents=True, exist_ok=True)
        idx = self._next_index_for_category(category_dir)
        idx_str = f"{idx:04d}"
        crash_base = category_dir / idx_str
        crash_base.mkdir(parents=True, exist_ok=True)
        cnf_path = crash_base / f"{idx_str}.cnf"

        # Separate metadata and crash inputs for testing, since LabTS complains about too many files
        metadata_category_dir = self.crash_metadata_dir / category
        metadata_category_dir.mkdir(parents=True, exist_ok=True)
        metadata_crash_base = metadata_category_dir / idx_str
        metadata_crash_base.mkdir(parents=True, exist_ok=True)
        meta_path = metadata_crash_base / f"{idx_str}.meta.json"

        # Metadata
        meta = {
            "category": category,
            "fingerprint": fingerprint,
            "returncode": getattr(observation, "returncode", None),
            "timeout": getattr(observation, "timeout", False),
            "coverage_count": len(getattr(observation, "coverage", []) or []),
            "coverage_lines": sorted(list(getattr(observation, "coverage", []) or [])),
            "normalized_signature": self._normalize_sanitizer_output(
                getattr(observation, "stderr", "") or ""
            )[:500],
            "stderr": (getattr(observation, "stderr", "") or "").splitlines(),
            "stdout": (getattr(observation, "stdout", "") or "").splitlines(),
        }

        # Write artifacts
        try:
            content = getattr(test_input, "content", "") or ""
            cnf_path.write_text(content)
            meta_path.write_text(json.dumps(meta, indent=2))
            print(
                f"[CrashHandler] ✓ Saved NEW crash {category}/{idx_str} (fingerprint {fingerprint[:8]})."
            )
            return True, category  # New crash saved
        except Exception as e:
            print(
                f"[CrashHandler] Failed to save crash artifacts for category={category}: {e}"
            )
            return False, category
