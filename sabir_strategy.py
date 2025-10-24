import random
import re
from typing import List, Tuple

from models import MutationStrategy


class SabirStrategy(MutationStrategy):
    def __init__(self, rng: random.Random):
        super().__init__(rng)
        self.mutation_mode_counts = {"grammar": 0, "semi": 0, "random": 0}

    def _choose_mode(self) -> str:
        """Choose between grammar, semi, and random mutations."""
        WEIGHT_GRAMMAR = 60
        WEIGHT_SEMI = 30
        WEIGHT_RANDOM = 10

        total = WEIGHT_GRAMMAR + WEIGHT_SEMI + WEIGHT_RANDOM
        pick = self.rng.randint(1, total)

        if pick <= WEIGHT_GRAMMAR:
            return "grammar"
        if pick <= WEIGHT_GRAMMAR + WEIGHT_SEMI:
            return "semi"
        return "random"

        # ==================== DIMACS Parsing Helpers ====================

    def _parse_cnf(self, content: str) -> Tuple[List[str], int, List[List[int]]]:
        """Parse CNF content into (comments, num_vars, clauses)."""
        lines = content.splitlines()
        comments: List[str] = []
        num_vars = 1
        clauses: List[List[int]] = []

        MAX_VAR_LIMIT = 999999999

        for line in lines:
            s = line.strip()
            if not s:
                continue
            if s.startswith("c"):
                comments.append(line)
                continue
            if s.startswith("p cnf"):
                parts = s.split()
                try:
                    if len(parts) >= 4:
                        num_vars = max(1, min(int(parts[2]), MAX_VAR_LIMIT))
                except Exception:
                    num_vars = 1
                continue
            tokens = s.split()
            clause = []
            for tok in tokens:
                if tok == "0":
                    break
                try:
                    lit = int(tok)
                    if lit != 0:
                        clause.append(lit)
                except Exception:
                    continue
            if clause:
                clauses.append(clause)

        if not clauses:
            clauses = [[1]]

        return comments, num_vars, clauses

    def _clamp_literal(self, lit: int, max_var: int) -> int:
        sign = -1 if lit < 0 else 1
        var = abs(lit)
        max_allowed = min(max_var, 999999999)
        var = max(1, min(var, max_allowed))
        return sign * var

    def _build_cnf(
        self, comments: List[str], num_vars: int, clauses: List[List[int]]
    ) -> str:
        """Build a safe DIMACS string from components; removes tautologies/duplicates."""
        MAX_VAR = 999999999
        safe_max = min(num_vars, MAX_VAR)
        clamped_clauses: List[List[int]] = []
        actual_max_var = 0
        for clause in clauses:
            clamped = [self._clamp_literal(l, safe_max) for l in clause]
            seen = set()
            unique: List[int] = []
            for l in clamped:
                if l not in seen and -l not in seen:
                    unique.append(l)
                    seen.add(l)
                    actual_max_var = max(actual_max_var, abs(l))
            if unique:
                clamped_clauses.append(unique)
        if not clamped_clauses:
            clamped_clauses = [[1]]
            actual_max_var = 1
        header_max = max(actual_max_var, 1)
        lines = []
        if comments:
            lines.extend(comments)
        lines.append(f"p cnf {header_max} {len(clamped_clauses)}")
        for clause in clamped_clauses:
            lines.append(" ".join(str(l) for l in clause) + " 0")
        return "\n".join(lines) + "\n"

    # Semi-sensitive mutations
    def _mutate_semi(self, original_text: str) -> Tuple[str, str]:
        """Return (mutated_text, strategy_name)."""
        lines = original_text.splitlines()
        header_idx = None
        for i, ln in enumerate(lines):
            if ln.strip().startswith("p cnf"):
                header_idx = i
                break

        strategies = [
            "delete_line_without_header_update",
            "duplicate_line",
            "mismatch_header_counts",
            "remove_terminators",
            "insert_extra_clause_without_header",
            "shuffle_some_clauses",
            "delete_header",
            "move_header_late",
            "corrupt_header_values",
            "split_clause_multiline",
            "join_clauses_oneline",
            "comment_out_clause",
        ]
        strat = self.rng.choice(strategies)

        if strat == "delete_line_without_header_update" and len(lines) > 1:
            # Avoid deleting header
            del_idx = random.randrange(len(lines))
            if del_idx != header_idx:
                del lines[del_idx]

        elif strat == "duplicate_line" and lines:
            idx = random.randrange(len(lines))
            lines.insert(idx, lines[idx])

        elif strat == "mismatch_header_counts" and header_idx is not None:
            parts = lines[header_idx].split()
            if len(parts) >= 4:
                try:
                    nv = int(parts[2])
                    nc = int(parts[3])
                except Exception:
                    nv = max(1, random.randint(1, 10))
                    nc = max(1, random.randint(1, 10))
                nv += random.randint(-3, 5)
                nc += random.randint(-3, 5)
                nv = max(0, nv)
                nc = max(0, nc)
                lines[header_idx] = f"p cnf {nv} {nc}"

        elif strat == "remove_terminators":
            clause_idxs = [
                i
                for i, ln in enumerate(lines)
                if ln and not ln.strip().startswith(("c", "p"))
            ]
            if clause_idxs:
                for _ in range(random.randint(1, min(3, len(clause_idxs)))):
                    idx = random.choice(clause_idxs)
                    if lines[idx].rstrip().endswith("0"):
                        lines[idx] = lines[idx].rstrip()
                        if lines[idx].endswith(" 0"):
                            lines[idx] = lines[idx][:-2]
                        elif lines[idx].endswith("0"):
                            lines[idx] = lines[idx][:-1]

        elif strat == "insert_extra_clause_without_header":
            clause_line = (
                " ".join(
                    str(random.randint(1, 20) * random.choice([-1, 1]))
                    for _ in range(random.randint(1, 5))
                )
                + " 0"
            )
            insert_at = random.randint(0, len(lines))
            lines.insert(insert_at, clause_line)

        elif strat == "shuffle_some_clauses":
            clause_lines_with_idx = [
                (i, ln)
                for i, ln in enumerate(lines)
                if ln and not ln.strip().startswith(("c", "p"))
            ]
            if len(clause_lines_with_idx) > 3:
                indices = [i for i, ln in clause_lines_with_idx]
                shuffled_lines = [ln for i, ln in clause_lines_with_idx]
                random.shuffle(shuffled_lines)
                for i, ln in zip(indices, shuffled_lines):
                    lines[i] = ln

        # --- NEW: Delete header line ---
        elif strat == "delete_header" and header_idx is not None:
            del lines[header_idx]

        # --- NEW: Move header line to a later position ---
        elif strat == "move_header_late" and header_idx is not None and len(lines) > 1:
            header_line = lines.pop(header_idx)
            insert_at = random.randint(header_idx, len(lines))
            lines.insert(insert_at, header_line)

        # --- NEW: Corrupt header with non-int or negative values ---
        elif strat == "corrupt_header_values" and header_idx is not None:
            if random.choice([True, False]):
                lines[header_idx] = (
                    f"p cnf {random.randint(-10, -1)} {random.randint(1, 10)}"
                )
            else:
                lines[header_idx] = f"p cnf {random.randint(1, 10)} junk"

        # --- NEW: Split a clause across multiple lines ---
        elif strat == "split_clause_multiline":
            clause_idxs = [
                i
                for i, ln in enumerate(lines)
                if ln and not ln.strip().startswith(("c", "p"))
            ]
            if clause_idxs:
                idx = random.choice(clause_idxs)
                parts = lines[idx].split()
                if len(parts) > 2:
                    split_point = random.randint(1, len(parts) - 1)
                    line1 = " ".join(parts[:split_point])
                    line2 = " ".join(parts[split_point:])
                    lines[idx] = line1
                    lines.insert(idx + 1, line2)

        # --- NEW: Join two consecutive clauses on one line ---
        elif strat == "join_clauses_oneline":
            clause_idxs = [
                i
                for i, ln in enumerate(lines)
                if ln and not ln.strip().startswith(("c", "p"))
            ]
            if len(clause_idxs) > 1:
                idx1 = random.choice(clause_idxs)
                idx2 = idx1 + 1
                if idx2 in range(len(lines)) and not lines[idx2].strip().startswith(
                    ("c", "p")
                ):
                    lines[idx1] = lines[idx1] + " " + lines[idx2]
                    del lines[idx2]

        # --- NEW: Comment out a clause line ---
        elif strat == "comment_out_clause":
            clause_idxs = [
                i
                for i, ln in enumerate(lines)
                if i != header_idx and ln and not ln.strip().startswith("c")
            ]
            if clause_idxs:
                idx = random.choice(clause_idxs)
                lines[idx] = "c " + lines[idx]

        mutated = "\n".join(lines) + ("\n" if not original_text.endswith("\n") else "")
        return mutated, f"semi:{strat}"

    # Random mutations
    def _mutate_random(self, original_text: str) -> Tuple[str, str]:
        b = bytearray(original_text.encode("utf-8", errors="ignore"))
        strategies = [
            "bitflip",
            "byte_insert",
            "byte_delete",
            "truncate_mid",
            "random_unicode_inject",
            # --- New Strategies ---
            "inject_null_byte",
            "inject_control_chars",  # \n, \r, \t
            "chunk_duplicate",
            "chunk_overwrite",
        ]
        strat = random.choice(strategies)
        if not b:
            return original_text, f"random:{strat}"

        if strat == "bitflip":
            idx = random.randrange(len(b))
            bit = 1 << random.randrange(0, 8)
            b[idx] = b[idx] ^ bit

        elif strat == "byte_insert":
            idx = random.randrange(len(b) + 1)
            b.insert(idx, random.randint(0, 255))

        elif strat == "byte_delete":
            if len(b) > 1:
                idx = random.randrange(len(b))
                del b[idx]

        elif strat == "truncate_mid":
            if len(b) > 4:
                cut = random.randint(1, len(b) - 1)
                b = b[:cut]

        elif strat == "random_unicode_inject":
            idx = random.randrange(len(b) + 1)
            seq = "".join(
                chr(random.randint(0x20, 0x2FFF)) for _ in range(random.randint(1, 5))
            )
            seq_b = seq.encode("utf-8", errors="ignore")
            b = b[:idx] + seq_b + b[idx:]

        # --- NEW: Inject a NUL byte, classic parser killer ---
        elif strat == "inject_null_byte":
            idx = random.randrange(len(b) + 1)
            b.insert(idx, 0x00)

        # --- NEW: Inject common control chars ---
        elif strat == "inject_control_chars":
            idx = random.randrange(len(b) + 1)
            char = random.choice(b"\n\r\t\v\f")
            b.insert(idx, char)

        # --- NEW: Duplicate a random chunk of bytes ---
        elif strat == "chunk_duplicate" and len(b) > 2:
            max_chunk = min(50, len(b))
            chunk_len = random.randint(1, max_chunk)
            src_idx = random.randint(0, len(b) - chunk_len)
            chunk = b[src_idx : src_idx + chunk_len]

            dst_idx = random.randint(0, len(b))
            b = b[:dst_idx] + chunk + b[dst_idx:]

        # --- NEW: Overwrite a random chunk with random bytes ---
        elif strat == "chunk_overwrite" and len(b) > 2:
            max_chunk = min(50, len(b))
            chunk_len = random.randint(1, max_chunk)
            idx = random.randint(0, len(b) - chunk_len)
            for i in range(chunk_len):
                b[idx + i] = random.randint(0, 255)

        mutated = b.decode("utf-8", errors="ignore")
        return mutated, f"random:{strat}"

    def _mutate_grammar(self, comments: List[str], num_vars: int, clauses: List[List[int]]) -> Tuple[str, str]:
        strategies = [
            "flip_literal", "add_clause", "duplicate_clause",
            "delete_literal", "add_literal", "negate_clause",
            "increase_vars", "merge_clauses", "split_clause", "shuffle_clauses",
            "multi_mutation",
            "add_tautological_clause",  # Add (x or -x)
            "add_empty_clause",  # Add an empty clause (makes formula UNSAT)
            "swap_literals_in_clause",  # Swap (1 2 3) -> (1 3 2)
             "boundary_values" # Heavy mutation: 1->101, 2->5, etc.
        ]
        strat = self.rng.choice(strategies)

        clauses_c = [c.copy() for c in clauses]
        new_num_vars = num_vars
        if strat == "boundary_values":
            return self._mutate_grammar_boundary_values(comments, num_vars, clauses)
        if strat == "flip_literal" and clauses_c:
            ci = random.randrange(len(clauses_c))
            if clauses_c[ci]:
                li = random.randrange(len(clauses_c[ci]))
                clauses_c[ci][li] = -clauses_c[ci][li]

        elif strat == "delete_literal" and clauses_c:
            ci = random.randrange(len(clauses_c))
            if len(clauses_c[ci]) > 1:
                del clauses_c[ci][random.randrange(len(clauses_c[ci]))]

        elif strat == "add_literal" and clauses_c:
            ci = random.randrange(len(clauses_c))
            var = random.randint(1, max(1, num_vars))
            sign = random.choice([-1, 1])
            clauses_c[ci].append(sign * var)

        elif strat == "add_clause":
            num_lits = random.randint(1, min(6, max(1, num_vars)))
            c = []
            for _ in range(num_lits):
                v = random.randint(1, max(1, num_vars))
                c.append(random.choice([-1, 1]) * v)
            clauses_c.append(c)

        elif strat == "duplicate_clause" and clauses_c:
            clauses_c.append(clauses_c[random.randrange(len(clauses_c))].copy())

        elif strat == "negate_clause" and clauses_c:
            ci = random.randrange(len(clauses_c))
            clauses_c[ci] = [-l for l in clauses_c[ci]]


        elif strat == "increase_vars":
            # Add new variables
            increase = self.rng.randint(1, 100)
            new_num_vars = min(num_vars + increase, 999999999)
            if clauses and new_num_vars > num_vars:
                new_var = self.rng.randint(num_vars + 1, new_num_vars)
                ci = self.rng.randrange(len(clauses))
                clauses[ci].append(self.rng.choice([-1, 1]) * new_var)

        elif strat == "merge_clauses" and len(clauses_c) >= 2:
            a, b = random.sample(range(len(clauses_c)), 2)
            merged = clauses_c[a] + clauses_c[b]
            clauses_c[a] = merged
            del clauses_c[b]

        elif strat == "split_clause" and clauses_c:
            ci = random.randrange(len(clauses_c))
            c = clauses_c[ci]
            if len(c) >= 2:
                sp = random.randint(1, len(c) - 1)
                part1 = c[:sp]
                part2 = c[sp:]
                clauses_c[ci] = part1
                clauses_c.append(part2)

        elif strat == "shuffle_clauses":
            random.shuffle(clauses_c)

        # --- NEW: Add a tautological clause (e.g., 1 -1 0) ---
        elif strat == "add_tautological_clause":
            var = random.randint(1, max(1, num_vars))
            clauses_c.append([var, -var])

        # --- NEW: Add an empty clause (e.g., 0) ---
        elif strat == "add_empty_clause":
            clauses_c.append([])  # _build_cnf should format this as "0"

        # --- NEW: Swap two literals in a random clause ---
        elif strat == "swap_literals_in_clause" and clauses_c:
            ci = random.randrange(len(clauses_c))
            c = clauses_c[ci]
            if len(c) >= 2:
                i, j = random.sample(range(len(c)), 2)
                c[i], c[j] = c[j], c[i]

        elif strat == "multi_mutation":
            ops = [
                "flip_literal", "add_literal", "delete_literal", "negate_clause",
                "swap_literals_in_clause", "split_clause"
            ]
            times = random.randint(2, 5)
            for _ in range(times):
                op = random.choice(ops)
                if op == "flip_literal" and clauses_c:
                    ci = random.randrange(len(clauses_c))
                    if clauses_c[ci]:
                        li = random.randrange(len(clauses_c[ci]))
                        clauses_c[ci][li] = -clauses_c[ci][li]
                elif op == "add_literal" and clauses_c:
                    ci = random.randrange(len(clauses_c))
                    clauses_c[ci].append(random.choice([-1, 1]) * random.randint(1, max(1, num_vars)))
                elif op == "delete_literal" and clauses_c:
                    ci = random.randrange(len(clauses_c))
                    if len(clauses_c[ci]) > 1:
                        del clauses_c[ci][random.randrange(len(clauses_c[ci]))]
                elif op == "negate_clause" and clauses_c:
                    ci = random.randrange(len(clauses_c))
                    clauses_c[ci] = [-l for l in clauses_c[ci]]
                elif op == "swap_literals_in_clause" and clauses_c:
                    ci = random.randrange(len(clauses_c))
                    c = clauses_c[ci]
                    if len(c) >= 2:
                        i, j = random.sample(range(len(c)), 2)
                        c[i], c[j] = c[j], c[i]
                elif op == "split_clause" and clauses_c:
                    ci = random.randrange(len(clauses_c))
                    c = clauses_c[ci]
                    if len(c) >= 2:
                        sp = random.randint(1, len(c) - 1)
                        clauses_c[ci] = c[:sp]
                        clauses_c.append(c[sp:])

        mutated = self._build_cnf(comments, new_num_vars, clauses_c)
        return mutated, f"grammar:{strat}"

    def _mutate_grammar_boundary_values(self, comments: List[str], num_vars: int, clauses: List[List[int]]) -> Tuple[
        str, str]:
        """
        Generate grammar-aware CNF with interesting boundary values that often trigger bugs.
        Uses values like INT_MAX, UINT_MAX, LONG_MAX, 0, -1, 1 as both literals and structural sizes.
        """
        # Interesting boundary values for 32-bit and 64-bit systems
        INTERESTING_VALUES = [
            0,  # Zero
            1,  # One
            -1,  # Negative one
            2,  # Small positive
            -2,  # Small negative
            127,  # SCHAR_MAX
            128,  # SCHAR_MAX + 1
            -128,  # SCHAR_MIN
            -129,  # SCHAR_MIN - 1
            255,  # UCHAR_MAX
            256,  # UCHAR_MAX + 1
            32767,  # SHRT_MAX (16-bit)
            32768,  # SHRT_MAX + 1
            -32768,  # SHRT_MIN
            -32769,  # SHRT_MIN - 1
            65535,  # USHRT_MAX
            65536,  # USHRT_MAX + 1
            2147483647,  # INT_MAX (32-bit)
            2147483648,  # INT_MAX + 1 (overflows to negative in 32-bit)
            -2147483648,  # INT_MIN (32-bit)
            -2147483649,  # INT_MIN - 1
            4294967295,  # UINT_MAX (32-bit)
            4294967296,  # UINT_MAX + 1
            9223372036854775807,  # LONG_MAX (64-bit)
            -9223372036854775808,  # LONG_MIN (64-bit)
            # Powers of 2 (common overflow boundaries)
            1024, 2048, 4096, 8192, 16384,
            # Near max var limit
            999999999,  # Near our MAX_VAR_LIMIT
            999999998,
            # Common off-by-one values
            10, 100, 1000, 10000, 100000,
        ]

        strategies = [
            "boundary_literals_only",
            "boundary_num_vars",
            "boundary_num_clauses",
            "mixed_boundary_extreme",
            "large_file_boundary_vars",
            "zero_and_negative_vars",
            "max_everything",
            "minimal_with_boundary",
            "alternating_boundary_pattern",
        ]

        strat = self.rng.choice(strategies)
        new_clauses = []
        new_num_vars = num_vars

        if strat == "boundary_literals_only":
            # Use only interesting boundary values as literals
            num_clauses = random.randint(1, 20)
            for _ in range(num_clauses):
                clause_len = random.randint(1, 5)
                clause = []
                for _ in range(clause_len):
                    val = random.choice(INTERESTING_VALUES)
                    # Make it a literal (positive or negative, but skip if val is 0)
                    if val == 0:
                        val = 1
                    lit = val if random.random() > 0.5 else -val
                    clause.append(lit)
                new_clauses.append(clause)

            # Set num_vars to max literal used
            max_var = max((abs(lit) for clause in new_clauses for lit in clause), default=1)
            new_num_vars = max_var

        elif strat == "boundary_num_vars":
            # Set num_vars to an interesting boundary value
            new_num_vars = random.choice([v for v in INTERESTING_VALUES if v > 0])
            new_num_vars = min(new_num_vars, 999999999)  # Respect our limit

            # Generate clauses using variables up to this boundary
            num_clauses = random.randint(1, 10)
            for _ in range(num_clauses):
                clause_len = random.randint(1, 4)
                clause = []
                for _ in range(clause_len):
                    # Use vars near the boundary
                    if random.random() < 0.5:
                        var = random.randint(1, min(100, new_num_vars))
                    else:
                        var = random.randint(max(1, new_num_vars - 10), new_num_vars)
                    clause.append(var * random.choice([-1, 1]))
                new_clauses.append(clause)

        elif strat == "boundary_num_clauses":
            # Set number of clauses to an interesting boundary value
            num_clauses_target = random.choice([v for v in INTERESTING_VALUES if 0 < v < 100000])
            new_num_vars = random.randint(1, 100)

            for _ in range(num_clauses_target):
                clause_len = random.randint(1, 3)
                clause = [random.randint(1, new_num_vars) * random.choice([-1, 1]) for _ in range(clause_len)]
                new_clauses.append(clause)

        elif strat == "mixed_boundary_extreme":
            # Mix small and extremely large values in same clause
            num_clauses = random.randint(3, 15)
            extreme_vals = [1, -1, 2147483647, -2147483648, 999999999, -999999999]

            for _ in range(num_clauses):
                clause = []
                # Mix extreme and normal values
                clause.append(random.choice(extreme_vals))
                clause.append(random.randint(1, 10) * random.choice([-1, 1]))
                clause.append(random.choice(INTERESTING_VALUES[:10]))
                new_clauses.append(clause)

            max_var = max((abs(lit) for clause in new_clauses for lit in clause), default=1)
            new_num_vars = max_var

        elif strat == "large_file_boundary_vars":
            # Create a large file with boundary values
            # This tests parser buffer handling
            new_num_vars = random.choice([65535, 2147483647, 999999999])
            num_clauses = random.choice([1000, 10000, 65535])

            for _ in range(num_clauses):
                clause_len = random.randint(1, 3)
                clause = []
                for _ in range(clause_len):
                    # Use both small and large vars
                    if random.random() < 0.3:
                        var = random.choice(INTERESTING_VALUES[:20])
                    else:
                        var = random.randint(1, min(1000, new_num_vars))
                    if var <= 0:
                        var = 1
                    clause.append(var * random.choice([-1, 1]))
                new_clauses.append(clause)

        elif strat == "zero_and_negative_vars":
            # Try to use 0 and negative numbers as variable indices (invalid!)
            # This tests error handling
            new_num_vars = random.choice([10, 100, 1000])
            num_clauses = random.randint(5, 20)

            for _ in range(num_clauses):
                clause = []
                for _ in range(random.randint(1, 4)):
                    # Intentionally use problematic values
                    if random.random() < 0.3:
                        lit = random.choice([0, -0, 1, -1])
                    else:
                        lit = random.randint(-100, 100)
                        if lit == 0:
                            lit = 1
                    clause.append(lit)
                if clause:  # Ensure non-empty
                    new_clauses.append(clause)

        elif strat == "max_everything":
            # Push everything to maximum safe values
            new_num_vars = 999999999
            num_clauses = random.choice([10000, 65535, 100000])

            # Use literals near the max var range
            for _ in range(num_clauses):
                clause = []
                for _ in range(random.randint(1, 5)):
                    # Concentrate on high variable numbers
                    var = random.randint(999999990, 999999999)
                    clause.append(var * random.choice([-1, 1]))
                new_clauses.append(clause)

        elif strat == "minimal_with_boundary":
            # Minimal structure but with boundary value literals
            new_num_vars = random.choice(INTERESTING_VALUES[:15])
            if new_num_vars <= 0:
                new_num_vars = 1

            # Just 1-3 clauses with interesting literals
            for _ in range(random.randint(1, 3)):
                clause = [random.choice(INTERESTING_VALUES[:20])]
                if clause[0] == 0:
                    clause[0] = 1
                clause[0] = abs(clause[0]) * random.choice([-1, 1])
                new_clauses.append(clause)

        elif strat == "alternating_boundary_pattern":
            # Create patterns with alternating boundary values
            new_num_vars = 1000
            num_clauses = 100

            pattern_vals = [1, -1, 32767, -32768, 2147483647, -2147483648]
            for i in range(num_clauses):
                clause = []
                for j in range(3):
                    val = pattern_vals[(i + j) % len(pattern_vals)]
                    if val == 0:
                        val = 1
                    clause.append(abs(val) * random.choice([-1, 1]))
                new_clauses.append(clause)

        # Ensure we have at least one valid clause
        if not new_clauses:
            new_clauses = [[1]]
            new_num_vars = 1

        # Build the CNF
        mutated = self._build_cnf(comments, new_num_vars, new_clauses)
        return mutated, f"grammar_boundary:{strat}"

    def _check_cnf_grammar(self, cnf_text: str) -> bool:
        """
        Check if CNF text follows DIMACS grammar.
        Returns True if syntactically valid, False otherwise.
        """

        lines = [l.strip() for l in cnf_text.strip().splitlines() if l.strip() and not l.startswith('c')]

        # Find header line
        header = None
        for line in lines:
            if line.startswith('p '):
                header = line
                break

        if not header:
            return False

        # Parse header
        m = re.match(r"p\s+cnf\s+(\d+)\s+(\d+)", header)
        if not m:
            return False

        num_vars, num_clauses = int(m.group(1)), int(m.group(2))

        # Collect clause lines (after header)
        clause_lines = [l for l in lines if not l.startswith('p ')]
        if not clause_lines:
            return False

        # Check each clause
        valid_clause_count = 0
        for cline in clause_lines:
            parts = cline.split()
            if not parts:
                return False

            # Must end with 0
            if parts[-1] != '0':
                return False

            # All other parts must be integers
            for p in parts[:-1]:
                try:
                    lit = int(p)
                except ValueError:
                    return False
                if lit == 0:
                    return False
                if abs(lit) > num_vars:
                    return False
            valid_clause_count += 1

        # Compare clause count to header
        if valid_clause_count != num_clauses:
            return False

        return True

    def mutate(self, candidate_text: str, maybe_splice_text: str | None = None) -> str:
        """Main mutation entry point. Returns mutated CNF text."""
        # Choose mutation mode
        comments, num_vars, clauses = self._parse_cnf(candidate_text)
        mode = self._choose_mode()
        self.mutation_mode_counts[mode] = self.mutation_mode_counts.get(mode, 0) + 1

        if mode == "grammar":
            if not self._check_cnf_grammar(candidate_text):
                mode= "semi"
            else:
                comments, num_vars, clauses = self._parse_cnf(candidate_text)
                mutated_text, strat = self._mutate_grammar(comments, num_vars, clauses)
        if mode == "semi":
            mutated_text, strat = self._mutate_semi(candidate_text)
        else:
            mutated_text, strat = self._mutate_random(candidate_text)


        return mutated_text
