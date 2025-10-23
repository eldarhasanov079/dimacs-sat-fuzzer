import random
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
            # --- New Strategies ---
            "delete_header",
            "move_header_late",
            "corrupt_header_values",
            "split_clause_multiline",
            "join_clauses_oneline",
            "comment_out_clause",
        ]
        strat = random.choice(strategies)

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

    def mutate(self, candidate_text: str, maybe_splice_text: str | None = None) -> str:
        """Main mutation entry point. Returns mutated CNF text."""
        # Choose mutation mode
        print("mutating")
        comments, num_vars, clauses = self._parse_cnf(candidate_text)
        mode = self._choose_mode()
        self.mutation_mode_counts[mode] = self.mutation_mode_counts.get(mode, 0) + 1

        # if mode == "grammar":
        #     mutated_text, strat = self._mutate_grammar(comments, num_vars, clauses)
        if mode == "semi":
            mutated_text, strat = self._mutate_semi(candidate_text)
        else:
            mutated_text, strat = self._mutate_random(candidate_text)
        print(f"Applied {mode} mutation: {strat}")
        print("return text")

        return mutated_text
