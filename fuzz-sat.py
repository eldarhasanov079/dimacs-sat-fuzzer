"""
Structure-aware DIMACS mutators + occasional near-valid glitches & splicing

"""

import random
import subprocess
import tempfile
from pathlib import Path
from typing import List, Set, Tuple

from crash_handler import CrashHandler
from models import ExecutionResult, TestInput

INPUT_TIMEOUT = 2

strategy = None


class MutationStrategy:
    def __init__(self, rng: random.Random):
        self.rng = rng

    def mutate(self, candidate_text: str, maybe_splice_text: str | None = None) -> str:
        lines = candidate_text.strip().split("\n")
        header_idx, header, clauses, comments = self._split_dimacs(lines)

        # we choose one from here at random
        op = self._weighted_choice(
            {
                "flip_literal_sign": 0.18,
                "insert_literal": 0.10,
                "remove_literal": 0.09,
                "duplicate_clause": 0.07,
                "dedup_literals": 0.07,
                "unit_burst": 0.09,
                "fat_clause": 0.07,
                "inject_tautology": 0.06,
                "shuffle_clauses": 0.06,
                "header_nudge": 0.05,
                "header_glitch": 0.04,
                "splice": 0.04,
                "header_negative": 0.03,
                "header_huge": 0.03,
                "drop_terminator": 0.03,
                "literal_zero": 0.02,
                "empty_clause": 0.01,
            }
        )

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
        header_idx, header, clauses, comments = None, (0, 0), [], []
        for i, raw in enumerate(lines):
            s = raw.strip()
            if not s:
                continue
            if s.startswith("c"):
                comments.append(s)
            elif s.startswith("p cnf"):
                header_idx = i
                parts = s.split()
                v = (
                    int(parts[2])
                    if len(parts) > 2 and parts[2].lstrip("-").isdigit()
                    else 0
                )
                c = (
                    int(parts[3])
                    if len(parts) > 3 and parts[3].lstrip("-").isdigit()
                    else 0
                )
                header = (v, c)
            else:
                clauses.append(
                    s
                    if s.endswith(" 0") or s.endswith("\t0") or s.endswith(" 0 ")
                    else (s + " 0").replace(" 0 0", " 0")
                )
        return header_idx, header, clauses, comments

    def _format_header(self, header):
        v, c = header
        v = max(v, 0)
        c = max(c, 0)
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
        if not clauses:
            return clauses
        i = self.rng.randrange(len(clauses))
        lits = self._parse_clause(clauses[i])
        if not lits:
            return clauses
        j = self.rng.randrange(len(lits))
        lits[j] = -lits[j]
        clauses[i] = self._fmt_clause(lits)
        return clauses

    def _op_insert_literal(self, clauses, header):
        if not clauses:
            return clauses
        i = self.rng.randrange(len(clauses))
        lits = self._parse_clause(clauses[i])
        V, _ = header
        maxv = max(V, self._max_var_in(clauses), 1)
        newv = self.rng.randint(1, max(1, min(maxv * 2, maxv + 16)))
        if self.rng.random() < 0.5:
            newv = -newv
        lits.append(newv)
        clauses[i] = self._fmt_clause(lits)
        return clauses

    def _op_remove_literal(self, clauses):
        if not clauses:
            return clauses
        i = self.rng.randrange(len(clauses))
        lits = self._parse_clause(clauses[i])
        if not lits:
            return clauses
        j = self.rng.randrange(len(lits))
        del lits[j]
        clauses[i] = self._fmt_clause(lits)
        return clauses

    def _op_duplicate_clause(self, clauses):
        if not clauses:
            return clauses
        i = self.rng.randrange(len(clauses))
        clauses.insert(self.rng.randrange(len(clauses) + 1), clauses[i])
        return clauses

    def _op_dedup_literals(self, clauses):
        if not clauses:
            return clauses
        i = self.rng.randrange(len(clauses))
        lits = self._parse_clause(clauses[i])
        unique = []
        seen = set()
        for lit in lits:
            if lit not in seen:
                unique.append(lit)
                seen.add(lit)
        clauses[i] = self._fmt_clause(unique)
        return clauses

    def _op_unit_burst(self, clauses):
        if not clauses:
            return clauses
        k = max(1, len(clauses) // 10)
        idxs = self.rng.sample(range(len(clauses)), k=min(k, len(clauses)))
        for i in idxs:
            lits = self._parse_clause(clauses[i])
            if lits:
                clauses[i] = self._fmt_clause([self.rng.choice(lits)])
        return clauses

    def _op_fat_clause(self, clauses, header):
        if not clauses:
            return clauses
        i = self.rng.randrange(len(clauses))
        lits = self._parse_clause(clauses[i])
        V, _ = header
        maxv = max(V, self._max_var_in(clauses), 1)
        target_len = min(len(lits) + self.rng.randint(5, 20), maxv + 5)
        while len(lits) < target_len:
            v = self.rng.randint(1, max(1, min(maxv * 2, maxv + 64)))
            if self.rng.random() < 0.5:
                v = -v
            lits.append(v)
        clauses[i] = self._fmt_clause(lits)
        return clauses

    def _op_inject_tautology(self, clauses, header):
        if not clauses:
            return clauses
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
        k = max(1, len(target_clauses) // 8)
        pick = self.rng.sample(other_clauses, k=min(k, len(other_clauses)))
        insert_at = self.rng.randrange(len(target_clauses) + 1)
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
        if not clauses:
            return clauses
        i = self.rng.randrange(len(clauses))
        cl = clauses[i]
        if cl.endswith(" 0"):
            clauses[i] = cl[:-2]
        elif cl.endswith("\t0"):
            clauses[i] = cl[:-2]
        return clauses

    def _op_literal_zero(self, clauses):
        if not clauses:
            return clauses
        i = self.rng.randrange(len(clauses))
        lits = self._parse_clause(clauses[i])
        lits.append(0)
        clauses[i] = self._fmt_clause(lits)
        return clauses

    def _op_empty_clause(self, clauses):
        if not clauses:
            return clauses
        i = self.rng.randrange(len(clauses))
        clauses[i] = "0"
        return clauses


class MutationStrategy2:
    def __init__(self, rng: random.Random):
        self.rng = rng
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
        global strategy
        strategy = strat
        print("return text")

        return mutated_text


class SimpleFuzzer:
    """
    :sut_path: Path to the system under test (SUT) directory
    :seed_dir: Directory containing initial seed inputs
    :seed: Random seed for reproducibility
    :corpus_size: Maximum size of the corpus; not the same as the 20 we keep for submission
    """

    def __init__(
        self, sut_path: Path, seed_dir: Path, seed: int, corpus_size: int = 100
    ):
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
        while True:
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

            if is_new_crash:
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
            print(f"[Iter {self.iteration}] {strategy} -> {' | '.join(status_parts)}")
            print(
                f"  Stats: {total_crashes} crashes ({unique_types} types) | Coverage: {len(self.observations)} lines | Corpus: {len(self.corpus)}"
            )

            # TODO Ask Eldar for clarification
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
        # if obs.timeout:
        #     return True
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
            cmd = f"./runsat.sh {input_file} && gcov *.c &>/dev/null"
            proc = subprocess.run(
                ["bash", "-c", cmd],
                capture_output=True,
                text=False,
                timeout=INPUT_TIMEOUT,
                cwd=str(self.sut_path),
            )

            stdout = proc.stdout.decode(errors="ignore") if proc.stdout else ""
            stderr = proc.stderr.decode(errors="ignore") if proc.stderr else ""
            coverage = self._parse_coverage()  # Now cleans up after itself
            return ExecutionResult(proc.returncode, stdout, stderr, False, coverage)

        except subprocess.TimeoutExpired:
            # self._cleanup_coverage_artifacts()  # Clean up on timeout
            return ExecutionResult(-1, "", "TIMEOUT", True, set())
        except Exception as e:
            self._cleanup_coverage_artifacts()  # Clean up on any error
            return ExecutionResult(-1, "", f"ERROR: {e}", False, set())
        finally:
            try:
                Path(input_file).unlink(missing_ok=True)
            except Exception:
                pass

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
