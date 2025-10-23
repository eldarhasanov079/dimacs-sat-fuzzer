import random

from models import MutationStrategy


class EldarStrategy(MutationStrategy):
    def __init__(self, rng: random.Random):
        super().__init__(rng)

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
