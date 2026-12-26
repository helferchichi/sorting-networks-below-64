#!/usr/bin/env python3
"""Cross-check the printed table, Lean source literals and arithmetic.

This deliberately small reader is specific to this edition, not a verifier
for Lean. It should stop if the format changes. check_child.py performs
the numerical checks separately, without reading either text.
"""
from fractions import Fraction
from pathlib import Path
import re

from check_child import ROWS, need, price


ROOT = Path(__file__).resolve().parents[1]


def integer(s):
    need(re.fullmatch(r"[1-9]\d{0,2}(?:,\d{3})*", s), ("thousands grouping", s))
    return int(s.replace(",", ""))


def guide_rows(guide):
    block = guide.split("| All-width ", 1)[1].split("\n\n", 1)[0]
    rows = []
    for line in block.splitlines()[2:]:
        need(line.startswith("| ") and line.endswith(" |"), line)
        c, hs, b, h2, k = line[2:-2].split(" | ")
        rows.append((Fraction(c), tuple(map(integer, hs.split(", "))),
                     integer(b), integer(h2), integer(k)))
    return rows


def lean_rows(audit):
    block = audit.split("def Table (n : ℕ) (d : ℝ) : Prop :=", 1)[1]
    block = block.split("  Row n d Grouped.previous ", 1)[0]
    rows = []
    for line in block.splitlines():
        if line.startswith("  Row "):
            match = re.fullmatch(r"  Row n d (\d+|\(\d+/\d+\)) (\d+) (\d+) ∧", line)
            need(match, ("Lean table row", line))
            c, b, k = match.groups()
            rows.append((Fraction(c.strip("()")), int(b), int(k)))
    return rows


def compare(guide, audit, bounds):
    printed, formal = guide_rows(guide), lean_rows(audit)
    need(len(printed) == len(formal) == len(ROWS) == 28, "row count")
    schedules = re.findall(
        r"^def ((?:base|tail|early)[\d_]+) : Param := schedule ([\d ]+) \(by decide\)$",
        bounds, re.M)
    need(len(schedules) == len(dict(schedules)) == 57, "schedule count")
    schedules = {key: tuple(map(int, data.split())) for key, data in schedules}
    need(schedules["early66"] == price(184)[3], "early66")
    for row, statement, expected in zip(printed, formal, ROWS):
        target, h1, offset, h2, d, k = expected
        c = Fraction(target)
        key = target.replace(".", "_")
        hs = (184, h1) if c == 66 else (h1,)
        if c == 66:
            x1, a1, b1, *_ = price(184)
            x2, a2, b2, *_ = price(h1)
            s, t = Fraction(a1, x1)-c, Fraction(a2, x2)-c
            need(s > 0 > t and b2 == offset, "intersection slopes")
            peak = b1+s*((b2-b1)/(s-t))
            offset = -(-peak.numerator//peak.denominator)
            need(f"+{peak.numerator}/{peak.denominator}) := by" in bounds, "exact switch")
        need(row == (c, hs, offset, h2, k), ("guide", target, row))
        need(statement == (c, offset, k), ("Lean", target, statement))
        need(schedules["base"+key] == price(h1)[3], ("base", target))
        need(schedules["tail"+key] == price(h2)[3], ("tail", target))
        literals = f"last_cell tail{key} {c.numerator} {c.denominator} {d} {k} (by decide) hn"
        need(bounds.count(literals) == 1, ("partial block", target))
        print(f"{target}: B={offset}, K={k}, h={hs}, tail h={h2}, d={d}.")
    print("PASS: 28 guide rows, 28 Lean rows, 57 schedules and all first-block witnesses agree.")


if __name__ == "__main__":
    compare((ROOT/"Child-entropy-compression-proof-guide.md").read_text(encoding="utf-8"),
            (ROOT/"AKS701/ChildAudit.lean").read_text(encoding="utf-8"),
            (ROOT/"AKS701/ChildBounds.lean").read_text(encoding="utf-8"))
