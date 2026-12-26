#!/usr/bin/env python3
"""Cross-check the human table, the Lean table and the prices of all 46 cards.

This small format-specific reader is not a proof checker. check_faces.py
recomputes the prices independently of the Lean source and the guide.
"""
from fractions import Fraction as F
from pathlib import Path
from sys import argv
import re

from check_child_table import guide_rows
from check_faces import ROWS, check_h, price, need

ROOT = Path(__file__).resolve().parents[1]
GUIDE = "Sorting-networks-separated-compression.md"


def lean_rows(audit):
    section = audit.split("def Table (n : ℕ) (d : ℝ) : Prop :=", 1)[1]
    section = section.split("theorem rows ", 1)[0]
    need("  Second.Table n d ∧" in section, "prior table")
    need("  (n ≤ 2^126 → d ≤ coefficient*Real.logb 2 n) ∧" in section, "prefix")
    need("16050*Real.sqrt (Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128))" in section,
         "adaptive remainder")
    ans = []
    for line in section.splitlines():
        if line.startswith("  Row "):
            m = re.fullmatch(r"  Row n d (\d+|\(\d+/\d+\)) (\d+) (\d+) ∧", line)
            need(m, ("row syntax", line))
            coeff, b, k = m.groups()
            ans.append((F(coeff.strip("()")), int(b), int(k)))
    return ans


def schedules(source, count):
    raw = re.findall(r"^def ((?:base|tail|mid)[\d_]+) : Param := schedule ([\d ]+) \(by decide\)$",
                     source, re.M)
    need(len(raw) == len(dict(raw)) == count, ("schedule count", len(raw)))
    return {key: tuple(map(int, data.split())) for key, data in raw}


def compare(guide, audit, bounds):
    printed, formal = guide_rows(guide), lean_rows(audit)
    need(len(printed) == len(formal) == len(ROWS) == 16, "row count")
    cards = schedules(bounds, 32)
    for row, statement, expected in zip(printed, formal, ROWS):
        label, h, b, j, d, k = expected
        c = F(label)
        a, den = c.numerator, c.denominator
        key = label.replace(".", "_")
        need(row == (c, (h,), b, j, k), ("guide", label, row))
        need(statement == (c, b, k), ("Lean", label, statement))
        need(cards["base"+key] == price(h)[3] and b == price(h)[2], ("base", label))
        need(cards["tail"+key] == price(j)[3], ("tail", label))
        need(bounds.count(f"all_sizes base{key} {a} {den} {b} (by decide) hn") == 1,
             ("affine proof", label))
        need(bounds.count(f"last_cell tail{key} {a} {den} {d} {k} (by decide) hn") == 1,
             ("first cell", label))
        for theorem in ("affine", "depth"):
            need(audit.count(f"({theorem}_{key} h") >= 1, ("included proof", theorem, label))
        print(f"{label}: B={b}, K={k}, h={h}, tail h={j}, d={d}.")
    x, q, z, *_ = price(3689)
    need((x,q,z-q)==(29508,1886519,1181739657),"64 power bound")
    need(64*17524535651-(q*593892+z-q)==59 and
         64*x*593892-(q*593892+z)==580,"64 margins")
    x, q, z, *_ = price(15172)
    need((x,q,z-q)==(121372,7753731,4852142955),"63.9 power bound")
    need(639*304080432569-10*(q*2505360+z-q)==441 and
         639*x*2505360-10*(q*2505360+z)==6420,"63.9 scaled margins")
    print("PASS: 16 guide rows, 16 Lean rows, 32 schedules and all first cells agree.")


def envelope(source):
    cards = schedules(source, 14)
    pieces = re.findall(r"^  · exact patch (mid\d+) (\d+) (\d+) (\d+)$", source, re.M)
    thresholds = [int(t) for t in re.findall(r"^  rcases le_total s (\d+) with h\|h₀$", source, re.M)]
    need(len(pieces) == 14 and {p[0] for p in pieces} == set(cards), "adaptive cards")
    need(len(thresholds) == 15 and (thresholds[0], thresholds[-1]) == (730, 210000),
         "adaptive endpoints")
    for i, (name, ks, ls, us) in enumerate(pieces):
        h = int(name[3:])
        k, l, u = map(int, (ks, ls, us))
        need((l,u) == tuple(thresholds[i:i+2]) and l < u, ("patch coverage", name))
        need(cards[name] == price(h)[3], ("patch prices", name))
        x, q, z = check_h(h)
        diff = 1000*q - 63868*x
        den = (128+k)*1000*x
        need(diff >= 0 and (2**k)*(128+k) <= 128*l*l, ("convexity and log", name))
        margins = [den*(16050*t-z)-128*diff*t*t for t in (l,u)]
        need(min(margins) >= 0, ("endpoints", name, margins))
        print(f"  [{l}, {u}], h={h}, k={k}, integer endpoint margins {margins}.")
    print("PASS: 14 contiguous closed intervals from 730 to 210000 and 28 endpoint inequalities.")


if __name__ == "__main__":
    if "--emit" in argv:
        for label, h, b, j, _, k in ROWS:
            print(f"| {label} | {h:,} | {b:,} | {j:,} | {k:,} |")
    else:
        audit, bounds, variable = [
            (ROOT / "AKS701" / f"Face{s}.lean").read_text(encoding="utf-8")
            for s in ("Audit", "Bounds", "Envelope")
        ]
        compare((ROOT / GUIDE).read_text(encoding="utf-8"), audit, bounds)
        envelope(variable)
