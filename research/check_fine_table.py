#!/usr/bin/env python3
"""Compare the new guide, the Lean table, and arithmetic from check_fine.

Use --search to reproduce the three all-width intersections in the
specified finite search window. This is not a claim of global minimality.
"""
from fractions import Fraction as F
from pathlib import Path
from sys import argv
import re

from check_fine import ROWS, price, need, ceil
from check_child_table import guide_rows

ROOT = Path(__file__).resolve().parents[1]
SWITCH = {
    "65": (8178,8768,F(11183296305764100,92801),F(263778369602195,92801)),
    "64.99": (14424,15370,F(1108447208479950248,3339653),F(399462436172077687,83491325)),
    "64.98": (37374,38295,F(6853417471910658556,3573399),F(1106828838721248053,89334975)),
}


def hull():
    lines = []
    for h in range(8,55000):
        x,q,z,*_ = price(h)
        lines.append((F(q,x),z,h))
    lines.sort(key=lambda p:(-p[0],p[1]))
    env = []
    for t,z,h in lines:
        while env:
            s,w,_,e = env[-1]
            if t == s:
                break
            r = (z-w)/(s-t)
            if e < r:
                break
            env.pop()
        if not env:
            env.append((t,z,h,F(0)))
        elif s != t:
            env.append((t,z,h,r))
    for label,expected in SWITCH.items():
        c = F(label)
        j = next(i for i,(s,_,_,_) in enumerate(env) if s <= c)
        t,z,h,L = env[j]
        s,w,i,_ = env[j-1]
        peak = z+(t-c)*L
        need(peak == w+(s-c)*L and (i,h,L,peak) == expected, ("hull",label))
        print(f"Hull at {label}: h={i}, {h}; L={L}; peak={peak}.")


def lean_rows(audit):
    block = audit.split("def Table (n : ℕ) (d : ℝ) : Prop :=",1)[1]
    block = block.split("  Row n d Charged.coefficient ",1)[0]
    ans = []
    need("  Charged.Table n d ∧" in block, "prior table")
    for line in block.splitlines():
        if line.startswith("  Row "):
            match = re.fullmatch(r"  Row n d (\d+|\(\d+/\d+\)) (\d+) (\d+) ∧", line)
            need(match, line)
            c,b,k = match.groups()
            ans.append((F(c.strip("()")),int(b),int(k)))
    return ans


def table():
    """Produce the guide entries from the arithmetic, independent of Lean."""
    for label,h,b,j,d,k in ROWS:
        hs = (h,)
        if label in SWITCH:
            i,l,cut,m = SWITCH[label]
            hs = (i,l)
            b = ceil(m.numerator,m.denominator)
        yield label,hs,b,j,k


def compare(guide, audit, bounds):
    printed,formal = guide_rows(guide),lean_rows(audit)
    need(len(printed) == len(formal) == len(ROWS) == 14, "row count")
    pairs = re.findall(
        r"^def ((?:base|tail|early|late)[\d_]+) : Param := schedule ([\d ]+) \(by decide\)$",
        bounds, re.M)
    need(len(pairs) == len(dict(pairs)) == 34, "schedule count")
    data = {name:tuple(map(int,v.split())) for name,v in pairs}
    for row,statement,entry,plain in zip(printed,formal,table(),ROWS):
        label,hs,b,j,k = entry
        _,h,z,_,d,_ = plain
        c = F(label)
        key = label.replace(".","_")
        need(row == (c,hs,b,j,k), ("guide",label,row))
        need(statement == (c,b,k), ("Lean",label,statement))
        need(data["base"+key] == price(h)[3] and z == price(h)[2], ("base",label))
        need(data["tail"+key] == price(j)[3], ("tail",label))
        need(bounds.count(f"last_cell tail{key} {c.numerator} {c.denominator} {d} {k} (by decide) hn") == 1,
             ("first cell",label))
        if label in SWITCH:
            i,l,L,m = SWITCH[label]
            for name,v in (("early",i),("late",l)):
                x,q,w,expected,_ = price(v)
                need(data[name+key] == expected, (name,label))
                need((F(q,x) > c) == (name == "early"), "sign")
                need(w+(F(q,x)-c)*L == m and b-1 < m <= b < z, "peak")
                need(f"all_sizes {name+key} {q} {x} {w} (by decide) hn" in bounds,"rate")
            need(f"+{m}) := by" in bounds and f"(({L.numerator}:ℝ)/{L.denominator})" in bounds,
                 ("switch literals",label))
        print(f"{label}: B={b}, K={k}, h={hs}, tail h={j}, d={d}.")
    print("PASS: 14 guide rows, 14 Lean rows, 34 schedules, 3 switches and all first-block witnesses agree.")


if __name__ == "__main__":
    if "--search" in argv:
        hull()
    if "--emit" in argv:
        for label,hs,b,j,k in table():
            h = ", ".join(f"{i:,}" for i in hs)
            print(f"| {label} | {h} | {b:,} | {j:,} | {k:,} |")
    else:
        compare((ROOT/"Sorting-networks-four-compression-bounds.md").read_text(encoding="utf-8"),
                (ROOT/"AKS701/FineAudit.lean").read_text(encoding="utf-8"),
                (ROOT/"AKS701/FineBounds.lean").read_text(encoding="utf-8"))
