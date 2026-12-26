#!/usr/bin/env python3
"""Run the four comparator lists printed by the optional Lean generator.

This checks the concrete output, not the universal theorem. The Lean
proof does not use the Python checks or the result of evaluating wires.
"""
from ast import literal_eval
from itertools import permutations, product
from pathlib import Path
from sys import argv


def require(ok, data):
    if not ok:
        raise ValueError(data)


def check(n, layers, depth):
    require(type(layers) is list and len(layers) == depth, ("depth", n, layers))
    for layer in layers:
        require(type(layer) is list, ("layer", n, layer))
        used = set()
        for pair in layer:
            require(type(pair) is tuple and len(pair) == 2, ("pair", n, pair))
            i, j = pair
            require(type(i) is int and type(j) is int and 0 <= i < j < n, ("wires", n, pair))
            require(i not in used and j not in used, ("overlap", n, layer))
            used.update((i, j))
    for kind, words in (("binary", product((0, 1), repeat=n)),
                        ("permutation", permutations(range(n)))):
        count = 0
        for x in words:
            state = list(x)
            for layer in layers:
                prev = state[:]
                for i, j in layer:
                    state[i] = min(prev[i], prev[j])
                    state[j] = max(prev[i], prev[j])
            require(state == sorted(x), (n, x, state))
            count += 1
        print(f"  width {n}, depth {depth}: {count} {kind} inputs sorted.")


def main(path):
    lines = Path(path).read_text(encoding="utf-8").splitlines()
    rows = [literal_eval(s) for s in lines if s.startswith("[")]
    require(len(rows) == 4, ("outputs", len(rows)))
    for n, (ls, d) in enumerate(zip(rows, (0, 1, 3, 3)), 1):
        check(n, ls, d)
    print("PASS: literal layers at widths 1 to 4 sort all binary inputs and permutations.")


if __name__ == "__main__":
    main(argv[1])
