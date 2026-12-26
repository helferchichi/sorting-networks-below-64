#!/usr/bin/env python3
"""Replicate the range arithmetic in the proof guide, using integers only.

This script does not import Lean or parse the Lean tables. The Band scan
checks every radix cell separately, rather than using Lean's two-case
induction on d. The mathematical proof of the transfer, circuit construction,
and the infinite parameter estimates are all in Lean, not here.
"""


def need(condition, label):
    if not condition:
        raise ArithmeticError(label)


def ceil_div(a, b):
    need(a >= 0 and b > 0, ("ceil", a, b))
    return -(-a // b)


def column(w):
    return w * (w + 1) // 2 - w // 4


def sort_fee(w):
    return max(10 * w, min(column(w), 584 * w // 3 - 2097))


def merge_fee(x, w):
    need(w >= x, ("merge width", x, w))
    return column(x) + x * (w - x) + w


def ramp(x, m, k):
    # Closed form for sum_{i=1}^k min(m,i*x).
    j = min(k, m // x)
    return x * j * (j + 1) // 2 + (k - j) * m


# h, p, m, L_min, L_max, d0, J. Endpoints are real log2 widths.
BANDS = {
    180: [(5, 25, 34, 11531, 56280, 289, 1407)],
    150: [(5, 25, 34, 16925, 56280, 424, 1407)],
    120: [(5, 25, 34, 31763, 56280, 795, 1407)],
    100: [(6, 24, 33, 80498, 93024, 1678, 1938),
          (5, 26, 36, 84402, 123160, 2111, 3079)],
    99: [(6, 24, 33, 85350, 93024, 1779, 1938),
         (6, 25, 34, 90913, 157584, 1895, 3283)],
    95: [(6, 24, 34, 118033, 119472, 2460, 2489),
         (7, 24, 33, 119339, 201040, 2132, 3590)],
    90: [(8, 23, 32, 174018, 220736, 2720, 3449),
         (8, 23, 33, 181505, 256000, 2837, 4000)],
    85: [(10, 22, 31, 291924, 325120, 3650, 4064),
         (11, 22, 31, 306773, 463584, 3487, 5268)],
    84: [(12, 21, 30, 338121, 363168, 3523, 3783),
         (11, 22, 31, 340828, 463584, 3874, 5268)],
    80: [(14, 21, 30, 603800, 643216, 5392, 5743),
         (15, 21, 30, 630604, 806760, 5256, 6723)],
    75: [(20, 21, 31, 1917608, 1947840, 11986, 12174),
         (21, 21, 30, 1929651, 2117304, 11487, 12603),
         (21, 21, 31, 1977702, 2209872, 11773, 13154)],
}

# The two extra ranges continue at lower coefficients, not at the
# corresponding Relay affine bound. The negative offset handles 2285 up to
# L=9570; the prefix at coefficient 15 handles all smaller n.
EARLY = {
    194: [(5, 25, 33, 9570, 11440, 240, 286)],
    190: [(5, 25, 33, 9934, 11440, 249, 286),
          (5, 25, 34, 10418, 56280, 261, 1407)],
}


# Each tuple gives h and the first certified real logarithm for the tail.
RELAY = {
    180: (5, 17318), 150: (5, 25999), 120: (5, 52127), 100: (7, 120994),
    99: (8, 128402), 95: (8, 164524), 90: (10, 240842), 85: (12, 392192),
    84: (12, 439730), 80: (15, 763011), 75: (22, 2131365),
}
PULSE = {
    180: (8, 47912), 150: (8, 71558), 120: (10, 137693), 100: (13, 288379),
    99: (13, 303244), 95: (15, 376469), 90: (17, 520931), 85: (21, 785518),
    84: (21, 865483), 80: (27, 1363196), 75: (39, 3100641), 70: (85, 14715327),
    68: (166, 57234837), 67: (329, 225716890),
}


def band(c, row):
    h, p, m, low, high, pivot, limit = row
    x = 8*h
    down, up = 152*h + 257, 224*h + 277
    polar, block = 59*h + 71, 48*h + 82 + h//64
    fast_cut, full_cut = 93*h + 186 + block, 165*h + 206 + block
    need(h >= 5 and 3 <= p <= m <= 62, row)
    need(63*x < low <= high <= x*limit, row)
    need(28*fast_cut + limit <= 28*(x*(p+1) + 2) + p+1, row)
    need(28*full_cut + limit <= 28*(x*(m+1) + 2) + m+1, row)
    prices = ([merge_fee(x, x*r) for r in range(2, p)]
              + [sort_fee(x*p) + x*p]
              + [sort_fee(block) + polar] * (m-p))
    total = sum(max(0, price - up) for price in prices)
    excess = max(0, x*p - down)
    boost = excess * (28*excess + 2*(p-2))
    a = 2*down + up
    f = max(0, 448*h + 277 + total + boost - 8*down - 4*(36*h+10))
    gap0 = c*low - (a*pivot + f)
    gap1 = c*x*pivot - (a*(pivot+1) + f)
    need(c*x >= a and min(gap0, gap1) >= 0, ("pivot", c, row))
    # On the cell (x(d-1),x*d] the entire depth budget is constant.
    # The supremum of the deficit is at the left endpoint or its limit.
    cells = range(ceil_div(low, x), ceil_div(high, x) + 1)
    min_margin = min(c*max(low, x*(d-1)) - (a*d+f) for d in cells)
    need(min_margin >= 0, ("cell", c, row, min_margin))
    print(f"{c:3}  h={h:2} p={p} m={m}  [{low},{high}]  x={x} A={a} F={f}"
          f"  toll={total} boost={boost}  margins={gap0},{gap1}  cells={len(cells)}")
    if c in (85, 99) and row == BANDS[c][0]:
        # Diagnostics for this fixed price only, not a lower bound on D(n).
        fees = [max(0, price - up) for price in prices]
        parts = (sum(fees[:p-2]), fees[p-2], sum(fees[p-1:]))
        relaxed = ceil_div(x*f, c*x-a)
        preceding = ceil_div(low-1, x)
        margin = c*(low-1) - (a*preceding+f)
        expected = {85: ((1376460, 339759, 949041), 291284, -16),
                    99: ((586058, 221690, 606123), 85140, -90)}
        need(sum(parts) == total and preceding == pivot == ceil_div(low, x), row)
        need((parts, relaxed, margin) == expected[c], ("diagnostics", c))
        print(f"     Fixed-price check: toll components={parts}; "
              f"{c*x-a}*L>={x*f} before rounding; relaxed integer cutoff={relaxed}; "
              f"potential saving<={low-relaxed}; margin at L={low-1}: {margin}")
    return len(cells)


def affine(kind, h):
    """Return x, power slope A, and arbitrary-size offset B=F+A."""
    relay = kind == "Relay"
    need(kind in ("Relay", "Pulse") and h >= (5 if relay else 8), (kind, h))
    z = 4*h + (2 if relay else 0)
    x = 2*(z-2)
    fast, full, polar = ((93*h+186, 165*h+206, 59*h+71) if relay else
                         (93*h+196, 165*h+207, 59*h+67))
    down, up = fast + polar, full + polar + int(not relay)
    start = 448*h + (277 if relay else 275)
    block = 48*h + (82 if relay else 60) + h//64
    k = 28 if relay else 14
    cut, wide = fast + block, full + block
    l = 2*x + (2 if relay else 3)
    pivot, peak = cut + x-1, wide + x-1
    mild = ceil_div(196*block + polar - up, x)
    steep = ceil_div(197*cut - up, x)
    if relay:
        foot = cut - x-1
        rate = max(16*(x+1), ceil_div(merge_fee(x, foot) - up, x))
        steep = max(rate, mild, steep)
        work = ((rate - 16*(x+1))*(foot-l) + (x+1)*ramp(x, foot-l, 15)
                + steep*(pivot-foot))
    else:
        need(steep >= 17*197, (kind, h))
        work = (steep - 17*197)*(pivot-l) + 197*ramp(x, pivot-l, 17)
    fee = work + mild*(peak-pivot)
    gain = ceil_div(steep+k, x-1)
    tax = ceil_div(steep+gain, k)
    a = 2*down + up + tax
    f = max(0, start + fee + gain*(peak-l) + 784*z + (k-2)*tax - 6*down - 2*up)
    if not relay:
        need(a == 66*x + 1065 + tax and tax <= 365, (kind, h))
    return x, a, f+a


def check_tails():
    for kind, data in [("Relay", RELAY), ("Pulse", PULSE)]:
        print(f"\n{kind} affine witnesses")
        for c, (h, low) in data.items():
            x, a, b = affine(kind, h)
            need(low > 63*x and c*x > a, (kind, c))
            minimum = max(63*x+1, ceil_div(x*b, c*x-a))
            need(low >= minimum, (kind, c, minimum))
            print(f"{c:3}  h={h:3}  L>={low}  x={x} A={a} B={b}"
                  f"  slack={(c*x-a)*low - x*b}")


def check_bands():
    need(BANDS.keys() == RELAY.keys(), "missing connection")
    print("Band checks: F is the power intercept, not the padded intercept")
    count = cells = 0
    for c, rows in BANDS.items():
        covered = rows[0][3]
        for row in rows:
            need(row[3] <= covered <= row[4], ("gap", c, row, covered))
            cells += band(c, row)
            count += 1
            covered = row[4]
        need(covered >= RELAY[c][1], ("last gap", c))
    print(f"PASS: {count} closed intervals, {cells} radix cells (overlaps counted),"
          f" {len(BANDS)} joins to unbounded tails.")


def check_early():
    print("\nEarly intervals and uniform 3889/20 fallback")
    base = BANDS[180][0][3]
    cells = 0
    for c in (190, 194):
        for row in reversed(EARLY[c]):
            cells += band(c, row)
            need(row[3] <= base <= row[4], ("early gap", c, base, row))
            base = row[3]
    need(base == 9570, "offset connection")
    need(2285 < 2**28 and 15*20 <= 3889 and 194*20 <= 3889, "end cases")
    need((584*20-3889*3)*base <= 60*2097, "offset bound")
    print(f"PASS: 3 extra intervals, {cells} additional radix cells;"
          f" L<={base} offset comparison (13*{base} <= 60*2097).")


def check_envelope():
    print("\nSquare-root envelope: s=sqrt(L), not L")
    need((584-3*66)*120 <= 3*15500, "all-width fallback")
    need(BANDS[180][0][3] <= 120**2 and (180-66)*130 <= 15500, "transition")
    lo = 130
    for kind, h, hi in [("Relay", 5, 450), ("Relay", 16, 1500),
                        ("Relay", 32, 2800), ("Pulse", 63, 3000),
                        ("Pulse", 70, 3500), ("Pulse", 85, 4400),
                        ("Pulse", 110, 5900)]:
        x, a, b = affine(kind, h)
        need(63*x < lo**2 and a >= 66*x, (kind, h))
        slack = [15500*x*t - (a-66*x)*t*t - b*x for t in (lo, hi)]
        need(min(slack) >= 0, (kind, h, slack))
        print(f"{kind} h={h:3} [{lo},{hi}]  x={x} A={a} B={b}  endpoint slack={slack}")
        lo = hi
    need(lo == 5900, "last endpoint")
    # Arithmetic of the uniform tail, after Lean proves A<=66*x+1317,
    # B<=44000*x for all h>=128 and 8s/46<=x<=8s/46+8.
    need(2*lo+46 >= 128*92, "h large enough")
    need(1317*46 <= 7580*8, "slope allowance")
    need(44000*(8*lo+8*46) <= (15500-7580)*lo*46, "offset allowance")
    print("PASS: seven convexity checks and the arithmetic for the two end regimes.")


if __name__ == "__main__":
    check_bands()
    check_tails()
    check_early()
    check_envelope()
    print("\nPASS: exact integer cross-checks. No optimality or independent circuit check implied.")
