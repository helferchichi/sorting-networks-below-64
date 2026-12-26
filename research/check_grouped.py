#!/usr/bin/env python3
"""Recompute the new schedules, bit prices and range checks with integers.

All results used in the theorem are checked separately by Lean. This file
does not read the Lean sources or assert that the resulting networks sort.
Pass --search for a reproducible (non-exhaustive) search for the witnesses.
"""
from fractions import Fraction as Fr
from math import isqrt
import sys


def need(test, detail):
    if not test:
        raise ArithmeticError(detail)


def ceil(a, b):
    need(a >= 0 and b > 0, ("ceil", a, b))
    return (a+b-1)//b


P, U, V = 10**15, 10215775498537319, 3684240034975649
A, B = Fr(U, P), Fr(V, P)
C = Fr(38, 9)*A + 6*B
VOLUME = 128


def bit_prices():
    def interval(q, n, lower):
        t = (1-q)/(1+q)
        s = sum(2*t**(2*i+1)/(2*i+1) for i in range(n))
        hi = s + 2*t**(2*n+1)/(1-t*t)
        l, u = Fr(lower, 10**20), Fr(lower+1, 10**20)
        need(l < s <= hi < u, ("atanh", q, n))
        return l, u
    l, u = interval(Fr(1, 2), 23, 69314718055994530941)
    for q, n, lower, j in [
            (9344, 8, 6785066690817444105, U),
            (8285, 11, 18813844211551944956, V),
            (9348, 8, 6742267631743416196, 10280623944628423)]:
        lo, hi = interval(Fr(q, 10000), n, lower)
        need(Fr(j-1, P) < l/hi <= u/lo <= Fr(j, P), ("price", q))
        print(f"cost({q}/10000) strictly above {j-1}/{P}, at most {j}/{P}")
    c0 = Fr(38, 9)*Fr(U-1, P) + 6*Fr(V-1, P)
    need(C == Fr(9174194231767237, 140625000000000), "coefficient upper")
    need(Fr(652387145370114,10**13) < c0 <= C < Fr(652387145370115,10**13), "rate")
    old = Fr(17, 4)*Fr(10280623944628423, P) + 6*B
    mid = Fr(17, 4)*A + 6*B
    need(Fr(27560,10**5) < old-Fr(41,4*P)-mid < old-mid+Fr(41,4*P) <
         Fr(27561,10**5), "contraction share")
    need(Fr(28377,10**5) < mid-Fr(41,4*P)-C < mid-c0 <
         Fr(28378,10**5), "sparse exponent share")
    need(Fr(559377437513,10**12) < old-Fr(41, 4*P)-C < old-c0 <
         Fr(559377437514,10**12), "gain")
    print(f"{c0} < C <= {C}; both bit prices and improvement checked.")


def price(h, *, lift=None):
    v = VOLUME
    r = ((3*(h+5))**v-1).bit_length()
    short = 8*h+(ceil(8*h,9) if lift is None else lift)+15
    f = ceil(U*(2*v*short+r), P*2*v)
    u = ceil(U*(16*h+20), P)
    p = ceil(V*(16*h+18), P)
    x = 8*h-4
    down = f+p
    up = u+p+(u-f) % 2
    w = 48*h+60+h//64
    m = f+w-x-4
    steep = ceil(197*(f+w)-up,x)
    mild = ceil(196*w+p-up,x)
    gain = ceil(steep+14,x-1)
    tax = ceil(steep+gain,14)
    j = min(17,m//x)
    ramp = x*j*(j+1)//2 + (17-j)*m
    fee = (steep-17*197)*m + 197*ramp + mild*(u-f)
    a = 2*down+up+tax
    fixed = max(0,448*h+275+fee+gain*(m+u-f)+784*4*h+12*tax-6*down-2*up)
    return x, a, fixed+a, (h, f, u, p, v, r), (down, up, steep, mild, gain, tax)


def checked(h):
    x, a, b, data, fees = price(h)
    _, f, u, p, v, r = data
    down, up, steep, mild, gain, tax = fees
    need(h >= 8 and 90*h <= f <= 93*h+196 and
         163*h <= u <= 165*h+207 and 58*h <= p <= 59*h+67, ("box",h))
    need(2**(r-1) < (3*(h+5))**v <= 2**r, ("square root",h))
    need(U*((8*h+(8*h+8)//9+15)*2*v+r) <= f*2*v*P and
         U*(16*h+20) <= u*P and V*(16*h+18) <= p*P, ("heights",h))
    need(up == down+2*ceil(u-f,2) and u+p <= up <= u+p+1, ("bias",h))
    need(17*197 <= steep <= 5000 and mild <= steep and tax <= 365, ("fees",h))
    need(steep+gain <= 14*tax <= gain*x, ("timing",h))
    saving = 2*(93*h+196-f)+(165*h+207-u)+3*(59*h+67-p)+(u+p+1-up)
    need(a+saving == 66*x+1065+tax, ("layers",h))
    need(b-a >= 41000*x and b >= 196*63*x, ("prefix or floor",h))
    need(h < 128 or (b <= 45000*x and tax <= 252), ("large boxes",h))
    print(f"  (h,f,u,p,v,r)={data} x={x} D={down} U={up} tax={tax} A={a} F={b-a} B={b}")
    return x, a, b


TARGETS = ("70","68","67","66","65.79809197","65.75","65.5","65.3",
           "65.25","65.24","65.239","65.23872","65.23871454","65.238714537012")


def witnesses(target):
    c = Fr(target)
    a, b = c.numerator, c.denominator
    delta = c-C
    base, tail = None, None
    def visit(h):
        nonlocal base, tail
        x, q, z, _, _ = price(h)
        slack = a*x-b*q
        if slack >= 0 and (base is None or (z,h) < base):
            base = z,h
        if slack > 0:
            d = ceil(b*z,slack)
            e = ceil(b*(q*d+z-q),a)
            if tail is None or (e,h,d) < tail:
                tail = e,h,d
    if delta >= Fr(1,100):
        limit = 500*delta.denominator//delta.numerator+100
        for h in range(8,limit):
            visit(h)
    else:
        # Search both objectives separately. Near the limiting rate we
        # sample only multiples of nine, then inspect nearby schedules.
        for factor in [1,2]:
            center = int(factor*180/delta)
            for _ in range(6):
                r = ((3*(center+5))**VOLUME-1).bit_length()
                estimate = 4*C+50*A+54*B+243+A*r/VOLUME-15*(factor-1)
                center = int(factor*estimate/(8*delta))
            step = max(1,center//(900*400))
            for i in range(-3000,3001):
                visit(9*(center//9+i*step))
        for h in [base[1],tail[1]]:
            for i in range(-200,201):
                visit(h+i)
    return target,base[1],base[0],tail[1],tail[2],tail[0]


# Target, all-width h, certified offset, zero-offset h, number of levels, log cutoff.
ROWS = [
    ('70', 36, 13245941, 72, 17791, 10175887),
    ('68', 61, 21575596, 126, 29503, 29620016),
    ('67', 94, 32529519, 189, 47741, 71991940),
    ('66', 217, 73413666, 432, 110999, 383165098),
    ('65.79809197', 297, 100031998, 585, 151986, 710681876),
    ('65.75', 324, 109000645, 639, 166455, 850247041),
    ('65.5', 639, 213727466, 1260, 324555, 3270206107),
    ('65.3', 2754, 917060692, 5454, 1380169, 60213969514),
    ('65.25', 15237, 5070049685, 30474, 7409484, 1806343041622),
    ('65.24', 136746, 45474369206, 273303, 65113888, 142366304814543),
    ('65.239', 625032, 207852327467, 1256310, 291795178, 2932680423354257),
    ('65.23872', 34016112, 11311950627654, 68774076, 15151844860, 8336432978377222854),
    ('65.23871454', 66864688722, 22235641321044486, 133595253828, 28013205112991, 29939449980733758939753813),
    ('65.238714537012', 401900922350343, 133650883999519243213, 802454578023330, 156013413482781316, 1001549423058436042595652933506347),
]


def costs():
    # Lower estimates refer only to the charged cost, not network depth.
    R = 13700
    need(1190**2-1178**2 >= Fr(R**2,32*225), "trade: y squared")
    need(2*41000*(1190+1178) >= R**2*Fr(231,225), "trade: L")
    need(2*41000*Fr(102,5) >= R**2*Fr(2,225), "trade: log x times L")
    gap = 66-Fr(652387145370114,10**13)
    need((R/gap)**2+1 >= 2**28, "bootstrap")
    need((R/gap)**2*Fr(253,225) > 364153143, "cost cutoff obstruction")
    need(91000001 >= 2**26 and isqrt(91000000*251//225) >= 10075, "test width")
    need(R*10075-gap*91000000 > 68750522, "offset obstruction")
    print("Validated the rational steps in the two cost-only obstructions.")


def adaptive():
    from check_ranges import affine
    c = Fr(6523,100)
    need((Fr(584,3)-c)*100 <= 15200, "small widths")
    need((66-c)*130+15500 <= 15610, "square-root patch")
    need(2**13 <= 1+100**2 and 15610**2*225 <= 15200**2*238, "first log")
    lo = 130
    for kind, h, hi, m, R in [
            ("Relay",5,490,13,15610),
            ("Relay",17,1550,17,15750),
            ("Relay",27,2110,21,15850),
            ("Grouped",58,3360,21,15850),
            ("Grouped",99,5900,21,15850)]:
        if kind == "Grouped":
            x, j, z = checked(h)
        else:
            x, j, z = affine(kind, h)
        need(63*x < lo**2 and 2**m <= lo**2+1, ("domain",h))
        need(R**2*225 <= 15200**2*(225+m), ("log",h))
        need(j >= c*x, ("convex",h))
        for t in [lo,hi]:
            need((Fr(j,x)-c)*t**2+z <= R*t, ("chord",h,t))
        print(f"  sqrt(L) in [{lo},{hi}]: {kind} h={h}, price {j}/{x} L + {z}.")
        lo = hi
    need(2*A*(Fr(143,9)+10)+54*B+4*C+253+6 <= 1248, "adaptive level")
    need(21*4*225 <= 1270*15 and 1270*46 <= 8*7303, "adaptive log")
    need(7303+Fr(45000*8,46)+Fr(45000*8,lo) <= 15200, "adaptive charge")
    print("Validated the scalar inequalities for the 15200 adaptive remainder.")


def check():
    bit_prices()
    need(tuple(r[0] for r in ROWS) == TARGETS, "target list")
    for target, h1, offset, h2, d, e in ROWS:
        print(f"\n{target}:")
        c = Fr(target)
        a, b = c.numerator, c.denominator
        x, q, z = checked(h1)
        need(b*q <= a*x and z == offset, ("affine",target))
        if target == "66":
            y, p, w = checked(207)
            s, t = Fr(p,y)-66, Fr(q,x)-66
            cut = Fr(z-w,s-t)
            val = z+t*cut
            need(s > 0 > t and cut == Fr(2370233901168,25507), "switch")
            need(w+s*cut == val == Fr(1869825388014,25507), "crossing")
            need(73306362 < val <= 73306363, "switched ceiling")
            print(f"  Switch at L={cut}; exact overhead {val}.")
        x, q, z = checked(h2)
        slack = a*x-b*q
        need(slack > 0 and d == ceil(b*z,slack) and d >= 64, ("cell",target))
        first = b*(q*d+z-q)
        need(e == ceil(first,a) and (d-1)*x < e <= d*x, ("start",target))
        need(first <= a*e and b*(q*d+z) <= a*x*d, ("coverage",target))
        print(f"  d={d} e={e}; margins: {a*e-first}, {a*x*d-b*(q*d+z)}")
    print()
    costs()
    adaptive()
    print(f"PASS: all {len(ROWS)} pairs, the switched overhead, decay and rational prices.")


if __name__ == "__main__":
    if "--search" in sys.argv:
        for target in TARGETS:
            print("    "+repr(witnesses(target))+",", flush=True)
    else:
        check()
