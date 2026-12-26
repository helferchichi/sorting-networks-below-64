#!/usr/bin/env python3
"""Arithmetic for the three-potential construction, independently of Lean.

Default: check the listed witnesses, rather than searching for new ones.
--search: regenerate the choices. Only natural numbers and exact fractions.
"""
from fractions import Fraction as F
from math import isqrt
from sys import argv
import check_grouped as base
import check_fusion as middle
from check_grouped import ceil, need, A, B, U, V, P, VOLUME

C = F(235,56)*A+6*B
TARGETS = ("70", "68", "67", "66", "65.79809197", "65.75", "65.5", "65.3",
           "65.25", "65.24", "65.238714537011", "65.2", "65.15", "65.12",
           "65.114", "65.113855058696", "65.1", "65.05", "65", "64.99", "64.98",
           "64.976", "64.9753", "64.97522", "64.975213", "64.9752124",
           "64.975212391216", "64.97521239121586")


def lift(h):
    j = (8*h).bit_length()
    need(2**(j-1) < 8*h+1 <= 2**j, ("entropy", h))
    return min(middle.lift(h), ceil(88*h+45*j,112)+10)


def price(h):
    return base.price(h,lift=lift(h))


def child_cost():
    k = F("0.95")
    need(720*F("0.69314") >= 490 and F(1,2**720) <= F("0.0000001"), "edge")
    need((1+k)*17*F("0.69315")+k <= (1-k)*490, "information slope")
    need((1+k)/2**17+2*F("0.0000001") <= F("0.000016"), "information loss")
    g, c, d = F("1.6852"), F("1.64307"), F("0.8426")
    e, f = F("0.000398"), F("0.183178")
    need(c == (1+k)*g/2 and d == g/2, "weights")
    for v,w in ((c,e),(d,f)):
        need(101**101*11**11 <= 112**112*v**101*w**11, "Young")
    need(g*F("1.000008")+e+f <= 2*F("0.9344"), "contraction")
    need(F(45,56)-F(79,100) == F(19,1400) and 72*F(19,1400) <= 1, "dominance")
    need(1024**72 == 2**720 and 1024**4 == 2**40, "scales")
    need(2*2**160 <= 2**720 and 4*2**40 <= 2**80, "large noise")
    need(F(101,112)*2-1 == F(45,56) and F(101,112) >= F(3,4), "power")
    need(middle.C-C == F(19,1400)*A, "new term")
    lo = F("65.1138550586960003")-F(19,1400)*A
    hi = F("65.1138550586960004")-F(19,1400)*F(U-1,P)
    need(F("64.9752123912158509") < lo < hi < F("64.9752123912158511") < C, "interval")
    print("Child information, Young supports, contraction, switch and decimal interval checked.")
    print("64.9752123912158509 < C < 64.9752123912158511; rational schedule cap:", C)


def check_h(h):
    x, a, b, data, fees = price(h)
    _, f, u, p, v, r = data
    down, up, steep, mild, gain, tax = fees
    k = lift(h)
    need(9*k >= 8*h or 25*(k-5) >= 21*h or 112*(k-10) >= 88*h+45*(8*h).bit_length(), ("lift", h))
    need(11*h <= 14*k and 112*k <= 88*h+45*(8*h).bit_length()+1231, ("lift bounds", h))
    need(8 <= h and 179*h <= 2*f and f <= 93*h+196 and 163*h <= u <= 165*h+207
         and 58*h <= p <= 59*h+67, ("box", h))
    need(2**(r-1) < (3*(h+5))**v <= 2**r, ("square root", h))
    need(U*((8*h+k+15)*2*v+r) <= f*2*v*P and
         U*(16*h+20) <= u*P and V*(16*h+18) <= p*P, ("heights",h))
    need(up == down+2*ceil(u-f,2) and u+p <= up <= u+p+1, ("bias",h))
    need(17*197 <= steep <= 5000 and mild <= steep and tax <= 365, ("fees",h))
    need(steep+gain <= 14*tax <= gain*x, ("timing",h))
    need(a == 2*f+u+3*p+(u-f)%2+tax, ("charge", h))
    need(b-a >= 41000*x and b >= 196*63*x, ("prefix or floor",h))
    need(h < 128 or (b <= 45000*x and tax <= 252), ("large boxes",h))
    print(f"  {data}: m={k} x={x} D={down} U={up} tax={tax} A={a} F={b-a} B={b}")
    return x, a, b


def search(target):
    c = F(target)
    a, b = c.numerator, c.denominator
    gap = c-C
    need(gap > 0, target)
    first, tail = None, None
    def visit(h):
        nonlocal first, tail
        x, q, z, _, _ = price(h)
        slack = a*x-b*q
        if slack >= 0 and (first is None or (z,h) < first):
            first = z,h
        if slack > 0:
            d = ceil(b*z,slack)
            e = ceil(b*(q*d+z-q),a)
            if tail is None or (e,h,d) < tail:
                tail = e,h,d
    if gap >= F(1,100):
        for h in range(8, int(600/gap)+200):
            visit(h)
    else:
        for j in (1,2):
            center = int(j*213/gap)
            for _ in range(6):
                r = ((3*(center+5))**VOLUME-1).bit_length()
                est = 4*C+70*A+54*B+242+A*r/VOLUME+F(45,56)*A*(8*center).bit_length()-27*(j-1)
                center = int(j*est/(8*gap))
            step = max(1, center//1500000)
            for i in range(-3000,3001):
                h = 14*(center//14+i*step)
                if h >= 8:
                    visit(h)
        for h in [first[1],tail[1]]:
            for i in range(-400,401):
                visit(h+i)
    return target,first[1],first[0],tail[1],tail[2],tail[0]


def switching():
    lines = []
    for h in range(8,351):
        x, q, z, _, _ = price(h)
        lines.append((F(q,x)-66,z,h))
    return min((w+s*F(z-w,s-t),i,j,F(z-w,s-t))
               for s,w,i in lines if s>0
               for t,z,j in lines if t<=0 and w<z)


# (target, single h, single B, tail h, first cell number, tail exponent)
ROWS = [
    ('70', 36, 13245941, 72, 17791, 10175887),
    ('68', 61, 21575596, 125, 29218, 29100153),
    ('67', 94, 32529519, 198, 42011, 66375803),
    ('66', 198, 66964097, 396, 81750, 258653853),
    ('65.79809197', 246, 82790716, 494, 101504, 400733866),
    ('65.75', 265, 89099301, 508, 111502, 452694076),
    ('65.5', 392, 131064142, 776, 159616, 990251470),
    ('65.3', 636, 211534403, 1291, 251959, 2601214413),
    ('65.25', 748, 248469927, 1543, 294545, 3634672967),
    ('65.24', 776, 257778868, 1543, 317098, 3912976992),
    ('65.238714537011', 781, 259439597, 1543, 320250, 3951872675),
    ('65.2', 916, 304080090, 1809, 375835, 5437566335),
    ('65.15', 1189, 394207507, 2441, 463614, 9051580217),
    ('65.12', 1436, 475767534, 2903, 568757, 13206514322),
    ('65.114', 1501, 497117757, 3001, 598702, 14371218827),
    ('65.113855058696', 1501, 497117757, 3001, 599962, 14401463851),
    ('65.1', 1669, 552780648, 3365, 661304, 17799631567),
    ('65.05', 2805, 927863327, 5686, 1099266, 49998969278),
    ('65', 8628, 2851120188, 16272, 3557359, 463068405597),
    ('64.99', 14508, 4792436904, 29322, 5578703, 1308607285569),
    ('64.98', 45657, 15079037717, 93399, 17024150, 12720239843023),
    ('64.976', 285632, 94299300729, 579480, 104317343, 483598089467930),
    ('64.9753', 2674846, 883082996728, 5358423, 940626156, 40322178824323913),
    ('64.97522', 31746266, 10480826410176, 63856654, 10805615536, 5520083576581697009),
    ('64.975213', 408491967, 134861010771125, 823619502, 135594957868, 893429212834656346417),
    ('64.9752124', 30100234758, 9937400053726329, 59863443550, 9463574476918, 4532177251803278562375158),
    ('64.975212391216', 2109612846554634, 696475193104909374900, 4242130318246698, 579786698688632342, 19676245860985680198489226519550817),
    ('64.97521239121586', 134921287513249320, 44543400429240706352900, 271762753383629338, 35041521571062280191, 76183843079229808833522758324232593021),
]


def check():
    base.bit_prices()
    need(tuple(r[0] for r in ROWS) == TARGETS, "target list")
    for target, h1, offset, h2, d, e in ROWS:
        print(f"\n{target}:")
        c = F(target)
        a, b = c.numerator, c.denominator
        x, q, z = check_h(h1)
        need(b*q <= a*x and z == offset, ("affine",target))
        if target == "66":
            y, p, w = check_h(184)
            s, t = F(p,y)-66, F(q,x)-66
            cut = F(z-w,s-t)
            val = z+t*cut
            need(s > 0 > t and cut == F(2681403108500,45033), "switch")
            need(w+s*cut == val == F(2991834912151,45033), "crossing")
            need(66436500 < val <= 66436501, "switched ceiling")
            print(f"  Switch at L={cut}; exact overhead {val}.")
        x, q, z = check_h(h2)
        slack = a*x-b*q
        need(slack > 0 and d == ceil(b*z,slack) and d >= 64, ("cell",target))
        first = b*(q*d+z-q)
        need(e == ceil(first,a) and (d-1)*x < e <= d*x, ("start",target))
        need(first <= a*e and b*(q*d+z) <= a*x*d, ("coverage",target))
        print(f"  d={d} e={e}; margins: {a*e-first}, {a*x*d-b*(q*d+z)}")
    print()
    print(f"PASS: all {len(ROWS)} pairs, the switched overhead, decay and rational prices.")


if __name__ == "__main__":
    middle.check_edge()
    middle.check_prices()
    child_cost()
    if "--search" in argv:
        need(tuple(row[0] for row in ROWS) == TARGETS, "search targets")
        for name,expected in zip(TARGETS,ROWS):
            result = search(name)
            need(result == expected, ("search",name))
            print("    "+repr(result)+",", flush=True)
        result = switching()
        need(result == (F(2991834912151,45033),184,198,F(2681403108500,45033)), "66 switch")
        print("switch", result)
        print("PASS: 28 three-term witness pairs and the switch at 66 were reproduced.")
    else:
        check()
