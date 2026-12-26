#!/usr/bin/env python3
"""Arithmetic for the four-potential construction, independently of Lean.

Default: check the listed witnesses, rather than searching for new ones.
--search: regenerate the choices. Only natural numbers and exact fractions.
"""
from fractions import Fraction as F
from sys import argv
import check_grouped as base
from check_grouped import ceil, need, A, B, U, V, P, VOLUME

import check_child as prior
from check_child_limits import bit, inside

C = F(449,107)*A+6*B
TARGETS = ("65", "64.99", "64.98", "64.976", "64.9753", "64.97521239121585",
           "64.975", "64.974", "64.9736", "64.97351", "64.973508",
           "64.97350749", "64.973507488763", "64.97350748876284")


def lift(h):
    j = (8*h).bit_length()
    return min(prior.lift(h), ceil(84*h+43*j,107)+20)


def price(h):
    return base.price(h, lift=lift(h))


def fine_cost():
    k = F("0.9995")
    need(119840*F("0.69314") >= 80000 and F(1,2**32) <= F("0.000000001"), "edge")
    need((1+k)*26*F("0.69315")+k <= (1-k)*80000, "information slope")
    need((1+k)/2**26+2*F("0.000000001") <= F("0.00000004"), "information loss")
    g, c, d = F("1.6854"), F("1.68497865"), F("0.84270")
    e, f = F("0.00031409"), F("0.18308546")
    need(c == (1+k)*g/2 and d == g/2, "weights")
    for v,w in ((c,e),(d,f)):
        need(193**193*21**21 <= 214**214*v**193*w**21, "Young")
    need(g*F("1.00000002")+e+f <= 2*F("0.9344"), "contraction")
    need(F(193,214)-F(101,112) == F(1,11984), "difference")
    need(1024**11984 == 2**119840 and 1048576**4 == 2**80, "scales")
    need(2*2**320 <= 2**119840 and 4*2**80 <= 2**160, "large noise")
    need(2*F(193,214)-1 == F(86,107) and F(193,214) >= F(3,4), "power")
    need(prior.C-C == A/5992 and (2*F(940,107)+16)/8 == F(449,107), "charges")
    a, b, a0 = bit("0.9344"), bit("0.8285"), bit("0.9348")
    rate = tuple(F(449,107)*x+6*y for x,y in zip(a,b))
    old = tuple(F(17,4)*x+6*y for x,y in zip(a0,b))
    inside("refined rate", rate, "64.9735074887628239", "64.9735074887628242")
    inside("improvement", (old[0]-rate[1],old[1]-rate[0]), "0.824584485761", "0.824584485762")
    need(300000**2 >= 2**36*(1+F(36,128)), "scale")
    def room(k):
        r = F(65*k,256)-F(3,4)
        return 1554*(1+F(k,128))-(21*r+F(33,4)*(2*r+2)+1659)
    need(room(36)>0 and room(37)>room(36), "amortized slope")
    need(3*(F(300000,43)+F(13,2)) <= F(300000,12), "large h")
    need(F(1554*43,8) <= 8353 and 45000*(F(8,43)+F(8,300000))+8353 <= 16730, "envelope")
    need(16000+F("0.002")*300000 <= 16730, "small widths")
    print("PASS: fourth charge, power supports, height, transition, all-width envelope.")
    print("Rational schedule cap:", C)


def check_h(h):
    x, a, b, data, fees = price(h)
    _, f, u, p, v, r = data
    down, up, steep, mild, gain, tax = fees
    k = lift(h)
    need(9*k >= 8*h or 25*(k-5) >= 21*h or 112*(k-10) >= 88*h+45*(8*h).bit_length()
         or 107*(k-20) >= 84*h+43*(8*h).bit_length(), ("lift", h))
    need(84*h <= 107*k and 107*k <= 84*h+43*(8*h).bit_length()+2246, ("lift bounds", h))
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
                est = 4*C+90*A+54*B+242+A*r/VOLUME+F(86,107)*A*(8*center).bit_length()-27*(j-1)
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


# (target, single h, single B, tail h, first cell number, tail exponent)
ROWS = [
    ('65', 8628, 2851120188, 17954, 3161422, 454068575416),
    ('64.99', 14508, 4792436904, 29282, 5018506, 1175594833278),
    ('64.98', 37588, 12416980133, 74742, 12883072, 7703200409180),
    ('64.976', 98901, 32651811348, 201083, 32862347, 52864341516363),
    ('64.9753', 138409, 45695374221, 261417, 49146683, 102782028760443),
    ('64.97521239121585', 145643, 48083680137, 297557, 47797745, 113780235300317),
    ('64.975', 166592, 54999991819, 330513, 56203201, 148606881120013),
    ('64.974', 510580, 168567641190, 1021893, 168911790, 1380877522725485),
    ('64.9736', 2786271, 919887147990, 5605895, 894064362, 40096243871807343),
    ('64.97351', 107395868, 35456752298796, 213805732, 33258869034, 56887494579706101117),
    ('64.973508', 539061447, 177971171022174, 1071615762, 163191322921, 1399027150248865628648),
    ('64.97350749', 238585771234, 78769107759369136, 472801321412, 67810334109346, 256486524578029015445923743),
    ('64.973507488763', 1921442202762895, 634364267160895439010, 3875144015243956, 486515669534616007, 15082546280955785795146048840413902),
    ('64.97350748876284', 36224878486339177, 11959645968500023395474, 71919794016091027, 9008951938658310923, 5183375741833357138242938587929131471),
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
        x, q, z = check_h(h2)
        slack = a*x-b*q
        need(slack > 0 and d == ceil(b*z,slack) and d >= 64, ("cell",target))
        first = b*(q*d+z-q)
        need(e == ceil(first,a) and (d-1)*x < e <= d*x, ("start",target))
        need(first <= a*e and b*(q*d+z) <= a*x*d, ("coverage",target))
        print(f"  d={d} e={e}; margins: {a*e-first}, {a*x*d-b*(q*d+z)}")
    print()
    print(f"PASS: all {len(ROWS)} pairs, decay and rational prices.")


if __name__ == "__main__":
    fine_cost()
    if "--search" in argv:
        for name,expected in zip(TARGETS,ROWS):
            result = search(name)
            need(result == expected, ("search",name))
            print("    "+repr(result)+",", flush=True)
        need(tuple(item[0] for item in ROWS) == TARGETS,"search targets")
        print("PASS: the non-exhaustive search reproduced the 14 listed witness pairs.")
    else:
        check()
