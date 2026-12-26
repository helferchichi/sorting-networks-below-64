#!/usr/bin/env python3
"""Independent integer/rational reproduction of the separated-support schedule examples.

With --search, find candidate schedules, without claiming global optimality.
By default verify the finite charges and the prices. Lean is authoritative.
"""
from fractions import Fraction as F
from sys import argv
from check_grouped import ceil, need, B, V, P, VOLUME
from check_child_limits import bit, inside

U = 9938703269509899
A = F(U, P)
C = F(416,99)*A+6*B
TARGETS = ("66","65","64.5","64.1","64","63.99","63.95","63.92","63.91","63.9",
           "63.88","63.87","63.869","63.8681","63.868073","63.868072131")

def lift(h):
    return min(h,ceil(160*h+79*(8*h).bit_length(),198)+23)


def price(h):
    v = VOLUME
    r = ((3*(h+5))**v-1).bit_length()
    short = 8*h+lift(h)+15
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
    j = min(16,m//x)
    ramp = x*j*(j+1)//2 + (16-j)*m
    fee = (steep-16*197)*m + 197*ramp + mild*(u-f)
    a = 2*down+up+tax
    fixed = max(0,448*h+275+fee+gain*(m+u-f)+784*4*h+12*tax-6*down-2*up)
    return x, a, fixed+a, (h, f, u, p, v, r), (down, up, steep, mild, gain, tax)



def costs():
    a,b = bit("0.932634208"),bit("0.8285")
    need(F(U-1,P) < a[0] <= a[1] < A,"compression price")
    need(F(V-1,P) < b[0] <= b[1] < B,"ordering price")
    rate = tuple(F(416,99)*x+6*y for x,y in zip(a,b))
    inside("separated-support rate",rate,"63.868072130218711","63.868072130218723")
    prev, first = bit("0.9344"), bit("0.9327")
    inside("gain from the two faces", (F(416,99)*(first[0]-a[1]), F(416,99)*(first[1]-a[0])),
           "0.042284193296","0.042284193297")
    inside("gain from the full two-step analysis",
           (F(449,107)*prev[0]-F(416,99)*a[1], F(449,107)*prev[1]-F(416,99)*a[0]),
           "1.105435358544","1.105435358545")
    need(F(7970,125)<rate[0] and 126*127//2-31==7970, "finite prefix")
    need(F(454068575416,234677748) > F("1934.85") and
         F(2842408699,67492567)>F("42.11"),"old-to-new comparisons")
    need((2*F(1744,198)+16)/8==F(416,99),"coefficient")
    need(2*F(89,99)-1 == F(79,99), "exponent")
    need(F(79,99)-F(3,4) == F(19,396) < F(1,20), "dominance")
    g, c, d = F("1.677"), F("1.635075"), F("0.8385")
    e, f = F("0.000493"), F("0.187762")
    need(c == g*F("0.975") and d == g/2,"weights")
    for v,w in ((c,e),(d,f)):
        need(89**89*10**10 <= 99**99*v**89*w**10, "Young")
    need(g*F("1.000008")+e+f == 2*F("0.932634208"), "sparse contraction")
    need(68719476736**20 == 2**720 and 2**36*1024 == 8388608**2, "sparse factor")
    print("Rational ceiling:", C, flush=True)

def check_h(h):
    x, a, b, data, fees = price(h)
    _, f, u, p, v, r = data
    down, up, steep, mild, gain, tax = fees
    k = lift(h)
    need(k == h or 198*(k-23) >= 160*h+79*(8*h).bit_length(), ("lift", h))
    need(160*h <= 198*k <= 160*h+79*(8*h).bit_length()+4751, ("lift bounds", h))
    need(8 <= h and 174*h <= 2*f and f <= 93*h+196 and 159*h <= u <= 165*h+207
         and 58*h <= p <= 59*h+67, ("box", h))
    need(2**(r-1) < (3*(h+5))**v <= 2**r, ("square root", h))
    need(U*((8*h+k+15)*2*v+r) <= f*2*v*P and
         U*(16*h+20) <= u*P and V*(16*h+18) <= p*P, ("heights",h))
    need(up == down+2*ceil(u-f,2) and u+p <= up <= u+p+1, ("bias",h))
    need(16*197 <= steep <= 5000 and mild <= steep and tax <= 365, ("fees",h))
    need(steep+gain <= 14*tax <= gain*x, ("timing",h))
    need(a == 2*f+u+3*p+(u-f)%2+tax, ("charge", h))

    need(b >= 196*63*x, ("prefix", h))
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
    if gap >= F(1,200):
        for h in range(8, int(600/gap)+200):
            visit(h)
    else:
        for j in (1,2):
            center = int(j*228/gap)
            for _ in range(6):
                r = ((3*(center+5))**VOLUME-1).bit_length()
                est = 4*C+98*A+54*B+240+A*r/VOLUME+F(79,99)*A*(8*center).bit_length()-27*(j-1)
                center = int(j*est/(8*gap))
            step = max(1, center//450000)
            for i in range(-3000,3001):
                h = center+i*step
                if h >= 8:
                    visit(h)
        for h in [first[1],tail[1]]:
            for i in range(-400,401):
                visit(h+i)
    return target,first[1],first[0],tail[1],tail[2],tail[0]



ROWS = [
    ('66', 98, 33011750, 221, 37655, 66421681),
    ('65', 205, 67492567, 416, 70602, 234677748),
    ('64.5', 369, 120003699, 741, 127273, 753959340),
    ('64.1', 1012, 325876818, 2004, 351187, 5628809210),
    ('64', 1791, 575445264, 3689, 593892, 17524535651),
    ('63.99', 1937, 622125950, 3898, 657931, 20514257416),
    ('63.95', 2903, 931754879, 5817, 982732, 45728438918),
    ('63.92', 4614, 1479552676, 9305, 1539228, 114573900985),
    ('63.91', 5718, 1832896458, 11358, 1938423, 176125022930),
    ('63.9', 7526, 2411566171, 15172, 2505360, 304080432569),
    ('63.88', 20458, 6553193951, 41380, 6685539, 2213153757383),
    ('63.87', 129169, 41360882482, 257277, 42022352, 86490907096415),
    ('63.869', 271754, 87017970688, 547002, 86435363, 378242181336368),
    ('63.8681', 9484522, 3037035501590, 18898830, 2896728028, 437958152721155173),
    ('63.868073', 316739245, 101422974489260, 633668462, 92480998495, 468818336269414375877),
    ('63.868072131', 381387972510, 122124123729492189, 768867005491, 102164910191548, 628409828521444853245510439),
]

def check():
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
    costs()
    if "--search" in argv:
        for name, row in zip(TARGETS, ROWS):
            answer = search(name)
            need(answer == row, ("search", name, answer, row))
            print("    "+repr(answer)+",",flush=True)
        need(len(ROWS) == len(TARGETS) == 16, "search count")
        print("PASS: all sixteen separated schedule searches reproduce the printed choices.")
    else:
        check()
