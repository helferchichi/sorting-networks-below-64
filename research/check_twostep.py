#!/usr/bin/env python3
"""Independent integer/rational reproduction of the two-step schedule examples.

With --search, find candidate schedules, without claiming global optimality.
By default verify the finite charges and the prices. Lean is authoritative.
"""
from fractions import Fraction as F
from sys import argv
from check_grouped import ceil, need, B, V, P, VOLUME
from check_child_limits import bit, inside, LOG2, log_interval

U = 9948766094356979
A = F(U, P)
C = F(416,99)*A+6*B
TARGETS = ("66","65","64.5","64.1","64","63.99","63.95","63.92","63.911","63.9104",
           "63.91036","63.910356324")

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
    a,b = bit("0.9327"),bit("0.8285")
    need(F(U-1,P) < a[0] <= a[1] < A,"compression price")
    need(F(V-1,P) < b[0] <= b[1] < B,"ordering price")
    rate = tuple(F(416,99)*x+6*y for x,y in zip(a,b))
    inside("two-step rate", rate, "63.910356323515532", "63.910356323515544")
    old = bit("0.9344")
    saved = (F(449,107)*(old[0]-a[1]), F(449,107)*(old[1]-a[0]))
    lost = tuple((F(416,99)-F(449,107))*x for x in a)
    inside("gain from decay alone", saved, "1.12044133156", "1.12044133157")
    inside("price of the increased bit count", lost, "0.05729016631", "0.05729016632")
    inside("net gain", (saved[0]-lost[1],saved[1]-lost[0]), "1.063151165247", "1.063151165248")
    need(F(7970,125)<rate[0] and 126*127//2-31==7970, "finite prefix")
    need(F(454068575416,253605245) > F("1790.45") and
         F(258653853,69224676) > F("3.736"), "exponent comparisons")
    need((2*F(1744,198)+16)/8 == F(416,99), "coefficient")
    need(2*F(89,99)-1 == F(79,99), "exponent")
    need(F(79,99)-F(3,4) == F(19,396) < F(1,20), "dominance")
    g, c, d = F("1.677"), F("1.635075"), F("0.8385")
    e, f = F("0.000493"), F("0.187762")
    need(c == g*F("0.975") and d == g/2,"weights")
    for v,w in ((c,e),(d,f)):
        need(89**89*10**10 <= 99**99*v**89*w**10, "Young")
    need(g*F("1.000008")+e+f <= 2*F("0.9327"), "sparse contraction")
    need(68719476736**20 == 2**720 and 2**36*1024 == 8388608**2, "sparse factor")
    print("Rational ceiling:", C, flush=True)

def conditional_limit():
    rho, sigma, gamma, xi, t, q = F(1,485), F(968,485), F(2096,2331), F(449,500), F("0.9327"), F(1999,2000)
    need(sigma == 2*(1-rho) and xi < gamma and 0 < q < 1, "branching choices")
    low = (F("0.003846108"),F("1.861553909"))
    high = (F("0.003875"),F("1.860031"))
    for x,lo,hi in zip((rho,sigma),low,high):
        need(lo**gamma.denominator <= x**gamma.numerator, "lower power")
        need(x**xi.numerator <= hi**xi.denominator, "upper power")
    need(sum(low) >= 2*t and sum(high) <= 2*t*q, "propagation")
    a,b = bit(t),bit("0.8285")
    floor = tuple((6-2*gamma)*x+6*y for x,y in zip(a,b))
    gap = tuple(2*(gamma-F(89,99))*x for x in a)
    inside("fixed-test price floor", floor, "63.9064763008587","63.9064763008588")
    inside("conditional headroom", gap,"0.0038800226568","0.0038800226569")


def relaxation():
    """A symmetric tuple satisfying the older caps but not the two-step charge."""
    def entropy(x):
        y, n = 1/x, 0
        while y > 2:
            n += 1
            y /= 2
        return tuple(x*(i+n*j) for i,j in zip(log_interval(y), LOG2))
    def X(p):
        return p*(1-p)
    def base(p,h,d):
        return (203*h-306*X(p)+48*X(p)**2+18*min(d,16*X(p)/25))/500
    p,d,l,u = F(1,2),F(5,32),F(17,128),F(27,50)
    y = p-d
    hd,hy,hz = map(entropy,(d,y,1-y))
    H = (hy[0]+hz[0],hy[1]+hz[1])
    c = LOG2[0]-hd[1]-hy[1]+u, LOG2[1]-hd[0]-hy[0]+u
    need(0<c[0] and c[1]+d*LOG2[1]<LOG2[0] and u+l*LOG2[1]<H[0],"uncharged")
    need(LOG2[1]+F("0.027")<c[0]+d*LOG2[0]+2*d*l/(1+d),"charged")
    a,b = F("0.329554"),F("0.305672")
    need((a+F("0.096")*X(p))**4 >= X(p)**3, "parent power")
    need((b+F("0.096")*X(y))**4 <= X(y)**3, "child power")
    need(a*(base(p,LOG2[1],d)+c[1]) <= F("0.4858")**2, "parent ceiling")
    need(b*(base(y,H[0],l)+u) >= F("0.4535")**2, "child floor")
    need(F("0.4535")>F("0.9335")*F("0.4858"), "old relaxation fails")
    print("PASS: without the extra charge the symmetric example beats 0.9335; charged deficit > 0.027.")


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
    ('66', 101, 34027323, 221, 39244, 69224676),
    ('65', 212, 69808348, 421, 75389, 253605245),
    ('64.5', 395, 128471328, 793, 136695, 866639968),
    ('64.1', 1244, 400779062, 2522, 420443, 8481156040),
    ('64', 2658, 854086960, 5395, 886053, 38238460121),
    ('63.99', 2986, 959511246, 5989, 1012153, 48490178038),
    ('63.95', 6057, 1943822039, 12202, 2022618, 197431690624),
    ('63.92', 25345, 8128068345, 50837, 8353763, 3397408175335),
    ('63.911', 393748, 126277665716, 790219, 124938575, 789830180307380),
    ('63.9104', 6016254, 1928689846201, 12136237, 1827723893, 177453515280099678),
    ('63.91036', 73752244, 23643487462501, 147888307, 21841466352, 25840779761008996677),
    ('63.910356324', 619374788527, 198559114546504915, 1239223340080, 166207622562694, 1647746921430506278786832764),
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
    conditional_limit()
    relaxation()
    if "--search" in argv:
        for name, row in zip(TARGETS, ROWS):
            answer = search(name)
            need(answer == row, ("search", name, answer, row))
            print("    "+repr(answer)+",",flush=True)
        need(len(ROWS) == len(TARGETS) == 12, "search count")
        print("PASS: all twelve two-step schedule searches reproduce the printed choices.")
    else:
        check()
