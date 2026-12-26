#!/usr/bin/env python3
"""Check compression and ordering witnesses independently of their generators.

Reads the numeric trees emitted as Lean data. This cross-check uses rational
arithmetic for the affine supports and atanh enclosures. It does not parse
or certify Lean proofs. CertCover and PolarCheck justify the passage from
these finite inequalities to the full continuum, including the axes.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import re


D = Path(__file__).resolve().parents[1] / "AKS701"
M = 1 << 52
Q = M*M
theta = F(9344, 10000)
low2 = F(6931471803, 10**10)
high2 = F(6931471808, 10**10)


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def log_series(t, n):
    s = 2*sum(t**j/j for j in range(1, 2*n, 2))
    return s, s+2*t**(2*n+1)/(1-t*t)


@lru_cache(None)
def logs(x):
    """Tighter bounds than the Lean fixed-point reduction; no floors."""
    check(0 < x <= 1, ("log", x))
    k = 0
    while 2*x < 1:
        x *= 2
        k += 1
    a, b = log_series((1-x)/(1+x), 8)
    return a+k*low2, b+k*high2


def line(k, x):
    return x*(logs(k)[1]-1)+k


def source(z, c, e, x):
    X = z*(1-z)
    # Tangents of X and X+X^2, not of X^2 alone.
    slope = 1-2*z
    return e+c*(X+slope*(x-z))+4*(X+X*X+(1+2*X)*slope*(x-z))


def young(g, c, e):
    check(g > 0 and c >= 0 and e >= 0, "Young signs")
    check(4*7**7*g**9 <= 9**9*c**7*e**2, ("Young",g,c,e))


def test(witness, i, j, s, t):
    g, z, w, c, e, f, l = witness
    check(0 < z < w < 1, ("centres", z, w))
    young(g, c+15+3*g/8, e)
    young(g, f+15+3*g/8, l)
    for p in (F(i,M), F(j,M)):
        X = p*(1-p)
        H = p*logs(p)[0]+(1-p)*logs(1-p)[0]
        for q in (F(s,M), F(t,M)):
            d = p*q
            x, y = p-d, p+d
            check(0 <= x <= y <= 1, ("split",p,d))
            T = (source(z,c,e,x)+source(w,f,l,y)
                 + 65*line(z,x)+15*line(1-z,1-x)
                 + 15*line(w,y)+65*line(1-w,1-y)+50*line(w-z,2*d))
            K = 65*H-11*X+4*X*X-50*d*high2
            check(K > 0, ("negative K",p,d))
            right = 16*g*theta**2*K
            check((max(T,0)**2/right+3*X/8)**9 <= X**7, ("corner",p,d))


def tree(it, i, j, s, t):
    typ, data = next(it)
    if typ == "leaf":
        r = [F(int(z),Q) for z in data.split(",")]
        test(r,i,j,s,t)
        return 1
    v = int(data)
    if typ == "vert":
        check(i < v < j, ("vertical cut",i,v,j))
        return tree(it,i,v,s,t)+tree(it,v,j,s,t)
    check(typ == "horiz" and s < v < t, ("horizontal cut",s,v,t))
    return tree(it,i,j,s,v)+tree(it,i,j,v,t)


def compress():
    src = (D/"CertData.lean").read_text()
    bands = re.findall(r"def band(\d+) : Cover :=(.*?)\ntheorem", src, re.S)
    count = 0
    check(len(bands) == 43, "band count")
    root = "band1"
    for j, (num, body) in enumerate(bands, start=1):
        check(int(num) == j, num)
        it = iter(re.findall(r"\.(leaf|vert|horiz)\s+⟨?([0-9,]+)",body))
        cells = tree(it,M >> (j+1),M >> j,0,M)
        check(next(it,None) is None, ("trailing", num))
        count += cells
        if j > 1:
            root = f".vert {M >> j} band{j} ({root})"
    check(f"def full : Cover := {root}\n" in src, "outer cuts")
    check(count == 3209, count)
    print(f"Compression: {len(bands)} bands, {count} closed cells, {4*count} corner tests.")


def edge():
    # The two support checks after writing d=p*t. Both sides are affine
    # in -log(p); check the slope and the value at 30. For the latter,
    # a squared linear support minus a linear function is convex in t.
    a, b = log_series(F(1,3), 11)
    check(low2 < a <= b < high2 and 44*a > 30, "log(2)")
    D0 = F("0.999999")
    g, c, e, f, l = map(F, ("70.24636","97.23444","2.075959","47.23444","25.982645"))
    young(g,c,e)
    young(g,f,l)
    for t in [0,1]:
        T = 80+50*t+c*(1-t)+f*(1+t)+e+l
        check(T <= F("252.527484") and T**2 <= 16*g*theta**2*D0*65, "slope")
    g, c, e, f, l = map(F, ("2100.70523","2760.17613","74.498253","1415.77661","770.802834"))
    young(g,c,e)
    young(g,f,l)
    z = F(1916006058479380246302910297367,Q)
    u = F(19324406574411980300795796137333,Q)
    v = F(18366403545172290177644340988649,Q)
    for t in [0,1]:
        # h(1+t)=2h((1+t)/2)-(1+t)log 2; h(2t)=2h(t)-2t log 2.
        B = ((80+50*t)*30+65*line(z,1-t)+30*line(u,F(1+t,2))+100*line(v,t)
             -(15+115*t)*low2+58+50*t+F("0.0000006"))
        K = 65*30+54*F("0.99999999")-50*t*F("0.693147181")
        T = F("7668.227304")-F("66.830806")*t
        check(B+c*(1-t)+f*(1+t)+e+l <= T, ("intercept support",t))
        check(T**2 <= 16*g*theta**2*D0*K, ("intercept",t))
    print("Small densities: both rational support checks passed.")


def order():
    src = (D/"PolarData.lean").read_text()
    rows = re.findall(r"⟨(\d+),(\d+),(\d+)⟩", src)
    x = F(0)
    for js, us, vs in rows:
        y, u, v = F(int(js),8192), F(int(us),8192**2), F(int(vs),8192**2)
        check(x < y <= F(1,2), ("ordering cut",x,y))
        check((y*(1+y))**11 <= u**16 and ((1-x)*(2-x))**11 <= v**16, "roots")
        X = x*(1-x)
        left = u*(1-X*x*(1+x)/8) + v*(1-X*(1-y)*(2-y)/8)
        check(left <= 2*F(8285,10000)*(1-y*(1-y)/8), ("ordering",x,y))
        x = y
    check(2*x == 1, "last ordering cut")
    print(f"Ordering: {len(rows)} closed cells.")


def obstruction(old):
    """A failed scalar test at one admissible dyadic split, not a depth bound."""
    if old:
        i, j, m, n = 665, 442, 3, 4
        q, weight, floor = F("0.93461"), F(17,4), F("65.666752")
        roots = (39441181032, 125750397251, 87660715376)
    else:
        i, j, m, n = 973, 639, 7, 9
        q, weight, floor = F("0.93437777"), F(38,9), F("65.223589")
        roots = (47651282866, 151967295259, 106053538608)
    p, d = F(i,16384), F(j,16384)
    check(0 < d < p and p+d < 1, "admissible split")
    x, y = p-d, p+d
    def h(z, right=False):
        return z*logs(z)[int(right)]
    def H(z, right=False):
        return h(z,right) + h(1-z,right)
    def X(z):
        return z*(1-z)
    def Y(z, right=False):
        if old:
            return (13*H(z,right)-20*X(z))/25
        return (15*H(z,right)-11*X(z)+4*X(z)**2)/50
    def power(z,k,right=False):
        a, b = F(k,10**12), F(k+1,10**12)
        check(a**n <= X(z)**m <= b**n, ("root",z))
        return (b if right else a) - (0 if old else 3*X(z)/8)
    l = power(x,roots[0])+power(y,roots[1])
    r = Y(x)+Y(y)+h(x)+h(2*d)+h(1-y)
    u = power(p,roots[2],True)
    v = Y(p,True)+H(p,True)-d*low2
    check(min(l,r,u,v) > 0 and l*r > 4*q*q*u*v, ("obstruction",i,j))
    check(weight*low2/logs(q)[1]+6*low2/logs(F("0.8285"))[1] > floor,
          ("price floor", q))
    print(f"{'Old' if old else 'New'} test fails at theta={q}, (p,d)=({i},{j})/16384;"
          f" corresponding price must exceed {floor}.")


if __name__ == "__main__":
    edge()
    obstruction(True)
    obstruction(False)
    order()
    compress()
    print("PASS: independent rational checks. See Lean for soundness and network transfer.")
