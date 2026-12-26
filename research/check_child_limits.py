#!/usr/bin/env python3
"""Rational cross-checks for the analytic estimates in the child guide.

This checks the numerical parts, not the proofs about real arguments,
the packet induction or the infinite family of comparison networks.
It neither parses nor executes Lean. All intervals below face outward.
"""
from fractions import Fraction as F
from check_child import ROWS, need, price


def log_interval(q, n=36):
    """Lower and upper endpoints for ln q, for 1 <= q <= 2."""
    need(1 <= q <= 2, ("log argument", q))
    t = (q-1)/(q+1)
    s = sum(2*t**j/j for j in range(1, 2*n, 2))
    return s, s + 2*t**(2*n+1)/((2*n+1)*(1-t*t))


LOG2 = log_interval(F(2))


def bit(q):
    lo, hi = log_interval(1/F(q))
    return LOG2[0]/hi, LOG2[1]/lo


def inside(name, x, lo, hi):
    need(F(lo) < x[0] <= x[1] < F(hi), name)
    print(f"{lo} < {name} < {hi}")


def constants():
    a, b, a0 = bit("0.9344"), bit("0.8285"), bit("0.9348")
    def rate(factor, comp=a):
        return tuple(factor*x+6*y for x,y in zip(comp,b))
    before = rate(F(17,4), a0)
    mid1 = rate(F(38,9))
    mid2 = rate(F(421,100))
    end = rate(F(235,56))
    path = tuple(z+2 for z in rate(4))
    inside("direction 1", before, "65.79809197", "65.79809198")
    inside("W", mid1, "65.2387145370114", "65.2387145370115")
    inside("min(W,S)", mid2, "65.1138550586960003", "65.1138550586960004")
    inside("C", end, "64.9752123912158509", "64.9752123912158511")
    inside("saving", (before[0]-end[1], before[1]-end[0]), "0.822879583308", "0.822879583309")
    inside("fixed-interface floor", path, "64.9685422040031", "64.9685422040032")
    inside("gap", (end[0]-path[1], end[1]-path[0]), "0.0066701872126", "0.0066701872128")
    need(F(38,9)-F(421,100) == F(11,900), "second step")
    need(F(421,100)-F(235,56) == F(19,1400), "third step")
    need(2*(8+F(88,112))+16 == 8*F(235,56), "layer counts")
    need(3*16 == 6*8, "ordering weight")
    need(F(8224,127) < end[0] < end[1] < 65 < F(8483,129) < 66, "prefix")
    need(F(5605322444,258653853) > F("21.67") and F(281640184,66436501) > F("4.23"),
         "direction 1 comparison")

    # Numerical witnesses in the one-product obstruction at t=31/32.
    for alpha,u,v,q,k,lower in [
            ("0.793","0.064034","1.711169","0.934736","10.27","65.31"),
            ("0.8","0.0625","1.7193","0.93647","10.56","66.45")]:
        alpha,u,v,q,k,lower = map(F, (alpha,u,v,q,k,lower))
        i,j = alpha.numerator, alpha.denominator
        need(u**j <= F(1,32)**i and v**j <= F(63,32)**i, "root pair")
        need(0 <= u <= F("0.1") and v >= F("1.7"), "tilt")
        need(4*q*q < (u+v)*F(63,32) and k < bit(q)[0], "split")
        need((5-alpha)*k+6*b[0] > lower, "product barrier")
    need((5-F("0.793"))*a[0]+6*b[0] > end[1]+F("0.10799"), "separation")
    print("One-product obstruction witnesses and finite prefix prices checked.")
    return end


def lower_bounds():
    # Coefficients left after subtracting the square
    # ((1136+459v/25)y−41000x)^2, where v=log2(x) >= 0, xy=L.
    b, m = F(459,25), 13390**2
    need(20*(1156+1136) >= F(m,32*128), "coefficient of y^2")
    need(2*(1156+1136)*41000 >= F(m*134,128), "coefficient of L")
    need(4*b*41000 >= F(2*m,128), "coefficient of vL")
    c = F("64.9752123912158509")
    for target,k,threshold,w,j,s,offset in [
            (66,27,206735544,51000000,25,7807,52271561),
            (65,38,378433876124,93400000000,36,345931,2316853429)]:
        gap = target-c
        need(m/gap**2 >= 2**k-1, "bootstrap exponent")
        need(m*(1+F(k,128))/gap**2 > threshold, "range obstruction")
        need(1+w >= 2**j and s*s <= w*(1+F(j,128)), "offset witness")
        need(13390*s-gap*w > offset, "offset obstruction")
        print(f"Clock charge at {target}: zero intercept requires L > {threshold}; "
              f"at L={w}, extra cost > {offset}.")


def envelope():
    # Large branch. Compare intercepts at k=24 and then slopes, using J<=2r+2.
    def room(k):
        r = F(65*k,256)-F(3,4)
        return 1409*(1+F(k,128))-(21*r+F(33,4)*(2*r+2)+1454)
    need(5740**2 >= 2**24*(1+F(24,128)), "log lower")
    need(room(24) > 0 and room(25) > room(24), "large slope")
    need(3*(F(5740,45)+F(13,2)) <= F(5740,12), "large height")
    need(2**7 <= 12**2 and F(1409*45,8) <= 7926, "large main")
    need(45000*(F(8,45)+F(8,5740))+7926 <= 16000, "large fixed")
    # Small and intermediate branches. The quadratic is convex in s.
    need(15200+F("0.264")*3020 <= 16000, "small scale")
    need(3020**2 >= 2**22*(1+F(22,128)), "intermediate log")
    for s in (3020,5740):
        need((67-F("64.975"))*s*s/(1+F(22,128))+32529519 <= 16000*s,
             ("intermediate endpoint",s))
    print("The 13390 and 16000 envelope constants pass the rational tests.")


def schedules(end):
    hs = [184]+[h for _,i,_,j,_,_ in ROWS for h in (i,j)]
    for h in hs:
        x,a,b,_,_ = price(h)
        e = x.bit_length()-1
        _,hi = log_interval(F(x,2**e), 14)
        logx = e+hi/LOG2[0]
        need(a >= end[1]*x+1156+F(459,25)*logx, ("level",h))
        need(b-a >= 41000*x and (h < 128 or b <= 45000*x), ("fixed",h))
    print(f"PASS: log-sensitive floor and intercept tests at all {len(hs)} schedule entries.")


if __name__ == "__main__":
    limit = constants()
    lower_bounds()
    envelope()
    schedules(limit)
