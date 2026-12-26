#!/usr/bin/env python3
"""Exact rational checks for the shared multiplier and fixed-test obstructions.

The real-variable proofs are in review/Shared.lean, review/FaceTight.lean
and review/FaceLimit.lean. These numbers have no lower-bound interpretation
for arbitrary sorting networks. Python does not verify sorting.
"""
from fractions import Fraction as F
from check_child_limits import LOG2, bit, inside, need
from check_tight import X, h, H


def common():
    p, d = F(230,4096), F(152,4096)
    t = F("0.9326945")
    x,y = p-d,p+d
    l,r = 16*X(x)/25,16*X(y)/25
    a,b,c = map(F, ("0.10537138538", "0.04873542917", "0.14869737242"))
    need(0 < p <= F(1,2) and 0 <= d <= p, "split")
    need(X(p)**3 <= (a + 12*X(p)/125)**4, "upper parent factor")
    for z,u in [(x,b),(y,c)]:
        need((u + 12*X(z)/125)**4 <= X(z)**3, "lower child factor")
    need(b+c==F("0.19743280159"), "first")
    w = 703*h(x)[0]+203*h(1-x)[0]+203*h(y)[0]+703*h(1-y)[0]+500*h(2*d)[0]
    w += 48*(X(x)**2+X(y)**2)-306*(X(x)+X(y))
    k = 703*H(p)[1]-306*X(p)+48*X(p)**2-500*d*LOG2[0]+18*min(d,16*X(p)/25)
    need(w >= F("229.4547402") and k <= F("123.687842"), "entropy enclosures")
    # For u=g*j the support inequality implies m*g <= n. Use the most
    # permissive fee, since j is greater than twice the squared rate.
    for s,j in ((0,F("1.902006")),(r,F("1.84956"))):
        fee = 2*d*l/(2*(1-p)+d)+2*d*s/(2*p+d)
        v = F("123.687842")-250*fee
        need(v >= 0 and j >= 2*t*t, "signs")
        m = j*((b+c)-j*a)
        n = 4*t*t*v - j*(F("229.4547402")+18*(l+s)-500*fee)
        if s == 0:
            need(m<0 and n/m>F("1128.015529"), "low face")
        else:
            need(m>0 and n/m<F("1128.011881"), "high face")
    q = bit("0.8285")
    floor = F(416,99)*bit(t)[0]+6*q[0]
    old = F(416,99)*bit("0.9327")[1]+6*q[1]
    new = F(416,99)*bit("0.932634208")[1]+6*q[1]
    need(F("63.9068182") < floor < old, "common rate price")
    need(F("0.038746") < F("63.9068182")-new, "support separation")
    need(new-F("63.8634445") < F("0.004628"), "charged residual")
    need(new-F("63.6271635") < F("0.240909"), "zero residual")
    print("PASS: shared support would need both g > 1128.015529 and g < 1128.011881.")
    print("PASS: common-price floor, gain and two fixed-potential residual bounds.")


def branching():
    rho,sigma = F(1,485),F(968,485)
    gamma,xi,q,t = F(4401,4895),F(449,500),F(1999,2000),F("0.932634208")
    need(sigma == 2*(1-rho) and xi < gamma and 0 < q < 1, "branching")
    low = F("0.003848588"), F("1.861419856")
    high = F("0.003875"), F("1.860031")
    for x,v,w in zip((rho,sigma),low,high):
        need(v**gamma.denominator <= x**gamma.numerator, "lower power")
        need(x**xi.numerator <= w**xi.denominator, "upper power")
    need(sum(low) >= 2*t and sum(high) <= 2*t*q, "propagation")
    a,b = bit(t),bit("0.8285")
    floor = tuple((6-2*gamma)*x+6*y for x,y in zip(a,b))
    gap = tuple(2*(gamma-F(89,99))*x for x in a)
    inside("new fixed-test price floor", floor, "63.8662673492368","63.8662673492369")
    inside("new conditional headroom", gap, "0.0018047809818","0.0018047809819")


if __name__ == "__main__":
    common()
    branching()
