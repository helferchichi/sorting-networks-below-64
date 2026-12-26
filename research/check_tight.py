#!/usr/bin/env python3
"""Rational cross-check of the two scalar witnesses in review/TwoTight.lean.

Logarithms here use rational series with remainders, not the grid routine
of the Lean proof. No assumption that the witnesses are realized by words.
"""
from fractions import Fraction as F
from check_child_limits import LOG2, bit, log_interval, need


def h(x):
    q, j = 1/x, 0
    while q > 2:
        q /= 2
        j += 1
    return tuple(x*(a+j*b) for a, b in zip(log_interval(q), LOG2))


def H(x):
    return tuple(a+b for a, b in zip(h(x), h(1-x)))


def X(x):
    return x*(1-x)


def Y(x, entropy):
    return (203*entropy-306*X(x)+48*X(x)**2)/500


def test(i, j, positive, costs, aa, ww, obstruction, price, saving):
    p, d = F(i, 4096), F(j, 4096)
    u, v = map(F, costs)
    a, b, e = map(F, aa)
    parent, left, right = map(F, ww)
    theta = F(obstruction)
    x, y = p-d, p+d
    l, r = (16*X(x)/25, 16*X(y)/25) if positive else (F(0), F(0))
    q = 2*d*l/(2*(1-p)+d) + 2*d*r/(2*p+d)
    need(0 <= d <= min(p, 1-p), "parent split")
    for w, s, cost in ((x,l,u), (y,r,v)):
        need(0 <= s <= min(w, 1-w) and min(w, 1-w) >= F(1, 2**720), "child")
        need(cost >= 0 and cost+s*LOG2[1] <= H(w)[0], "orientation")
    need(positive or q == 0, "vanishing charge")
    need(u+v+q <= h(x)[0]+2*h(d)[0]+h(1-y)[0]-2*d*LOG2[1], "budget")
    need(X(p)**3 <= (a+12*X(p)/125)**4 and a > 0, "parent power")
    z = H(p)[1]
    need(a*(Y(p,z)+18*16*X(p)/(500*25)+z-d*LOG2[0]-q/2) <= parent**2, "parent value")
    for w, s, cost, m, low in ((x,l,u,b,left), (y,r,v,e,right)):
        need(m > 0 and (m+12*X(w)/125)**4 <= X(w)**3, "child power")
        need(low**2 <= m*(Y(w,H(w)[0])+18*s/500+cost), "child value")
    need(2*parent*theta < left+right, "strict obstruction")
    lower = F(416,99)*bit(theta)[0]+6*bit("0.8285")[0]
    upper = F(416,99)*bit("0.9327")[1]+6*bit("0.8285")[1]
    need(F(price) < lower and upper-F(price) < F(saving), "price and gap")
    print(f"PASS: p={p}, d={d}, charge={'positive' if positive else 'zero'}: "
          f"factor > {obstruction}, price > {price}, saving < {saving}.")


if __name__ == "__main__":
    test(320,203,True,("0.1066","0.3079748"),
         ("0.132112106","0.065323775","0.182109143"),
         ("0.19626632","0.09664900","0.26943754"),
         "0.932627","63.8634445","0.046912")
    test(128,89,False,("0.05181","0.18033509"),
         ("0.069670298","0.029357662","0.101192990"),
         ("0.10647306","0.04464273","0.15387777"),
         "0.9322569","63.6271635","0.283193")
