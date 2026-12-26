#!/usr/bin/env python3
"""Independent integer checks of the two-potential stage.

These verify the support arithmetic and cost interval. The default
execution of check_child.py checks all final concrete schedules.
"""
from fractions import Fraction as F
import check_grouped as base
from check_grouped import ceil, need, A, B


C = F(421, 100)*A + 6*B


def lift(h):
    return min(ceil(8*h, 9), ceil(21*h, 25)+5)


def check_edge():
    theta = F(9344, 10000)
    for k, g, c, e, d, y, t, r, m, denom in [
        ("slope", 110562, 175800, 1672, 75800, 39578, 392850, 100000, 100000, 100000),
        ("start", 19554119, 30525350, 316741, 13410553, 6990509,
         69592853, 18349700, 17114797, 17730684)]:
        for j, z in [(c, e), (d, y)]:
            need(79**79*21**21*g**100 <= 100**100*j**79*z**21, (k, "Young"))
        need(c-d == m and c+e+d+y+r == t, (k, "support"))
        need(t*t <= 16*g*theta**2*denom, (k, "product"))
    need(F("0.69314")*256 >= 176 and F("0.69315")*256 <= 180, "cutoff")
    need(F(11,900)*64 <= 1 and 2**256 == 16**64, "power comparison")
    need(F(15,50)*181 <= 64 and 16*64 == 32**2, "switch comparison")
    need(2*1024**2 <= 2**256, "noise")
    need(3+F("0.69315")*5+F(1,32)-1+2+176 == F("183.497"), "constant")
    need(176-5*F("0.69315")-2*F("0.69314") == F("171.14797"), "slope")
    need(F("0.99999")+177-F("0.69315") == F("177.30684"), "denominator")
    print("Sparse branch: Young inequalities, headroom, supports and switch checked.")


def check_prices():
    def interval(x, n, j):
        s = 2*sum(x**(2*i+1)/(2*i+1) for i in range(n))
        u = s+2*x**(2*n+1)/(1-x*x)
        l, h = F(j, 10**24), F(j+1, 10**24)
        need(l < s <= u < h, ("atanh", x))
        return l, h
    a, b = interval(F(1, 3), 29, 693147180559945309417232)
    c, d = interval(F(41, 1209), 10, 67850666908174441059232)
    e, f = interval(F(343, 3657), 14, 188138442115519449566681)
    la, lb = F(1021577549853731879428, 10**20), F(368424003497564803106, 10**20)
    need(la < a/d <= b/c < la+F(1,10**20) <= A, "compression bit price")
    need(lb < a/f <= b/e < lb+F(1,10**20) <= B, "ordering bit price")
    lower = F(421,100)*la+6*lb
    need(F("65.1138550586960003") < lower < lower+F(1021,10**22)
         < F("65.1138550586960004") < C, "analytic interval")
    need(base.C-C == F(11,900)*A, "extra saving")
    print("65.1138550586960003 < C* < 65.1138550586960004; rational schedule cap", C)


if __name__ == "__main__":
    check_edge()
    check_prices()
