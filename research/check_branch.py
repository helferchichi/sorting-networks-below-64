#!/usr/bin/env python3
"""Integer cross-check of the branching obstruction, independent of Lean.

This checks the supports and scalar constants. The Lean induction in
AKS701/Branch.lean is what makes the bound valid for arbitrary potentials.
"""
from fractions import Fraction as F
from check_child_limits import bit, inside
from check_grouped import need


def check():
    rho, sigma = F(1,586), F(585,293)
    beta, gamma, xi = F(193,214), F(4485,4973), F(9,10)
    theta, decay = F("0.9344"), F(999,1000)
    need(2*(1-rho) == sigma and 0 < rho <= F(1,4), "branch resources")
    need(xi < beta < gamma < 1, "power order")
    low = (F(3189450,10**9), F(1865610552,10**9))
    high = (F(323,10**5), F(186321,10**5))
    for z,l,u in zip([rho,sigma],low,high):
        # Compare powers of integers without taking roots.
        need(l.numerator**4973*z.denominator**4485 <=
             z.numerator**4485*l.denominator**4973, "lower power")
        need(z.numerator**9*u.denominator**10 <=
             u.numerator**10*z.denominator**9, "upper power")
    need(sum(low) >= 2*theta and sum(high) <= 2*theta*decay, "induction recurrence")
    print("Exact lower supports at 4485/4973, margin over 2 theta:", sum(low)-2*theta)
    print("Exact upper supports at 9/10, margin below 2 theta times Q:",
          2*theta*decay-sum(high))
    need(F(7,3)**2 < 8 and rho/2 < (1-rho)/3, "sparse cost")
    need(F(1,4)+F("0.69315") < 1, "orientation")
    need(32*8 == 256 and 4096*16 == 256**2, "seed and packet constants")
    need(gamma-beta == F(1,214*4973) and 2*(gamma-beta) == F(1,532111), "adjacent powers")
    need(6-2*beta == F(449,107), "coefficient")
    a,b = bit("0.9344"),bit("0.8285")
    floor = tuple((6-2*gamma)*x+6*y for x,y in zip(a,b))
    gap = tuple(x/532111 for x in a)
    inside("conditional floor", floor, "64.97348829018301", "64.97348829018303")
    inside("distance to floor", gap, "0.000019198579", "0.000019198580")
    need(gap[1] < F("0.0000192"), "distance")
    print("PASS: power bounds and scalar checks for the conditional price obstruction.")


if __name__ == "__main__":
    check()
