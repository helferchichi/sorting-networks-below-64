"""Write the untrusted integer witnesses for PolarData.lean to standard output."""

from math import isqrt


def root(n):
    x = n
    for _ in range(4):
        x = isqrt(x)
    return x + int(x**16 < n)


M = 8192
Q = M*M


def bounds(i, j):
    u = root((j*(M+j))**11 * Q**5)
    v = root(((M-i)*(2*M-i))**11 * Q**5)
    left = u*(8*Q**2 - i*(M-i)*i*(M+i))
    right = v*(8*Q**2 - i*(M-i)*(M-j)*(2*M-j))
    if 10000*(left+right) <= 2*8285*Q**2*(8*Q-j*(M-j)):
        return u, v


print("""import AKS701.PolarCheck

/-! Generated closed cells. The kernel verifies both endpoints, the
two root comparisons and the rational inequality on every cell. -/
namespace AKS701.Law.PolarCheck
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def rows : List Row := [""")
i = 0
rows = []
while i < M//2:
    j = i + 1
    while j < M//2 and bounds(i, j+1):
        j += 1
    u, v = bounds(i, j)
    rows.append(f"  ⟨{j},{u},{v}⟩")
    i = j
print(",\n".join(rows) + "]")
print("""
theorem checked : run 0 rows = true := by decide +kernel

theorem ordering_test : OrderingTest φ₀ := all checked

end AKS701.Law.PolarCheck""")
