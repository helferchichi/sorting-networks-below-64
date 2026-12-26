import AKS701.Relay.Tariff

/-!
# A switch indexed by the number of upward edges

A downward edge stays in the same row. An upward edge moves from row
r+1 to row r. The old capacity clock can cross the same log threshold
many times, but can cross the row threshold only once on any path.
-/
namespace AKS701.Relay.Band
set_option maxHeartbeats 1400000

variable {Z : Param} {d t i : ℕ}

def climb (t i : ℕ) := (t-i)/2
def row (d t i : ℕ) := d-1-climb t i

class Plan (Z : Param) (d : ℕ) where
  p : ℕ
  m : ℕ
  stop : 3 ≤ p
  mid : p ≤ m
  initial : m+1 < d
  fast : 28*Z.cut + d ≤ 28*(Z.x*(p+1)+2)+(p+1)
  full : 28*Z.wide + d ≤ 28*(Z.x*(m+1)+2)+(m+1)

theorem row_down (d t i : ℕ) : row d (t+1) (i+1) = row d t i := by
  unfold row climb; omega

theorem dial_down (t i : ℕ) : dial (t+1) (i+1) = dial t i+1 := by unfold dial; omega
theorem dial_up (t i : ℕ) : dial (t+1) i = dial t (i+1)-2 := by unfold dial; omega

theorem frame (ha : On Z d t i) :
    2 ≤ row d t i ∧ row d t i + climb t i + 1 = d ∧
    lc Z d t i = (↑(Z.x*row d t i):ℤ) + 2 + dial t i/28 ∧
    dial t i ≤ 2 ∧ (row d t i:ℤ) - d ≤ dial t i := by
  have hb : i + 2*climb t i = t ∧ i ≤ climb t i+3 := by
    unfold On bot phase at ha
    unfold climb
    omega
  have hd : dial t i = i-(climb t i:ℤ)-1 := by unfold dial; omega
  have he : lc Z d t i = (Z.x:ℤ)*((d:ℤ)-climb t i-1) + 2 + dial t i/28 := by
    have hh : (i:ℤ)-(t:ℤ) = -2*(climb t i:ℤ) := by omega
    rw [lc,hh,Z.x_eq]
    ring
  have hr : climb t i + 3 ≤ d := by
    by_contra! hn
    have hu : (Z.x:ℤ)*((d:ℤ)-climb t i-1) ≤ (Z.x:ℤ) :=
      mul_le_of_le_one_right (by positivity) (by omega)
    have := active_log ha; have := Z.x_eq; omega
  have hc : (row d t i:ℤ) = (d:ℤ)-climb t i-1 := by unfold row; omega
  rw [← hc,← Nat.cast_mul] at he
  exact ⟨by omega,by omega,he,by omega,by omega⟩

theorem row_up (ha : On Z d (t+1) i) :
    row d t (i+1) = row d (t+1) i+1 ∨
    row d t (i+1) = d-1 ∧ row d (t+1) i = d-1 := by
  have h := (frame ha).1
  have := ha.2.2
  unfold row climb at *
  omega

theorem width (ha : On Z d t i) : (lc Z d t i).toNat ≤ Z.x*row d t i+2 := by
  have := frame ha; omega

theorem threshold {r k : ℕ} (ha : On Z d t i) (hr : k < row d t i)
    (h : 28*r+d ≤ 28*(Z.x*(k+1)+2)+(k+1)) : r ≤ (lc Z d t i).toNat := by
  have := Nat.mul_le_mul_left Z.x (show k+1 ≤ row d t i by omega)
  have := frame ha
  omega

end AKS701.Relay.Band
