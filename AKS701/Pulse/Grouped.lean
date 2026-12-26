import AKS701.Pulse.Parameters
import AKS701.BitPrices

/-!
# Grouped precision with the seven-ninths compression potential

The short tree pays 8h + ceil(8h/9) + 15 bits and a square-root
loss. Use the upper endpoints proved in BitPrices.lean. Exchange many
bits at once, rounding once per height. The validation for each concrete
schedule consists entirely of natural-number comparisons.
-/
namespace AKS701.Pulse.Grouped
open Law Real
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 68000

theorem compression : θ₀^10215775498537319 ≤ dy 1000000000000000 := by
  apply (AKS701.Grouped.comp_iff _ _).mp
  push_cast
  linarith only [AKS701.Grouped.comp_price.2]

theorem ordering : φ₀^3684240034975649 ≤ dy 1000000000000000 := by
  apply (AKS701.Grouped.ord_iff _ _).mp
  push_cast
  linarith only [AKS701.Grouped.ord_price.2]

theorem exchange {x : ℝ} {j k a r : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hk : 0 < k) (rate : x^j ≤ dy k) (h : j*r ≤ a*k) : x^a ≤ dy r := by
  apply le_of_pow_le_pow_left₀ hk.ne' (dy_pos _).le
  rw [← pow_mul,← dy_mul,mul_comm r k]
  apply (pow_le_pow_of_le_one hx hx' h).trans
  rw [pow_mul,dy_mul]
  exact pow_le_pow_left₀ (by positivity) rate _

/-- v controls the precision used to pay for the square root. The
scale 2^r is an upper bound on (3(h+5))^v, not on 3(h+5) itself. -/
theorem short_test {h f v r : ℕ} (hv : 0 < v)
    (hr : (3*(h+5))^v ≤ 2^r)
    (hf : 10215775498537319*((shortBits h)*(2*v)+r) ≤ f*(2*v)*1000000000000000) :
    θ₀^f * √(3*((h:ℝ)+5)) ≤ dy (shortBits h) := by
  have hd := exchange (by norm_num [θ₀]) (by norm_num [θ₀]) (by decide) compression hf
  have hw : (3*((h:ℝ)+5))^v ≤ (2:ℝ)^r := by exact_mod_cast hr
  apply le_of_pow_le_pow_left₀ (show 2*v ≠ 0 by omega) (dy_pos _).le
  rw [mul_pow,← pow_mul,pow_mul (√(3*((h:ℝ)+5))) 2,
    sq_sqrt (by positivity),← dy_mul]
  apply (mul_le_mul hd hw (by positivity) (dy_pos _).le).trans
  rw [dy_add,mul_assoc,mul_comm (dy r),dy_cancel,mul_one]

def Checks (h f u p v r : ℕ) : Prop :=
  8 ≤ h ∧ Box h f u p ∧ 0 < v ∧ (3*(h+5))^v ≤ 2^r ∧
  10215775498537319*((shortBits h)*(2*v)+r) ≤ f*(2*v)*1000000000000000 ∧
  10215775498537319*(16*h+20) ≤ u*1000000000000000 ∧ 3684240034975649*(16*h+18) ≤ p*1000000000000000

instance (h f u p v r : ℕ) : Decidable (Checks h f u p v r) := by
  unfold Checks; infer_instance

def schedule (h f u p v r : ℕ) (pass : Checks h f u p v r) : Param where
  h := h
  base := pass.1
  card := {
    fast := f
    full := u
    polar := p
    box := pass.2.1
    short_ok := short_test pass.2.2.1 pass.2.2.2.1 pass.2.2.2.2.1
    full_ok := exchange (by norm_num [θ₀]) (by norm_num [θ₀]) (by decide)
      compression pass.2.2.2.2.2.1
    order_ok := exchange (by norm_num [φ₀]) (by norm_num [φ₀]) (by decide)
      ordering pass.2.2.2.2.2.2 }

end AKS701.Pulse.Grouped
