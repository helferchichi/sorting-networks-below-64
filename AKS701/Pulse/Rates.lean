import AKS701.Pulse.Parameters
import AKS701.LawRates

/-!
Absolute error units.  Eight bulk units make μ/128; eight thin units
make εμ. Heights carries the decay proofs, including the square-root
factor in the fast test. This file converts the tests to packet budgets.
-/
namespace AKS701.Pulse
open Law Real
noncomputable section
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 400

namespace Param
variable (Z : Param)

def r0 := dy (2*Z.z)
def bulk := Z.r0^2/32768
def thin := Z.r0^3/4096
def V : ℝ := 2^(liftBits Z.h)

theorem r0_pos : 0 < Z.r0 := dy_pos _
theorem r0_le : Z.r0 ≤ 1 := by
  apply (dy_anti (by omega : 0 ≤ 2*Z.z)).trans
  norm_num [dy]
  exact le_rfl
theorem V_one : 1 ≤ Z.V := one_le_pow₀ (by norm_num)
theorem V_pos : 0 < Z.V := lt_of_lt_of_le zero_lt_one Z.V_one
theorem V_cover : 1 ≤ Z.V^9 * Z.r0 := by
  rw [V,← pow_mul,r0]
  calc
    1 = (2:ℝ)^(2*Z.z) * dy (2*Z.z) := (dy_cancel _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by have := lift_spec Z.h; unfold z; omega)) (dy_pos _).le
theorem bulk_pos : 0 < Z.bulk := by have := Z.r0_pos; unfold bulk; positivity
theorem thin_pos : 0 < Z.thin := by have := Z.r0_pos; unfold thin; positivity
theorem thin_le : Z.thin ≤ Z.bulk := by
  have hr : Z.r0 ≤ 1/8 := by
    exact (dy_anti (by have := Z.large; omega : 3 ≤ 2*Z.z)).trans (by norm_num [dy])
  have := mul_le_mul_of_nonneg_left hr (sq_nonneg Z.r0)
  unfold thin bulk
  linarith [sq_nonneg Z.r0]
theorem thin_dy : Z.thin^2 = dy (12*Z.z+24) := by
  unfold thin r0
  rw [div_pow,← pow_mul]
  have hx : ∀ i j : ℕ, dy i^j = dy (i*j) := fun i j => by
    unfold dy; rw [pow_mul,div_pow,one_pow]
  rw [hx,show 2*Z.z*6 = 12*Z.z by omega,dy_add]
  norm_num [dy]
  ring
theorem mu_dy : Z.mu = Z.r0^2/32 := by
  rw [mu,g,r0,dy]; push_cast
  rw [div_pow,← pow_mul,one_pow,pow_succ,show 2*Z.z*2 = 4*Z.z by omega]
  field_simp
  ring
theorem eps_dy : Z.eps = Z.r0/16 := by
  rw [eps,r,r0,dy]; push_cast
  rw [← pow_mul,mul_comm Z.z 2]; field_simp
theorem small_volume {m c : ℕ} (h : 8*Z.b*m ≤ c) :
    (m:ℝ) ≤ 2*Z.r0*c := by
  have hb : (8*(Z.b:ℝ)) * (2*Z.r0) = 1 := by
    rw [b,r0,dy]; push_cast
    rw [← mul_assoc,mul_right_comm (8:ℝ) _ 2,mul_comm (8*2:ℝ),
      show (8*2:ℝ) = 2^4 by norm_num,← pow_add,show Z.x+4 = 2*Z.z by
        have := Z.y_eq; unfold x; omega]
    exact dy_cancel _
  have hp : (0:ℝ) < Z.b := by exact_mod_cast Nat.zero_lt_of_lt Z.b_gt
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8*Z.b by positivity)
  rw [← mul_assoc (8*(Z.b:ℝ)) (2*Z.r0),hb,one_mul]; exact_mod_cast h

theorem rate_full : θ₀^Z.full ≤ Z.bulk/32 := by
  apply Z.card.full_ok.trans
  have he : dy (16*Z.h) = Z.r0^2 := by
    rw [sq,r0,← dy_add]; congr 1; unfold z; omega
  rw [dy_add,he,bulk,show dy 20 = 1/1048576 by norm_num [dy]]
  exact le_of_eq (by ring)

theorem rate_polar : φ₀^Z.polar ≤ Z.bulk/8 := by
  apply Z.card.order_ok.trans
  have he : dy (16*Z.h) = Z.r0^2 := by
    rw [sq,r0,← dy_add]; congr 1; unfold z; omega
  rw [dy_add,he,bulk,show dy 18 = 1/262144 by norm_num [dy]]
  exact le_of_eq (by ring)

theorem rate_fast :
    θ₀^Z.fast * Z.V * √(3*((Z.h:ℝ)+5)) ≤ Z.r0/32768 := by
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right Z.card.short_ok Z.V_pos.le).trans
  rw [show shortBits Z.h = 2*Z.z+15+liftBits Z.h by unfold shortBits z; omega,dy_add,dy_add,V,
    mul_assoc, mul_comm (dy (liftBits Z.h)), dy_cancel, mul_one, r0,
    show dy 15 = 1/32768 by norm_num [dy]]
  exact le_of_eq (by ring)

theorem rate_fast_bulk : θ₀^Z.fast ≤ Z.r0/1048576 := by
  have hx : 0 ≤ θ₀ := by norm_num [θ₀]
  have hh : 1 ≤ √(3*((Z.h:ℝ)+5)) := Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) Z.h])
  have hv : (32:ℝ) ≤ Z.V := by
    have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by have := Z.base; have := lift_spec Z.h; omega : 5 ≤ liftBits Z.h)
    exact (by norm_num : (32:ℝ) ≤ 2^5).trans ht
  have hp := (le_mul_of_one_le_right (mul_nonneg (show 0 ≤ θ₀^Z.fast by positivity) Z.V_pos.le) hh).trans Z.rate_fast
  linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ θ₀^Z.fast by positivity)]

end Param
end
end AKS701.Pulse
