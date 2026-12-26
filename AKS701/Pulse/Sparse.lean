import AKS701.Pulse.Rates

/-!
The half-height arrival is much smaller. We keep the entropy in the
potential until after multiplying it by that volume. This saves a
power of the sparsity that the uniform square-root estimate loses.
-/
namespace AKS701.Pulse
open Law Real
noncomputable section
set_option maxHeartbeats 1600000
variable {Z : Param} {M c p C η : ℝ}

theorem entropy_line (Z : Param) (hp : valid p) :
    H p ≤ 8*(Z.h:ℝ)*rare p + Z.r0 := by
  have he : H p = H (rare p) := by
    unfold rare
    rcases le_total p (1-p) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,H_eq,binEntropy_one_sub]
  have hi := tangent hp.rare_nn Z.r0_pos
  have hj := tangent hp.rare_valid.flip.1 (by norm_num : (0:ℝ)<1)
  rw [log_one] at hj
  have hl : -log Z.r0 ≤ 8*(Z.h:ℝ) := by
    rw [Param.r0,dy,log_div one_ne_zero (by positivity),log_one,log_pow,Param.z]
    push_cast
    have ht : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) Z.h)]
  rw [he,H]
  linarith [mul_le_mul_of_nonneg_right hl hp.rare_nn]

theorem power_line (Z : Param) (hp : valid p) :
    A₀ p ≤ Z.V^2*(rare p + Z.r0) := by
  have hr := Z.r0_pos
  have hx := hp.X_nn
  have hy := hp.rare_nn
  apply hp.A_upper.trans
  apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by positivity)
  rw [← rpow_mul_natCast hx,show (7:ℝ)/9*↑(9:ℕ) = ↑(7:ℕ) by norm_num,rpow_natCast]
  have hv : 1 ≤ Z.V^9*(rare p+Z.r0) :=
    Z.V_cover.trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg Z.V_pos.le _))
  calc
    _ ≤ (rare p+Z.r0)^7 := pow_le_pow_left₀ hx (by linarith [hp.X_rare]) _
    _ ≤ (Z.V^9*(rare p+Z.r0))^2*(rare p+Z.r0)^7 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hv)
    _ = _ := by ring

theorem W_noise (hp : valid p) (he : 0 ≤ η) (hc : C ≤ H p+η) :
    W p C ≤ W p (H p)+√η := by
  have hn : 0 ≤ A₀ p*(Y p+H p) := mul_nonneg hp.A_nn
    (add_nonneg hp.Y_nn (hp.Y_nn.trans hp.Y_le))
  unfold W
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hc hp.A_nn,mul_le_mul_of_nonneg_right hp.A_le he,
    sq_sqrt hn,sq_sqrt he,mul_nonneg (sqrt_nonneg (A₀ p*(Y p+H p))) (sqrt_nonneg η)]

theorem fast_potential (hp : valid p) (hm : 0 ≤ M) (hc : 0 ≤ c)
    (hv : M ≤ 2*Z.r0*c) (hs : M*rare p ≤ Z.r0^2*c/16) :
    M*W p (H p) ≤ Z.V*√(3*((Z.h:ℝ)+5))*Z.r0^2*c := by
  have hr := Z.r0_pos
  have ht := Z.V_pos
  have ha : M*A₀ p ≤ 3*Z.V^2*Z.r0^2*c := by
    linarith [mul_le_mul_of_nonneg_left (power_line Z hp) hm,
      mul_le_mul_of_nonneg_left hs (sq_nonneg Z.V),
      mul_le_mul_of_nonneg_left hv (show 0 ≤ Z.V^2*Z.r0 by positivity),
      show 0 ≤ Z.V^2*Z.r0^2*c by positivity]
  have hb : M*(Y p+H p) ≤ ((Z.h:ℝ)+5)*Z.r0^2*c := by
    linarith [mul_le_mul_of_nonneg_left (entropy_line Z hp) hm,
      mul_le_mul_of_nonneg_left hp.Y_le hm,
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) Z.h),
      mul_le_mul_of_nonneg_right hv hr.le,show 0 ≤ Z.r0^2*c by positivity]
  have hn := add_nonneg hp.Y_nn (hp.Y_nn.trans hp.Y_le)
  have hk := mul_le_mul ha hb (mul_nonneg hm hn) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow M,W,sq_sqrt (mul_nonneg hp.A_nn hn),mul_pow,mul_pow (Z.V*_),
    mul_pow Z.V,sq_sqrt (by positivity)]
  linarith

theorem fast_cost (hp : valid p) (hm : 0 ≤ M) (hc : 0 ≤ c)
    (hv : M ≤ 2*Z.r0*c) (hs : M*rare p ≤ Z.r0^2*c/16) :
    M*(8*θ₀^Z.fast*W p (H p)) ≤ Z.thin*c := by
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  have h₁ := mul_le_mul_of_nonneg_left (fast_potential hp hm hc hv hs)
    (show 0 ≤ θ₀^Z.fast by positivity)
  have h₂ := mul_le_mul_of_nonneg_right Z.rate_fast (show 0 ≤ Z.r0^2*c by positivity)
  unfold Param.thin
  linarith

end
end AKS701.Pulse
