import AKS701.FusionPotential
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Charging one child's entropy directly

The low child has its own entropy cap. For sparse zero-one splits, the
mutual information I already pays almost half the cost of that child, in
addition to the half charged by the averaging formula. This permits a
power of (rare + cost), rather than a square root product.
-/
namespace AKS701.Law.Child
open Real
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2500
variable {p d u v C η x y z c e : ℝ}

def β : ℝ := 101/112
def T (p c : ℝ) := 1024*(rare p+c)^β
def best (p c : ℝ) := min (Fusion.best p c) (T p c)

/-- This is only needed on the small-density side. There is no hypothesis
on the cost at the upper child. The tiny linear loss covers the tail where
p-d is too small for I to be comparable with H(p-d). -/
theorem information (hs : Split p d) (hr : p ≤ dy 720) :
    0.95*(H (p-d)+(p-d)) ≤ 2*I p d+0.000016*p := by
  rcases hs.valid.1.eq_or_lt with hp|hp
  · have hd := le_antisymm (hs.2.1.trans hp.ge) hs.1
    subst p; subst d; simp [H,h,I,J]
  have hsm : p ≤ 0.0000001 := hr.trans (by norm_num [dy])
  have h0 : 0 < 1-p := by linarith
  have hw : 490 ≤ -log p := by
    have hl := log_le_log hp hr
    rw [dy,log_div one_ne_zero (by positivity),log_one,log_pow] at hl
    push_cast at hl; linarith [log_two_gt_d9]
  have hl : h (1-p) ≥ p*(1-p) := by
    have h₁ := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos h0) h0.le
    unfold h; linarith only [h₁]
  have h₁ := tangent hs.1 hp
  have h₂ := tangent hs.high.flip.1 (by norm_num : (0:ℝ) < 1)
  have h₃ := tangent hs.low.flip.1 (by norm_num : (0:ℝ) < 1)
  have h₄ := tangent hs.low.1 (div_pos hp (by positivity : (0:ℝ) < 2^17))
  rw [log_one] at h₂ h₃
  rw [log_div hp.ne' (by positivity),log_pow] at h₄
  push_cast at h₄
  have hb : log 2 ≤ 0.69315 := by linarith [log_two_lt_d9]
  have h₅ := mul_le_mul_of_nonneg_left hb hs.low.1
  have h₆ := mul_le_mul_of_nonneg_left hw hs.low.1
  have h₇ := mul_le_mul_of_nonneg_right hsm hp.le
  unfold I J H
  have he : h p = -p*log p := rfl
  linarith only [hl,h₁,h₂,h₃,h₄,h₅,h₆,h₇,he,hp,hs.low.1]

theorem asymmetric (hs : Split p d) (hr : p ≤ dy 720) (he : 0 ≤ η)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : C = I p d+(u+v)/2)
    (hu' : u ≤ H (p-d)+η) :
    0.975*(rare (p-d)+u)+0.5*(rare (p+d)+v) ≤ 1.000008*(rare p+C+η) := by
  have h : rare p = p := min_eq_left (by have : p ≤ 1/2 := hr.trans (by norm_num [dy]); linarith)
  have hC : 0 ≤ C := by linarith [hs.I_nn]
  rw [h]
  have hm (a : ℝ) : rare a ≤ a := min_le_left _ _
  linarith only [hc,hC,he,information hs hr,hu',hm (p-d),hm (p+d)]

private theorem support (hx : 0 ≤ x) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hk : 101^101*11^11 ≤ 112^112*c^101*e^11) : x^β ≤ c*x+e := by
  have h₁ : 0 ≤ 112*c*x/101 := by positivity
  have h₂ : 0 ≤ 112*e/11 := by positivity
  have hh := geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 101/112) (by norm_num : (0:ℝ) ≤ 11/112) h₁ h₂ (by norm_num)
  apply le_trans _ (hh.trans_eq (by ring :
    101/112*(112*c*x/101)+11/112*(112*e/11) = c*x+e))
  apply le_of_pow_le_pow_left₀ (by decide : (112:ℕ) ≠ 0) (by positivity)
  rw [← rpow_mul_natCast hx, β, mul_pow,← rpow_mul_natCast h₁,← rpow_mul_natCast h₂,
    show (101:ℝ)/112*↑(112:ℕ) = ↑(101:ℕ) by norm_num,
    show (11:ℝ)/112*↑(112:ℕ) = ↑(11:ℕ) by norm_num,rpow_natCast,rpow_natCast,rpow_natCast]
  linarith only [mul_le_mul_of_nonneg_right hk (pow_nonneg hx 101)]

theorem two_powers (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : 0.975*x+0.5*y ≤ 1.000008*z) :
    x^β+y^β ≤ 2*θ₀*z^β := by
  have hβ : 0 < β := by norm_num [β]
  rcases hz.eq_or_lt with h₀|h₀
  · have he : x = 0 := by linarith
    have hf : y = 0 := by linarith
    simp [he,hf,← h₀,zero_rpow hβ.ne']
  have hm : 0.975*(x/z)+0.5*(y/z) ≤ 1.000008 := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ h₀]
    exact h
  have h₁ := support (c := 1.64307) (e := 0.000398) (div_nonneg hx hz)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := support (c := 0.8426) (e := 0.183178) (div_nonneg hy hz)
    (by norm_num) (by norm_num) (by norm_num)
  have hw : (x/z)^β+(y/z)^β ≤ 2*θ₀ := by unfold θ₀; linarith only [h₁,h₂,hm]
  rw [div_rpow hx hz,div_rpow hy hz,← add_div,div_le_iff₀ (rpow_pos_of_pos h₀ _)] at hw
  exact hw

private theorem tiny (he : 0 ≤ η) (ht : η ≤ dy 40) : 1024*η^β ≤ √η := by
  have h₀ : η ≤ 1 := ht.trans (by norm_num [dy])
  have h₁ := rpow_le_rpow_of_exponent_ge' he h₀ (by norm_num : (0:ℝ) ≤ 1/2+1/4)
    (by norm_num [β] : 1/2+1/4 ≤ β)
  have h₂ : η^((1:ℝ)/4) ≤ 1/1024 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num)
    rw [← rpow_mul_natCast he,show (1:ℝ)/4*↑(4:ℕ) = 1 by norm_num,rpow_one]
    exact ht.trans (by norm_num [dy])
  rw [rpow_add' he (by norm_num),← sqrt_eq_rpow] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg η)]

theorem add_noise (hx : 0 ≤ x) (he : 0 ≤ η) (ht : η ≤ dy 40) :
    1024*(x+η)^β ≤ 1024*x^β+√η := by
  have hh := Real.rpow_add_le_add_rpow hx he (by norm_num [β] : 0 ≤ β)
    (by norm_num [β] : β ≤ 1)
  linarith only [hh,tiny he ht]

/-- Large noise is cheaper to cover by the interior branch, whose
population factor is tiny at the affected parent and both children. -/
theorem coarse (hp : valid p) (hr : rare p ≤ 2*dy 720) (ht : dy 40 ≤ η)
    (hc : C ≤ H p+η) : best p C ≤ √η := by
  have hη := (dy_pos 40).le.trans ht
  have hs : √(rare p) ≤ dy 80 := sqrt_le_iff.mpr ⟨(dy_pos _).le,hr.trans (by norm_num [dy])⟩
  have ha : A₀ p ≤ 1/2 := hp.A_upper.trans
    ((hp.pow_hi (by norm_num)).trans (hs.trans (by norm_num [dy])))
  have hb : Y p+C ≤ 2*η := by
    have hh : 4*dy 80 ≤ dy 40 := by norm_num [dy]
    linarith only [hh,ht,hs,hp.H_upper,hp.Y_le,hc]
  apply (min_le_left _ _).trans
  apply (min_le_left _ _).trans
  apply sqrt_le_sqrt
  linarith only [mul_le_mul_of_nonneg_left hb hp.A_nn,mul_le_mul_of_nonneg_right ha hη]

/-- The coefficient 1024 is paid once in the height test. It does not
multiply the additive noise in the packet induction. -/
theorem dominates (hp : valid p) (hc : 0 ≤ C) (hr : dy 720 ≤ rare p) :
    Fusion.S p C ≤ T p C := by
  have hr' := lt_of_lt_of_le (dy_pos _) hr
  have hz : 0 < rare p+C := by positivity
  have h₁ : 1/1024 ≤ (rare p)^((19:ℝ)/1400) := by
    apply le_of_pow_le_pow_left₀ (by decide : (72:ℕ) ≠ 0) (rpow_nonneg hp.rare_nn _)
    rw [← rpow_mul_natCast hp.rare_nn]
    apply le_trans (show ((1:ℝ)/1024)^72 ≤ dy 720 by norm_num [dy])
    apply hr.trans
    simpa using rpow_le_rpow_of_exponent_ge' hp.rare_nn hp.rare_le
      (by norm_num : (0:ℝ) ≤ (19:ℝ)/1400*↑(72:ℕ))
      (by norm_num : (19:ℝ)/1400*↑(72:ℕ) ≤ 1)
  have h₂ : (rare p)^((79:ℝ)/100) ≤ 1024*(rare p+C)^((45:ℝ)/56) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hp.rare_nn (le_add_of_nonneg_right hc) (by norm_num : (0:ℝ) ≤ 45/56))
      (by norm_num : (0:ℝ) ≤ 1024))
    rw [show (45:ℝ)/56 = 79/100+19/1400 by norm_num,rpow_add hr']
    linarith only [mul_le_mul_of_nonneg_left h₁ (rpow_nonneg hp.rare_nn ((79:ℝ)/100))]
  unfold T Fusion.S Fusion.A Fusion.R
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,← rpow_mul_natCast hz.le,show β*↑(2:ℕ) = 45/56+1 by norm_num [β],
    rpow_add hz,rpow_one]
  linarith only [mul_le_mul_of_nonneg_right h₂ hz.le]

end
end AKS701.Law.Child
