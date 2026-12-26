import AKS701.ChildPotential
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# A sharper fourth branch from the individual child caps

The low child has its own entropy cap. For sparse zero-one splits, the
mutual information I already pays almost half the cost of that child, in
addition to the half charged by the averaging formula. This permits a
power of (rare + cost), rather than a square root product.
-/
namespace AKS701.Law.Fine
open Real
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2500
variable {p d u v C η x y z c e : ℝ}

def β : ℝ := 193/214
def T (p c : ℝ) := 1048576*(rare p+c)^β
def best (p c : ℝ) := min (Child.best p c) (T p c)

/-- This is only needed on the small-density side. There is no hypothesis
on the cost at the upper child. The tiny linear loss covers the tail where
p-d is too small for I to be comparable with H(p-d). -/
theorem information (hs : Split p d) (hr : p ≤ dy 119840) :
    0.9995*(H (p-d)+(p-d)) ≤ 2*I p d+0.00000004*p := by
  rcases hs.valid.1.eq_or_lt with hp|hp
  · have hd := le_antisymm (hs.2.1.trans hp.ge) hs.1
    subst p; subst d; simp [H,h,I,J]
  have hsm : p ≤ 0.000000001 := (hr.trans (dy_anti (by decide : 32 ≤ 119840))).trans (by norm_num [dy])
  have h0 : 0 < 1-p := by linarith
  have hw : 80000 ≤ -log p := by
    have hl := log_le_log hp hr
    rw [dy,log_div one_ne_zero (by positivity),log_one,log_pow] at hl
    push_cast at hl; linarith [log_two_gt_d9]
  have hl : h (1-p) ≥ p*(1-p) := by
    have h₁ := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos h0) h0.le
    unfold h; linarith only [h₁]
  have h₁ := tangent hs.1 hp
  have h₂ := tangent hs.high.flip.1 (by norm_num : (0:ℝ) < 1)
  have h₃ := tangent hs.low.flip.1 (by norm_num : (0:ℝ) < 1)
  have h₄ := tangent hs.low.1 (div_pos hp (by positivity : (0:ℝ) < 2^26))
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

theorem asymmetric (hs : Split p d) (hr : p ≤ dy 119840) (he : 0 ≤ η)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : C = I p d+(u+v)/2)
    (hu' : u ≤ H (p-d)+η) :
    0.99975*(rare (p-d)+u)+0.5*(rare (p+d)+v) ≤ 1.00000002*(rare p+C+η) := by
  have h : rare p = p := min_eq_left (by have : p ≤ 1/2 := (hr.trans (dy_anti (by decide : 1 ≤ 119840))).trans (by norm_num [dy]); linarith)
  have hC : 0 ≤ C := by linarith [hs.I_nn]
  rw [h]
  have hm (a : ℝ) : rare a ≤ a := min_le_left _ _
  linarith only [hc,hC,he,information hs hr,hu',hm (p-d),hm (p+d)]

private theorem support (hx : 0 ≤ x) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hk : 193^193*21^21 ≤ 214^214*c^193*e^21) : x^β ≤ c*x+e := by
  have h₁ : 0 ≤ 214*c*x/193 := by positivity
  have h₂ : 0 ≤ 214*e/21 := by positivity
  have hh := geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 193/214) (by norm_num : (0:ℝ) ≤ 21/214) h₁ h₂ (by norm_num)
  apply le_trans _ (hh.trans_eq (by ring :
    193/214*(214*c*x/193)+21/214*(214*e/21) = c*x+e))
  apply le_of_pow_le_pow_left₀ (by decide : (214:ℕ) ≠ 0) (by positivity)
  rw [← rpow_mul_natCast hx, β, mul_pow,← rpow_mul_natCast h₁,← rpow_mul_natCast h₂,
    show (193:ℝ)/214*↑(214:ℕ) = ↑(193:ℕ) by norm_num,
    show (21:ℝ)/214*↑(214:ℕ) = ↑(21:ℕ) by norm_num,rpow_natCast,rpow_natCast,rpow_natCast]
  linarith only [mul_le_mul_of_nonneg_right hk (pow_nonneg hx 193)]

theorem two_powers (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : 0.99975*x+0.5*y ≤ 1.00000002*z) :
    x^β+y^β ≤ 2*θ₀*z^β := by
  have hβ : 0 < β := by norm_num [β]
  rcases hz.eq_or_lt with h₀|h₀
  · have he : x = 0 := by linarith
    have hf : y = 0 := by linarith
    simp [he,hf,← h₀,zero_rpow hβ.ne']
  have hm : 0.99975*(x/z)+0.5*(y/z) ≤ 1.00000002 := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ h₀]
    exact h
  have h₁ := support (c := 1.68497865) (e := 0.00031409) (div_nonneg hx hz)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := support (c := 0.84270) (e := 0.18308546) (div_nonneg hy hz)
    (by norm_num) (by norm_num) (by norm_num)
  have hw : (x/z)^β+(y/z)^β ≤ 2*θ₀ := by unfold θ₀; linarith only [h₁,h₂,hm]
  rw [div_rpow hx hz,div_rpow hy hz,← add_div,div_le_iff₀ (rpow_pos_of_pos h₀ _)] at hw
  exact hw

private theorem tiny (he : 0 ≤ η) (ht : η ≤ dy 80) : 1048576*η^β ≤ √η := by
  have h₀ : η ≤ 1 := ht.trans (by norm_num [dy])
  have h₁ := rpow_le_rpow_of_exponent_ge' he h₀ (by norm_num : (0:ℝ) ≤ 1/2+1/4)
    (by norm_num [β] : 1/2+1/4 ≤ β)
  have h₂ : η^((1:ℝ)/4) ≤ 1/1048576 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num)
    rw [← rpow_mul_natCast he,show (1:ℝ)/4*↑(4:ℕ) = 1 by norm_num,rpow_one]
    exact ht.trans (by norm_num [dy])
  rw [rpow_add' he (by norm_num),← sqrt_eq_rpow] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg η)]

theorem add_noise (hx : 0 ≤ x) (he : 0 ≤ η) (ht : η ≤ dy 80) :
    1048576*(x+η)^β ≤ 1048576*x^β+√η := by
  have hh := Real.rpow_add_le_add_rpow hx he (by norm_num [β] : 0 ≤ β)
    (by norm_num [β] : β ≤ 1)
  linarith only [hh,tiny he ht]

/-- Large noise is cheaper to cover by the interior branch, whose
population factor is tiny at the affected parent and both children. -/
theorem coarse (hp : valid p) (hr : rare p ≤ 2*dy 119840) (ht : dy 80 ≤ η)
    (hc : C ≤ H p+η) : best p C ≤ √η := by
  have hη := (dy_pos 80).le.trans ht
  have hs : √(rare p) ≤ dy 160 := sqrt_le_iff.mpr ⟨(dy_pos _).le,hr.trans ((mul_le_mul_of_nonneg_left
    (dy_anti (by decide : 400 ≤ 119840)) (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num [dy]))⟩
  have ha : A₀ p ≤ 1/2 := hp.A_upper.trans
    ((hp.pow_hi (by norm_num)).trans (hs.trans (by norm_num [dy])))
  have hb : Y p+C ≤ 2*η := by
    have hh : 4*dy 160 ≤ dy 80 := by norm_num [dy]
    linarith only [hh,ht,hs,hp.H_upper,hp.Y_le,hc]
  apply (min_le_left _ _).trans
  apply (min_le_left _ _).trans
  apply (min_le_left _ _).trans
  apply sqrt_le_sqrt
  linarith only [mul_le_mul_of_nonneg_left hb hp.A_nn,mul_le_mul_of_nonneg_right ha hη]

/-- The extra 10 bits in the new normalization are exactly what is
needed to cover the difference in exponents down to density 2^(-119840).
No large integer power needs to be expanded. -/
theorem dominates (hp : valid p) (hc : 0 ≤ C) (hr : dy 119840 ≤ rare p) :
    Child.T p C ≤ T p C := by
  have hz := (dy_pos 119840).trans_le (hr.trans (le_add_of_nonneg_right hc))
  have ha : 1/1024 ≤ (rare p+C)^((1:ℝ)/11984) := by
    apply le_of_pow_le_pow_left₀ (by decide : (11984:ℕ) ≠ 0) (rpow_nonneg hz.le _)
    rw [← rpow_mul_natCast hz.le, show (1:ℝ)/11984*↑(11984:ℕ) = 1 by norm_num,rpow_one]
    have he : ((1:ℝ)/1024)^11984 = dy 119840 := by
      rw [show (1024:ℝ) = 2^10 by norm_num,div_pow,one_pow,← pow_mul,dy]
    exact he.le.trans (hr.trans (le_add_of_nonneg_right hc))
  rw [T,Child.T,show β = Child.β+1/11984 by norm_num [β,Child.β],rpow_add hz]
  linarith only [mul_le_mul_of_nonneg_left ha (rpow_nonneg (add_nonneg hp.rare_nn hc) Child.β)]

end
end AKS701.Law.Fine
