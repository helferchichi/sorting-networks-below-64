import AKS701.TwoContract
import AKS701.ChildCharge

/-! Sparse companion branch. The price of the exponent is a 23-bit
offset paid in the short-packet height, not per wire. -/
namespace AKS701.Law.Two
open Real
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 9600
set_option exponentiation.threshold 2500
variable {p d u v C η x y z c e : ℝ}

def β : ℝ := 89/99
def T (p c : ℝ) := 8388608*(rare p+c)^β
def best (p c d : ℝ) := min (W₂ p c d) (T p c)

private theorem support (hx : 0 ≤ x) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hk : 89^89*10^10 ≤ 99^99*c^89*e^10) : x^β ≤ c*x+e := by
  have h₁ : 0 ≤ 99*c*x/89 := by positivity
  have h₂ : 0 ≤ 99*e/10 := by positivity
  have hh := geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 89/99) (by norm_num : (0:ℝ) ≤ 10/99) h₁ h₂ (by norm_num)
  apply le_trans _ (hh.trans_eq (by ring :
    89/99*(99*c*x/89)+10/99*(99*e/10) = c*x+e))
  apply le_of_pow_le_pow_left₀ (by decide : (99:ℕ) ≠ 0) (by positivity)
  rw [← rpow_mul_natCast hx, β, mul_pow,← rpow_mul_natCast h₁,← rpow_mul_natCast h₂,
    show (89:ℝ)/99*↑(99:ℕ) = ↑(89:ℕ) by norm_num,
    show (10:ℝ)/99*↑(99:ℕ) = ↑(10:ℕ) by norm_num,rpow_natCast,rpow_natCast,rpow_natCast]
  linarith only [mul_le_mul_of_nonneg_right hk (pow_nonneg hx 89)]

theorem two_powers (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : 0.975*x+0.5*y ≤ 1.000008*z) :
    x^β+y^β ≤ 2*θ₂*z^β := by
  have hβ : 0 < β := by norm_num [β]
  rcases hz.eq_or_lt with h₀|h₀
  · have he : x = 0 := by linarith
    have hf : y = 0 := by linarith
    simp [he,hf,← h₀,zero_rpow hβ.ne']
  have hm : 0.975*(x/z)+0.5*(y/z) ≤ 1.000008 := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ h₀]
    exact h
  have h₁ := support (c := 1.635075) (e := 0.000493) (div_nonneg hx hz)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := support (c := 0.8385) (e := 0.187762) (div_nonneg hy hz)
    (by norm_num) (by norm_num) (by norm_num)
  have hw : (x/z)^β+(y/z)^β ≤ 2*θ₂ := by unfold θ₂; linarith only [h₁,h₂,hm]
  rw [div_rpow hx hz,div_rpow hy hz,← add_div,div_le_iff₀ (rpow_pos_of_pos h₀ _)] at hw
  exact hw

private theorem tiny (he : 0 ≤ η) (ht : η ≤ dy 92) : 8388608*η^β ≤ √η := by
  have h₀ : η ≤ 1 := ht.trans (by norm_num [dy])
  have h₁ := rpow_le_rpow_of_exponent_ge' he h₀ (by norm_num : (0:ℝ) ≤ 1/2+1/4)
    (by norm_num [β] : 1/2+1/4 ≤ β)
  have h₂ : η^((1:ℝ)/4) ≤ 1/8388608 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num)
    rw [← rpow_mul_natCast he,show (1:ℝ)/4*↑(4:ℕ) = 1 by norm_num,rpow_one]
    exact ht.trans (by norm_num [dy])
  rw [rpow_add' he (by norm_num),← sqrt_eq_rpow] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg η)]

theorem add_noise (hx : 0 ≤ x) (he : 0 ≤ η) (ht : η ≤ dy 92) :
    8388608*(x+η)^β ≤ 8388608*x^β+√η := by
  have hh := Real.rpow_add_le_add_rpow hx he (by norm_num [β] : 0 ≤ β)
    (by norm_num [β] : β ≤ 1)
  linarith only [hh,tiny he ht]


theorem coarse (hp : valid p) (hr : rare p ≤ 2*dy 720) (ht : dy 92 ≤ η)
    (hc : C ≤ H p+η) : best p C d ≤ √η := by
  have hη := (dy_pos 92).le.trans ht
  have hs : √(rare p) ≤ dy 160 := sqrt_le_iff.mpr ⟨(dy_pos _).le,hr.trans (by norm_num [dy])⟩
  have ha : A₂ p ≤ 1/2 := (A_upper hp).trans
    ((hp.pow_hi (by norm_num)).trans (hs.trans (by norm_num [dy])))
  have hb : base p d+C ≤ 2*η := by
    have hh : 5*dy 160 ≤ dy 92 := by norm_num [dy]
    unfold base
    linarith only [hh,ht,hs,hp.H_upper,Y_le hp,hc,memo_le p d,hp.H_lower,hp.X_nn]
  apply (min_le_left _ _).trans
  apply sqrt_le_sqrt
  linarith only [mul_le_mul_of_nonneg_left hb (A_nn hp),mul_le_mul_of_nonneg_right ha hη]

theorem dominates (hp : valid p) (hc : 0 ≤ C) (hr : dy 720 ≤ rare p) :
    W₂ p C d ≤ T p C := by
  have hr' := lt_of_lt_of_le (dy_pos _) hr
  have hz : 0 < rare p+C := by positivity
  have h₁ : 1/68719476736 ≤ (rare p)^((19:ℝ)/396) := by
    apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ) ≠ 0) (rpow_nonneg hp.rare_nn _)
    rw [← rpow_mul_natCast hp.rare_nn]
    apply le_trans (show ((1:ℝ)/68719476736)^20 ≤ dy 720 by norm_num [dy])
    apply hr.trans
    simpa using rpow_le_rpow_of_exponent_ge' hp.rare_nn hp.rare_le
      (by norm_num : (0:ℝ) ≤ (19:ℝ)/396*↑(20:ℕ))
      (by norm_num : (19:ℝ)/396*↑(20:ℕ) ≤ 1)
  have h₂ : A₂ p ≤ 68719476736*(rare p+C)^((79:ℝ)/99) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hp.rare_nn (le_add_of_nonneg_right hc) (by norm_num : (0:ℝ) ≤ 79/99))
      (by norm_num : (0:ℝ) ≤ 68719476736))
    rw [show (79:ℝ)/99 = 3/4+19/396 by norm_num,rpow_add hr']
    apply (A_upper hp).trans
    apply (rpow_le_rpow hp.X_nn hp.X_rare (by norm_num : (0:ℝ) ≤ 3/4)).trans
    linarith only [mul_le_mul_of_nonneg_left h₁ (rpow_nonneg hp.rare_nn ((3:ℝ)/4))]
  have hl : -log (rare p) ≤ 720 := by
    have hh := log_le_log (dy_pos _) hr
    rw [dy,log_div one_ne_zero (by positivity),log_one,log_pow] at hh
    push_cast at hh; linarith [log_two_lt_d9]
  have he : H p = H (rare p) := by
    unfold rare
    rcases le_total p (1-p) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,H_eq,binEntropy_one_sub]
  have h₃ : H p ≤ 721*rare p := by
    have hh := tangent hp.rare_valid.flip.1 (show (0:ℝ) < 1 by norm_num)
    rw [log_one] at hh
    rw [he,H]
    change -(rare p)*log (rare p)+h (1-rare p) ≤ _
    linarith only [hh,mul_le_mul_of_nonneg_left hl hp.rare_nn]
  have h₄ : base p d+C ≤ 1024*(rare p+C) := by
    unfold base
    linarith only [Y_le hp,h₃,hc,hp.rare_nn,hp.X_rare,memo_le p d]
  unfold T
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,← rpow_mul_natCast hz.le,show β*↑(2:ℕ) = 79/99+1 by norm_num [β],
    rpow_add hz,rpow_one]
  linarith only [mul_le_mul_of_nonneg_left h₄ (A_nn hp),mul_le_mul_of_nonneg_right h₂ hz.le]

end
end AKS701.Law.Two
