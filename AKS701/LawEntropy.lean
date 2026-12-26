import AKS701.LawPairs
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Entropy estimates, including the closed endpoints. -/
namespace AKS701.Law
open Real Set
noncomputable section
set_option maxHeartbeats 1500000
variable {p d : ℝ}

/-- The quadratic correction helps away from the sparse endpoint. -/
def Y (p : ℝ) := (15*H p-11*X p+4*(X p)^2)/50

theorem H_eq : H = binEntropy := by
  funext x; rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]; rfl

theorem valid.flip (hp : valid p) : valid (1-p) := ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
theorem valid.rare_nn (hp : valid p) : 0 ≤ rare p := le_min hp.1 hp.flip.1
theorem valid.rare_le (hp : valid p) : rare p ≤ 1 := (min_le_left _ _).trans hp.2
theorem valid.rare_valid (hp : valid p) : valid (rare p) := ⟨hp.rare_nn,hp.rare_le⟩
theorem valid.X_nn (hp : valid p) : 0 ≤ X p := mul_nonneg hp.1 hp.flip.1
theorem valid.X_rare (hp : valid p) : X p ≤ rare p :=
  le_min (mul_le_of_le_one_right hp.1 hp.flip.2) (mul_le_of_le_one_left hp.flip.1 hp.2)
theorem valid.X_le (hp : valid p) : X p ≤ 1 := hp.X_rare.trans hp.rare_le
theorem valid.rare_X (hp : valid p) : rare p ≤ 2*X p := by
  unfold rare X; rcases le_total p (1-p) with h|h
  · rw [min_eq_left h]; nlinarith [hp.1]
  · rw [min_eq_right h]; nlinarith [hp.2]

theorem Split.low (hs : Split p d) : Law.valid (p-d) :=
  ⟨sub_nonneg.mpr hs.2.1,(sub_le_self _ hs.1).trans hs.valid.2⟩
theorem Split.high (hs : Split p d) : Law.valid (p+d) :=
  ⟨add_nonneg hs.valid.1 hs.1,by linarith [hs.2.2]⟩

theorem tangent {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    h s ≤ -s*log t + t-s := by
  rcases hs.eq_or_lt with h0|h0
  · subst s; simp [h,ht.le]
  have ha := log_le_sub_one_of_pos (div_pos ht h0)
  rw [log_div ht.ne' h0.ne'] at ha
  have hb := mul_le_mul_of_nonneg_right ha h0.le
  rw [sub_mul (t/s),div_mul_cancel₀ _ h0.ne'] at hb
  unfold h; linarith

theorem Split.I_nn (hs : Split p d) : 0 ≤ I p d := by
  have hp := hs.valid
  rcases hp.1.eq_or_lt with h₀|h₀
  · have hd := le_antisymm (hs.2.1.trans h₀.ge) hs.1
    simp [I,J,H,h,← h₀,hd]
  rcases hp.2.eq_or_lt with h₁|h₁
  · have hd : d = 0 := by linarith [hs.2.2,hs.1]
    simp [I,J,H,h,h₁,hd]
  have h₂ := sub_pos.mpr h₁
  have ha := tangent hs.low.1 (mul_pos h₀ h₀)
  have hb := tangent hs.1 (mul_pos h₀ h₂)
  have hc := tangent hs.high.flip.1 (mul_pos h₂ h₂)
  rw [log_mul h₀.ne' h₀.ne'] at ha
  rw [log_mul h₀.ne' h₂.ne'] at hb
  rw [log_mul h₂.ne' h₂.ne'] at hc
  unfold I J H h at *
  linarith

theorem valid.H_lower (hp : valid p) : 2*X p ≤ H p := by
  have hl {x : ℝ} (hx : 0 ≤ x) : x*(1-x) ≤ h x := by
    rcases hx.eq_or_lt with h₀|h₀
    · simp [← h₀,h]
    unfold h; nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h₀) hx]
  unfold X H; linarith [hl hp.1,hl hp.flip.1]

theorem valid.Y_lower (hp : valid p) : X p / 5 ≤ Y p := by
  unfold Y; linarith [hp.H_lower,hp.X_nn,sq_nonneg (X p)]
theorem valid.Y_nn (hp : valid p) : 0 ≤ Y p := (div_nonneg hp.X_nn (by norm_num)).trans hp.Y_lower
theorem valid.Y_le (hp : valid p) : Y p ≤ H p := by
  unfold Y; nlinarith [hp.H_lower,hp.X_nn,hp.X_le]

theorem valid.H_upper (hp : valid p) : H p ≤ 2*√(rare p) := by
  have he : H p = H (rare p) := by
    unfold rare
    rcases le_total p (1-p) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,H_eq,binEntropy_one_sub]
  rw [he,H]
  let v := rare p
  have h0 : 0 ≤ v := hp.rare_nn
  have hu : h (1-v) ≤ v := by
    have hh := tangent hp.rare_valid.flip.1 (show (0:ℝ) < 1 by norm_num)
    rw [log_one] at hh
    unfold v; linarith
  change h v + h (1-v) ≤ 2*√v
  have hl := tangent (sqrt_nonneg v) (show (0:ℝ) < 1 by norm_num)
  rw [log_one] at hl
  have hl' : h v = 2*√v*h (√v) := by
    have ht := negMulLog_mul (√v) (√v)
    rw [mul_self_sqrt h0] at ht
    change negMulLog v = 2*√v*negMulLog (√v)
    linarith
  rw [hl']
  nlinarith [sq_sqrt h0,sqrt_nonneg v,mul_le_mul_of_nonneg_left hl (sqrt_nonneg v)]

theorem Y_concave : ConcaveOn ℝ (Icc 0 1) Y := by
  let dy := fun p : ℝ => (15*(log (1-p)-log p)-11*(1-2*p)+8*X p*(1-2*p))/50
  let ddy := fun p : ℝ => (15*(-1/(1-p)-1/p)+22+8*((1-2*p)^2-2*X p))/50
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (f' := dy) (f'' := ddy) ?_ ?_ ?_ ?_
  · unfold Y X; rw [H_eq]; exact Continuous.continuousOn (by fun_prop)
  · intro x hx
    rw [interior_Icc,mem_Ioo] at hx
    have ha := hasDerivAt_binEntropy hx.1.ne' hx.2.ne
    have hb := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)
    unfold Y X; rw [H_eq]
    apply HasDerivAt.hasDerivWithinAt
    convert (((ha.const_mul 15).sub (hb.const_mul 11)).add
      ((hb.pow 2).const_mul 4)).div_const 50 using 1
    dsimp only [dy,X,Pi.mul_apply]; ring
  · intro x hx
    rw [interior_Icc,mem_Ioo] at hx
    have ha := (((hasDerivAt_id' x).const_sub 1).log (sub_pos.mpr hx.2).ne').sub
      ((hasDerivAt_id' x).log hx.1.ne')
    have hb := ((hasDerivAt_id' x).const_mul 2).const_sub 1
    have hc := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)
    apply HasDerivAt.hasDerivWithinAt
    convert (((ha.const_mul 15).sub (hb.const_mul 11)).add
      ((hc.const_mul 8).mul hb)).div_const 50 using 1
    dsimp only [ddy,X,Pi.mul_apply]; ring
  · intro x hx
    rw [interior_Icc,mem_Ioo] at hx
    have hp := hx.1
    have hq := sub_pos.mpr hx.2
    have hs : -1/(1-x)-1/x ≤ -4 := by
      field_simp
      nlinarith [sq_nonneg (x-1/2)]
    dsimp only [ddy,X]
    nlinarith [mul_nonneg hp.le hq.le]

theorem Split.Y_sum (hs : Split p d) : Y (p-d)+Y (p+d) ≤ 2*Y p := by
  have cc := Y_concave.2
  have hh := cc (show p-d ∈ Icc (0:ℝ) 1 from hs.low)
    (show p+d ∈ Icc (0:ℝ) 1 from hs.high) (a := 1/2) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2*(p-d)+1/2*(p+d) = p by ring] at hh
  linarith
end
end AKS701.Law
