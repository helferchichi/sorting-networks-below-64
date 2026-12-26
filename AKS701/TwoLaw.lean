import AKS701.LawRates
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The new potential remembers the next spread, capped at 16X/25.
Only the proof records this state; the shuffles are fixed for all inputs. -/
namespace AKS701.Law
noncomputable def θ₂ : ℝ := 9327/10000
namespace Two
open Real Set
noncomputable section
set_option maxHeartbeats 3200000
variable {p d C η e u v l r : ℝ}

def A₂ (p : ℝ) := (X p)^((3:ℝ)/4)-12*X p/125
def Y₂ (p : ℝ) := (203*H p-306*X p+48*(X p)^2)/500
def memo (p e : ℝ) := min e (16*X p/25)
def base (p e : ℝ) := Y₂ p+18*memo p e/500
def W₂ (p C e : ℝ) := √(A₂ p*(base p e+C))
def price (p d : ℝ) := 2*d/(2*p+d)
def charge (p d l r : ℝ) := price (1-p) d*l + price p d*r
def Score (p d l r q : ℝ) :=
  (A₂ (p-d)+A₂ (p+d))*(Y₂ (p-d)+Y₂ (p+d)+18*(l+r)/500+B₀ p d-q) ≤
    4*θ₂^2*A₂ p*(base p d+H p-d*log 2-q/2)
def TestAt (p d : ℝ) : Prop :=
  ∀ l r : ℝ, 0 ≤ l → l ≤ 16*X (p-d)/25 → 0 ≤ r → r ≤ 16*X (p+d)/25 →
    ∃ q, q ≤ charge p d l r ∧ Score p d l r q
def Test := ∀ p d : ℝ, Split p d → TestAt p d

theorem price_nn (hp : 0 ≤ p) (hd : 0 ≤ d) : 0 ≤ price p d := by
  unfold price; positivity
theorem charge_nn (hs : Split p d) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    0 ≤ charge p d l r :=
  add_nonneg (mul_nonneg (price_nn hs.valid.flip.1 hs.1) hl)
    (mul_nonneg (price_nn hs.valid.1 hs.1) hr)

theorem A_lower (hp : valid p) : X p / 2 ≤ A₂ p := by
  unfold A₂; linarith [hp.pow_lo (a := 3/4) (by norm_num) (by norm_num),hp.X_nn]
theorem A_nn (hp : valid p) : 0 ≤ A₂ p := (div_nonneg hp.X_nn (by norm_num)).trans (A_lower hp)
theorem A_upper (hp : valid p) : A₂ p ≤ (X p)^((3:ℝ)/4) := by
  unfold A₂; linarith [hp.X_nn]
theorem A_le (hp : valid p) : A₂ p ≤ 1 :=
  (A_upper hp).trans (rpow_le_one hp.X_nn hp.X_le (by norm_num))
theorem Y_lower (hp : valid p) : X p / 5 ≤ Y₂ p := by
  unfold Y₂; linarith [hp.H_lower,hp.X_nn,sq_nonneg (X p)]
theorem Y_nn (hp : valid p) : 0 ≤ Y₂ p := (div_nonneg hp.X_nn (by norm_num)).trans (Y_lower hp)
theorem Y_le (hp : valid p) : Y₂ p ≤ H p := by
  unfold Y₂; nlinarith [hp.H_lower,hp.X_nn,hp.X_le]
theorem memo_nn (hp : valid p) (he : 0 ≤ e) : 0 ≤ memo p e :=
  le_min he (by have := hp.X_nn; positivity)
theorem memo_le (p e : ℝ) : memo p e ≤ 16*X p/25 := min_le_right _ _
theorem base_nn (hp : valid p) (he : 0 ≤ e) : 0 ≤ base p e :=
  add_nonneg (Y_nn hp) (by have := memo_nn hp he; positivity)
@[simp] theorem base_zero (hp : valid p) : base p 0 = Y₂ p := by
  simp [base,memo,min_eq_left (show (0:ℝ) ≤ 16*X p/25 by linarith [hp.X_nn])]
theorem W_lo (hp : valid p) : rare p ≤ 8*W₂ p 0 0 := by
  have h := mul_le_mul (A_lower hp) (Y_lower hp) (div_nonneg hp.X_nn (by norm_num)) (A_nn hp)
  have hs : X p/4 ≤ W₂ p 0 0 := by
    rw [W₂,add_zero,base_zero hp]
    apply le_sqrt_of_sq_le; nlinarith [sq_nonneg (X p)]
  linarith [hp.rare_X]
theorem W_hi (hp : valid p) : W₂ p (H p) 0 ≤ 2*√(rare p) := by
  have ha := (A_upper hp).trans (hp.pow_hi (by norm_num))
  have hy : Y₂ p+H p ≤ 4*√(rare p) := by linarith [Y_le hp,hp.H_upper]
  rw [W₂,base_zero hp]
  apply sqrt_le_iff.mpr ⟨by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hy (A_nn hp),mul_le_mul_of_nonneg_right ha (sqrt_nonneg (rare p))]

theorem Y_concave : ConcaveOn ℝ (Icc 0 1) Y₂ := by
  let dy := fun p : ℝ => (203*(log (1-p)-log p)-306*(1-2*p)+96*X p*(1-2*p))/500
  let ddy := fun p : ℝ => (203*(-1/(1-p)-1/p)+612+96*((1-2*p)^2-2*X p))/500
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (f' := dy) (f'' := ddy) ?_ ?_ ?_ ?_
  · unfold Y₂ X; rw [H_eq]; exact Continuous.continuousOn (by fun_prop)
  · intro x hx
    rw [interior_Icc,mem_Ioo] at hx
    have ha := hasDerivAt_binEntropy hx.1.ne' hx.2.ne
    have hb := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)
    unfold Y₂ X; rw [H_eq]
    apply HasDerivAt.hasDerivWithinAt
    convert (((ha.const_mul 203).sub (hb.const_mul 306)).add
      ((hb.pow 2).const_mul 48)).div_const 500 using 1
    dsimp only [dy,X,Pi.mul_apply]; ring
  · intro x hx
    rw [interior_Icc,mem_Ioo] at hx
    have ha := (((hasDerivAt_id' x).const_sub 1).log (sub_pos.mpr hx.2).ne').sub
      ((hasDerivAt_id' x).log hx.1.ne')
    have hb := ((hasDerivAt_id' x).const_mul 2).const_sub 1
    have hc := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)
    apply HasDerivAt.hasDerivWithinAt
    convert (((ha.const_mul 203).sub (hb.const_mul 306)).add
      ((hc.const_mul 96).mul hb)).div_const 500 using 1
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


theorem Y_sum (hs : Split p d) : Y₂ (p-d)+Y₂ (p+d) ≤ 2*Y₂ p := by
  have cc := Y_concave.2
  have hh := cc (show p-d ∈ Icc (0:ℝ) 1 from hs.low)
    (show p+d ∈ Icc (0:ℝ) 1 from hs.high) (a := 1/2) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2*(p-d)+1/2*(p+d) = p by ring] at hh
  linarith

/-- Tangency at X/2, not X, pays for the change of cap at zero cost. -/
theorem info (hs : Split p d) : X p/2-d*log 2 ≤ I p d := by
  have hp := hs.valid
  rcases hp.1.eq_or_lt with h₀|h₀
  · have hd := le_antisymm (hs.2.1.trans h₀.ge) hs.1
    simp [I,J,H,h,X,← h₀,hd]
  rcases hp.2.eq_or_lt with h₁|h₁
  · have hd : d = 0 := by linarith [hs.2.2,hs.1]
    simp [I,J,H,h,X,h₁,hd]
  have h₂ := sub_pos.mpr h₁
  have ha := tangent hs.low.1 (mul_pos h₀ h₀)
  have hb := tangent hs.1 (div_pos (mul_pos h₀ h₂) (by norm_num : (0:ℝ) < 2))
  have hc := tangent hs.high.flip.1 (mul_pos h₂ h₂)
  rw [log_mul h₀.ne' h₀.ne'] at ha
  rw [log_div (mul_pos h₀ h₂).ne' (by norm_num),log_mul h₀.ne' h₂.ne'] at hb
  rw [log_mul h₂.ne' h₂.ne'] at hc
  unfold h at ha hb hc
  unfold I J H h X
  linarith only [ha,hb,hc]

theorem base_sum (hs : Split p d) (l r : ℝ) :
    base (p-d) l+base (p+d) r ≤ 2*(base p d+I p d) := by
  have he : memo (p-d) l+memo (p+d) r ≤ 2*(16*X p/25) := by
    have hx : X (p-d)+X (p+d) ≤ 2*X p := by unfold X; nlinarith [sq_nonneg d]
    linarith only [memo_le (p-d) l,memo_le (p+d) r,hx]
  have hm : 18*(16*X p/25)/500 ≤ 18*memo p d/500 + I p d := by
    unfold memo
    rcases le_total d (16*X p/25) with h|h
    · rw [min_eq_left h]
      have hl : log 2 ≤ 7/10 := by linarith [log_two_lt_d9]
      linarith only [info hs,hs.I_nn,hs.valid.X_nn,mul_le_mul_of_nonneg_left hl hs.1]
    rw [min_eq_right h]; linarith [hs.I_nn]
  unfold base
  linarith only [hm,he,Y_sum hs]
end
end Two
end AKS701.Law
