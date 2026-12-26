import AKS701.LawEntropy

/-! Isolate the two scalar interval tests as explicit propositions.
They are hypotheses in the transfer, never axioms. We deliberately
keep only a square-root population factor in the formal estimates. -/
namespace AKS701.Law
open Real
noncomputable section
set_option maxHeartbeats 1700000
variable {p d C η u v θ φ : ℝ}

/-- At low density this gives 8/9 as the power in the sparse
potential. The subtraction improves the middle of the interval. -/
def A₀ (p : ℝ) := (X p)^((7:ℝ)/9) - 3*X p/8
def W (p c : ℝ) := √(A₀ p*(Y p+c))
def P (p : ℝ) := (X p)^((11:ℝ)/16)*(1-X p/8)
def sqLo (p : ℝ) := p*p
def sqHi (p : ℝ) := 2*p-p*p

/-- (3) with the common power of X restored. -/
def CompressionTest (θ : ℝ) : Prop :=
  ∀ p d : ℝ, Split p d →
    (A₀ (p-d)+A₀ (p+d))*(Y (p-d)+Y (p+d)+B₀ p d) ≤
    4*θ^2*A₀ p*(Y p+H p-d*log 2)
/-- (5). -/
def OrderingTest (φ : ℝ) : Prop :=
  ∀ p : ℝ, valid p → P (sqLo p)+P (sqHi p) ≤ 2*φ*P p

theorem valid.pow_lo (hp : valid p) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) : X p ≤ (X p)^a := by
  simpa using rpow_le_rpow_of_exponent_ge' hp.X_nn hp.X_le ha hb
theorem valid.pow_hi (hp : valid p) {a : ℝ} (ha : 1/2 ≤ a) : (X p)^a ≤ √(rare p) := by
  rw [sqrt_eq_rpow]
  apply (rpow_le_rpow_of_exponent_ge' hp.X_nn hp.X_le (by norm_num) ha).trans
  exact rpow_le_rpow hp.X_nn hp.X_rare (by norm_num)

theorem valid.A_lower (hp : valid p) : X p/2 ≤ A₀ p := by
  unfold A₀
  linarith [hp.pow_lo (a := 7/9) (by norm_num) (by norm_num),hp.X_nn]
theorem valid.A_nn (hp : valid p) : 0 ≤ A₀ p :=
  (div_nonneg hp.X_nn (by norm_num)).trans hp.A_lower
theorem valid.A_upper (hp : valid p) : A₀ p ≤ (X p)^((7:ℝ)/9) :=
  sub_le_self _ (by have := hp.X_nn; positivity)
theorem valid.A_le (hp : valid p) : A₀ p ≤ 1 :=
  hp.A_upper.trans (rpow_le_one hp.X_nn hp.X_le (by norm_num))
theorem valid.W_lo (hp : valid p) : rare p ≤ 8*W p 0 := by
  have h := mul_le_mul hp.A_lower hp.Y_lower (div_nonneg hp.X_nn (by norm_num)) hp.A_nn
  have hs : X p/4 ≤ W p 0 := by
    rw [W,add_zero]
    apply le_sqrt_of_sq_le; nlinarith [sq_nonneg (X p)]
  linarith [hp.rare_X]

theorem valid.W_hi (hp : valid p) (he : 0 ≤ η) (hc : C ≤ H p+η) :
    W p C ≤ 2*√(rare p)+√η := by
  have ha : A₀ p ≤ √(rare p) := hp.A_upper.trans (hp.pow_hi (by norm_num))
  have hy : Y p+C ≤ 4*√(rare p)+η := by linarith [hp.Y_le,hp.H_upper]
  apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩ : W p C ≤ 2*√(rare p)+√η)
  have ht := mul_le_mul_of_nonneg_left hy hp.A_nn
  have h₁ := mul_le_mul_of_nonneg_right ha (sqrt_nonneg (rare p))
  have h₂ := mul_le_mul_of_nonneg_right hp.A_le he
  nlinarith [sq_sqrt he,mul_nonneg (sqrt_nonneg (rare p)) (sqrt_nonneg η)]

theorem valid.P_lo (hp : valid p) : rare p ≤ 4*P p := by
  have hh := mul_le_mul (hp.pow_lo (a := 11/16) (by norm_num) (by norm_num))
    (show 1/2 ≤ 1-X p/8 by linarith [hp.X_le]) (by norm_num) (rpow_nonneg hp.X_nn _)
  unfold P; linarith [hp.rare_X]
theorem valid.P_hi (hp : valid p) : P p ≤ √(rare p) :=
  (mul_le_of_le_one_right (rpow_nonneg hp.X_nn _) (by linarith [hp.X_nn] : 1-X p/8 ≤ 1)).trans
    (hp.pow_hi (by norm_num))
theorem valid.sqLo (hp : valid p) : valid (Law.sqLo p) :=
  ⟨mul_nonneg hp.1 hp.1,mul_le_one₀ hp.2 hp.1 hp.2⟩
theorem valid.sqHi (hp : valid p) : valid (Law.sqHi p) := by
  rw [show Law.sqHi p = 1-Law.sqLo (1-p) by unfold Law.sqHi Law.sqLo; ring]
  exact hp.flip.sqLo.flip

private theorem envelope {a b r s t w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hau : a ≤ 2)
    (he : 0 ≤ η) (hw : 0 ≤ w) (hr : r ≤ 2*w) (ht : 0 ≤ t)
    (hs : t ≤ s+2*η) (hx : a*(r+s) ≤ b*(w+s/2)) :
    a*(r+t) ≤ b*(w+t/2)+4*η := by
  rcases le_total a (b/2) with h|h
  · have h₁ := mul_le_mul_of_nonneg_left hr ha
    have h₂ := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*w+t by linarith)
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h)
  have h₂ := mul_le_mul_of_nonneg_right (show a-b/2 ≤ 2 by linarith) he
  linarith

private theorem cs_two {a b r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (√(a*r)+√(b*s))^2 ≤ (a+b)*(r+s) := by
  have he : √(a*r)*√(b*s) = √(a*s)*√(b*r) := by
    rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity)]
    congr 1; ring
  nlinarith [sq_nonneg (√(a*s)-√(b*r)),sq_sqrt (mul_nonneg ha hr),
    sq_sqrt (mul_nonneg hb hs),sq_sqrt (mul_nonneg ha hs),sq_sqrt (mul_nonneg hb hr)]

theorem contract (ht : CompressionTest θ) (hθ : 0 ≤ θ) (he : 0 ≤ η) (hs : Split p d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : C = I p d+(u+v)/2)
    (hb : C+d*log 2 ≤ H p+η) :
    W (p-d) u + W (p+d) v ≤ 2*(θ*W p C+√η) := by
  have hh := ht p d hs
  have heq : Y p+H p-d*log 2 = Y p+I p d+B₀ p d/2 := by unfold I B₀; ring
  rw [heq] at hh
  have hs' : u+v ≤ B₀ p d+2*η := by unfold B₀; unfold I at hc; linarith
  have hw := envelope (add_nonneg hs.low.A_nn hs.high.A_nn)
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg θ)) hs.valid.A_nn)
    (by linarith [hs.low.A_le,hs.high.A_le]) he (add_nonneg hs.valid.Y_nn hs.I_nn)
    (by linarith [hs.Y_sum,hs.I_nn]) (add_nonneg hu hv) hs' hh
  have hcs := cs_two hs.low.A_nn hs.high.A_nn (add_nonneg hs.low.Y_nn hu)
    (add_nonneg hs.high.Y_nn hv)
  rw [show Y (p-d)+u+(Y (p+d)+v) = Y (p-d)+Y (p+d)+(u+v) by ring] at hcs
  rw [show Y p+I p d+(u+v)/2 = Y p+C by linarith] at hw
  have hc' : 0 ≤ C := by linarith [hs.I_nn]
  have hsq : W p C ^2 = A₀ p*(Y p+C) :=
    sq_sqrt (mul_nonneg hs.valid.A_nn (add_nonneg hs.valid.Y_nn hc'))
  have hx : 0 ≤ W p C := sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  apply (hcs.trans hw).trans
  rw [show 4*θ^2*A₀ p*(Y p+C) = 4*θ^2*(A₀ p*(Y p+C)) by ring,← hsq]
  nlinarith [sq_sqrt he,mul_nonneg (mul_nonneg hθ hx) (sqrt_nonneg η)]
end
end AKS701.Law
