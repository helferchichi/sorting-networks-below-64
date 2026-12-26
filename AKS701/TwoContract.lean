import AKS701.TwoLaw

/-! The zero-cost end of the affine estimate uses base_sum; the other end
uses the certified test with the children's clipped spreads. -/
namespace AKS701.Law.Two
open Real
noncomputable section
set_option maxHeartbeats 2700000
variable {p d C η u v l r : ℝ}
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


theorem contract (ht : Test) (he : 0 ≤ η) (hs : Split p d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hc : C = I p d+(u+v)/2)
    (hb : C+charge p d l r/2+d*log 2 ≤ H p+η) :
    W₂ (p-d) u l + W₂ (p+d) v r ≤ 2*(θ₂*W₂ p C d+√η) := by
  have hθ : 0 ≤ θ₂ := by norm_num [θ₂]
  obtain ⟨q,hq,hh⟩ := ht p d hs _ _ (memo_nn hs.low hl) (memo_le _ _)
    (memo_nn hs.high hr) (memo_le _ _)
  have hq' : q ≤ charge p d l r := hq.trans (add_le_add
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (price_nn hs.valid.flip.1 hs.1))
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (price_nn hs.valid.1 hs.1)))
  have h₁ : base p d+H p-d*log 2-q/2 = base p d+I p d+(B₀ p d-q)/2 := by
    unfold I B₀; ring
  have h₂ : Y₂ (p-d)+Y₂ (p+d)+18*(memo (p-d) l+memo (p+d) r)/500+B₀ p d-q =
      base (p-d) l+base (p+d) r+(B₀ p d-q) := by unfold base; ring
  rw [Score,h₁,h₂] at hh
  have hs' : u+v ≤ B₀ p d-q+2*η := by unfold B₀; unfold I at hc; linarith only [hb,hc,hq']
  have hw := envelope (add_nonneg (A_nn hs.low) (A_nn hs.high))
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg θ₂)) (A_nn hs.valid))
    (by linarith [A_le hs.low,A_le hs.high]) he
    (add_nonneg (base_nn hs.valid hs.1) hs.I_nn)
    (base_sum hs l r) (add_nonneg hu hv) hs' hh
  have hcs := cs_two (A_nn hs.low) (A_nn hs.high) (add_nonneg (base_nn hs.low hl) hu)
    (add_nonneg (base_nn hs.high hr) hv)
  rw [show base (p-d) l+u+(base (p+d) r+v) = base (p-d) l+base (p+d) r+(u+v) by ring] at hcs
  rw [show base p d+I p d+(u+v)/2 = base p d+C by linarith] at hw
  have hc' : 0 ≤ C := by linarith [hs.I_nn]
  have hsq : W₂ p C d ^2 = A₂ p*(base p d+C) :=
    sq_sqrt (mul_nonneg (A_nn hs.valid) (add_nonneg (base_nn hs.valid hs.1) hc'))
  have hx : 0 ≤ W₂ p C d := sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  apply (hcs.trans hw).trans
  rw [show 4*θ₂^2*A₂ p*(base p d+C) = 4*θ₂^2*(A₂ p*(base p d+C)) by ring,← hsq]
  nlinarith only [sq_sqrt he,mul_nonneg (mul_nonneg hθ hx) (sqrt_nonneg η)]

theorem W_noise (hp : valid p) (he : 0 ≤ η)
    (hc : C+18*memo p d/500 ≤ H p+η) :
    W₂ p C d ≤ W₂ p (H p) 0+√η := by
  have hH := hp.rare_nn.trans (hp.rare_X.trans hp.H_lower)
  have hh : W₂ p (H p) 0 ^2 = A₂ p*(Y₂ p+H p) := by
    rw [W₂,base_zero hp,sq_sqrt (mul_nonneg (A_nn hp) (add_nonneg (Y_nn hp) hH))]
  have hw : 0 ≤ W₂ p (H p) 0 := sqrt_nonneg _
  have hb : base p d+C ≤ Y₂ p+H p+η := by unfold base; linarith
  apply sqrt_le_iff.mpr ⟨by positivity,?_⟩
  nlinarith only [hh,mul_le_mul_of_nonneg_left hb (A_nn hp),
    mul_le_mul_of_nonneg_right (A_le hp) he,sq_sqrt he,mul_nonneg hw (sqrt_nonneg η)]
end
end AKS701.Law.Two
