import AKS701.FaceTools
import AKS701.CertEdge

/-! After writing d=pt, divide the entropy terms by p. The new
power has a negative correction; edge_a retains its cancellation
between numerator and denominator. Two rational supporting lines
then handle all w = -log p ≥ 22 and t in [0,1]. -/
namespace AKS701.Law.Two.Sharp.Cert
open Real
open AKS701.Law.Two.Cert (first second K R R_nn R_mono R_mul R_four R_tangent young)
open AKS701.Law.Cert (log_at v Q h_mul h_twice)
noncomputable section
set_option maxHeartbeats 4500000
variable {p t x w : ℝ}

def D : ℝ := 0.999999
def edgeA (t : ℝ) := R (1-t)+R (1+t)
def topB (t w : ℝ) :=
  (906+500*t)*w+703*h (1-t)+203*h (1+t)+500*h (2*t)+317.041+500*t
def botK (t w : ℝ) := 703*w+397*0.99999999-500*t*0.693147181

theorem edgeA_nn (ht : valid t) : 0 ≤ edgeA t :=
  add_nonneg (R_nn ht.flip.1) (R_nn (by linarith [ht.1]))

theorem edge_slope (ht : valid t) : edgeA t * (906+500*t) ≤ 4*θ₃^2*D*703 := by
  have h₁ := young (g := 750) (c := 980) (e := 36) ht.flip.1
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := young (g := 750) (c := 480) (e := 302) (x := 1+t)
    (by linarith [ht.1]) (by norm_num) (by norm_num) (by norm_num)
  apply product (g := 750) (t := 2704) (by norm_num) (edgeA_nn ht)
  · unfold edgeA; linarith only [h₁,h₂]
  · norm_num [θ₃,D]

theorem edge_start (ht : valid t) :
    edgeA t * topB t 22 ≤ 4*θ₃^2*D*botK t 22 := by
  have h₁ := young (g := 16290) (c := 20054) (e := 921) ht.flip.1
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := young (g := 16290) (c := 10459) (e := 6492) (x := 1+t)
    (by linarith [ht.1]) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := log_at (z := 2798972525303930518504720677470) (u := 1980502000)
    (by decide +kernel) (by decide +kernel) ht.flip.1
  have h₄ := log_at (z := 18882923340999705164694890947280) (u := 71497000) (x := (1+t)/2)
    (by decide +kernel) (by decide +kernel) (by linarith [ht.1])
  have h₅ := log_at (z := 17483437078347739905442530608545) (u := 148501000)
    (by decide +kernel) (by decide +kernel) ht.1
  norm_num only [v,Q,Nat.cast_ofNat] at h₃ h₄ h₅
  have hl : 0.69314 ≤ log 2 := by linarith [log_two_gt_d9]
  have he : h (1+t) = 2*h ((1+t)/2)-(1+t)*log 2 := by
    have := h_twice ((1+t)/2); rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at this; exact this
  apply product (g := 16290) (t := 59900-660*t) (by norm_num) (edgeA_nn ht)
  · rw [edgeA,topB,he,h_twice]
    linarith only [h₁,h₂,h₃,h₄,h₅,hl,mul_le_mul_of_nonneg_right hl ht.1,ht.1,ht.2]
  · unfold botK D θ₃
    linarith only [ht.1,ht.2,mul_nonneg ht.1 ht.flip.1]

theorem edge_linear (ht : valid t) (hw : 22 ≤ w) :
    edgeA t * topB t w ≤ 4*θ₃^2*D*botK t w := by
  have h₁ := mul_le_mul_of_nonneg_right (edge_slope ht) (sub_nonneg.mpr hw)
  have h₂ := edge_start ht
  unfold topB botK at h₂ ⊢
  linarith only [h₁,h₂]

theorem edge_log (hp : 0 < p) (hp' : p ≤ 1/4294967296) : 22 ≤ -log p := by
  have h₁ := log_le_log hp hp'
  rw [show (1:ℝ)/4294967296 = (2^32:ℝ)⁻¹ by norm_num,log_inv,log_pow] at h₁
  push_cast at h₁
  linarith [log_two_gt_d9]

theorem edge_k (ht : valid t) (hp : 0 < p) (hp' : p ≤ 0.00000001) :
    p*botK t (-log p) ≤ K p (p*t) := by
  have h₁ : 0 < 1-p := by linarith
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h₁) h₁.le
  have h₃ : log 2 ≤ 0.693147181 := by linarith [log_two_lt_d9]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hp.le ht.1)
  have h₅ := mul_le_mul_of_nonneg_left hp' hp.le
  have hm := memo_nn (p := p) ⟨hp.le,by linarith⟩ (mul_nonneg hp.le ht.1)
  unfold K H X h botK
  linarith only [h₂,h₄,h₅,sq_nonneg (p*(1-p)),hm]

theorem edge_a (ht : valid t) (hp : 0 < p) (hp' : p ≤ 0.00000001) (hs : Split p (p*t)) :
    D*first p (p*t) ≤ A₂ p*edgeA t := by
  have hv := hs.valid
  have hr := R_nn hp.le
  have hlow : R (X (p-p*t)) + R (X (p+p*t)) ≤ R p*edgeA t := by
    have h₁ := R_mono hs.low.X_nn (hs.low.X_rare.trans (min_le_left _ _))
    have h₂ := R_mono hs.high.X_nn (hs.high.X_rare.trans (min_le_left _ _))
    rw [edgeA,mul_add,← R_mul hp.le ht.flip.1,← R_mul hp.le (by linarith [ht.1] : 0 ≤ 1+t),
      show p*(1-t) = p-p*t by ring,show p*(1+t) = p+p*t by ring]
    exact add_le_add h₁ h₂
  have he₁ : 1 ≤ edgeA t := by
    have hl : 1 ≤ R (1+t) := one_le_rpow (by linarith [ht.1]) (by norm_num)
    exact hl.trans (le_add_of_nonneg_left (R_nn ht.flip.1))
  have he₂ : edgeA t ≤ 2 := by
    unfold edgeA
    linarith only [R_tangent ht.flip.1,R_tangent (by linarith [ht.1] : 0 ≤ 1+t)]
  have hmin (x : ℝ) (hx : valid x) : x ≤ R x := by
    have h := rpow_le_rpow_of_exponent_ge' hx.1 hx.2 (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num : (3:ℝ)/4 ≤ 1)
    rw [rpow_one] at h; exact h
  have haf : 0.99999999*R p ≤ R (X p) := by
    rw [X,R_mul hp.le hv.flip.1,mul_comm]
    exact mul_le_mul_of_nonneg_left ((show 0.99999999 ≤ 1-p by linarith).trans
      (hmin _ hv.flip)) hr
  have hgap : 0.00000099*p ≤ R (X p)-D*R p := by
    unfold D; linarith only [haf,hmin p hv]
  have h₁ := hgap.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ 0.00000099*p).trans hgap) he₁)
  have h₂ := mul_le_mul (hv.X_rare.trans (min_le_left _ _)) he₂ (edgeA_nn ht) hp.le
  have h₃ : 1.99999996*p ≤ X (p-p*t)+X (p+p*t) := by
    unfold X; linarith only [pow_le_pow_left₀ hs.1 hs.2.1 2,mul_le_mul_of_nonneg_left hp' hp.le]
  change D*(R (X (p-p*t))-12*X (p-p*t)/125+(R (X (p+p*t))-12*X (p+p*t)/125)) ≤
    (R (X p)-12*X p/125)*edgeA t
  unfold D at h₁ ⊢
  linarith only [h₁,h₂,h₃,hlow,hp]

theorem edge_b (hp : 0 < p) (hp' : p ≤ 0.00000001) (hs : Split p (p*t))
    {l r : ℝ} (hl : l ≤ 16*X (p-p*t)/25) (hr : r ≤ 16*X (p+p*t)/25) :
    second p (p*t)+18*(l+r)-500*0 ≤ p*topB t (-log p) := by
  have h₁ := tangent hs.low.flip.1 (show (0:ℝ)<1 by norm_num)
  have h₂ := tangent hs.high.flip.1 (show (0:ℝ)<1 by norm_num)
  rw [log_one] at h₁ h₂
  have h₃ := pow_le_pow_left₀ hs.1 hs.2.1 2
  have h₄ := mul_le_mul_of_nonneg_left hp' hp.le
  have h₅ : h (p-p*t) = (1-t)*h p+p*h (1-t) := by
    rw [← h_mul]; congr 1; ring
  have h₆ : h (p+p*t) = (1+t)*h p+p*h (1+t) := by
    rw [← h_mul]; congr 1; ring
  have h₇ : h (2*(p*t)) = (2*t)*h p+p*h (2*t) := by
    rw [← h_mul]; congr 1; ring
  have h₈ := pow_le_pow_left₀ hs.low.X_nn (hs.low.X_rare.trans (min_le_left _ _)) 2
  have h₉ := pow_le_pow_left₀ hs.high.X_nn (hs.high.X_rare.trans (min_le_left _ _)) 2
  rw [second,topB,h₅,h₆,h₇,show h p = -p*log p from rfl]
  have hm : l+r ≤ 1.28*p := by
    linarith only [hl,hr,hs.low.X_rare.trans (min_le_left _ _),hs.high.X_rare.trans (min_le_left _ _)]
  unfold X at h₈ h₉ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₈,h₉,hm,hp]

theorem edge (ht : valid t) (hp : 0 < p) (hp' : p ≤ 1/4294967296) : TestAt p (p*t) := by
  have hw := edge_log hp hp'
  have hD : 0 < D := by norm_num [D]
  have hbot : 0 ≤ botK t (-log p) := by unfold botK; linarith [ht.2]
  have hsmall : p ≤ 0.00000001 := by linarith
  have hs : Split p (p*t) :=
    ⟨mul_nonneg hp.le ht.1,mul_le_of_le_one_right hp.le ht.2,
      (mul_le_of_le_one_right hp.le ht.2).trans (by linarith)⟩
  have hk := edge_k ht hp hsmall
  have ha := A_nn hs.valid
  intro l r hl hl' hr hr'
  refine ⟨0,charge_nn hs hl hr,score ?_⟩
  rw [mul_zero (250:ℝ),sub_zero]
  rcases le_total (second p (p*t)+18*(l+r)-500*0) 0 with hb|hb
  · have ha' : 0 ≤ first p (p*t) := add_nonneg (A_nn hs.low) (A_nn hs.high)
    exact (mul_nonpos_of_nonneg_of_nonpos ha' hb).trans
      (mul_nonneg (by positivity) ((mul_nonneg hp.le hbot).trans hk))
  apply le_of_mul_le_mul_left _ hD
  rw [← mul_assoc D]
  apply (mul_le_mul (edge_a ht hp hsmall hs) (edge_b hp hsmall hs hl' hr') hb
    (mul_nonneg ha (edgeA_nn ht))).trans
  have h₁ := mul_le_mul_of_nonneg_left (edge_linear ht hw) (mul_nonneg ha hp.le)
  have h₂ := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 4*θ₃^2*D*A₂ p)
  linarith only [h₁,h₂]
end
end AKS701.Law.Two.Sharp.Cert
