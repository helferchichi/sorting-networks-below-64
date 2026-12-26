import AKS701.CertTools

/-!
# A second compression estimate, only at the sparse endpoint

We do not change the contraction or the interior certificate. At minority
densities up to 2^(-256) use 1024 r^(79/100) for the power factor and r
for the entropy correction. The constants below are terminating rationals.
-/
namespace AKS701.Law.Fusion
open Real
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
variable {p d t x g c e w : ℝ}

def R (x : ℝ) := x^((79:ℝ)/100)
def E (t : ℝ) := R (1-t)+R (1+t)
def U (t w : ℝ) := (1+t)*w + 3+t+h (1-t)+h (2*t)
def A (p : ℝ) := 1024*R (rare p)
def S (p c : ℝ) := √(A p*(rare p+c))
def best (p c : ℝ) := min (W p c) (S p c)

theorem R_nn (hx : 0 ≤ x) : 0 ≤ R x := rpow_nonneg hx _
theorem A_nn (hp : valid p) : 0 ≤ A p := mul_nonneg (by norm_num) (R_nn hp.rare_nn)
theorem R_hundred (hx : 0 ≤ x) : R x ^ 100 = x ^ 79 := by
  rw [R,← rpow_mul_natCast hx,show (79:ℝ)/100*↑(100:ℕ) = ↑(79:ℕ) by norm_num,rpow_natCast]
theorem E_nn (ht : valid t) : 0 ≤ E t :=
  add_nonneg (R_nn ht.flip.1) (R_nn (by linarith [ht.1]))

private theorem young (hx : 0 ≤ x) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hk : 79^79*21^21*g^100 ≤ 100^100*c^79*e^21) : g*R x ≤ c*x+e := by
  have h₁ : 0 ≤ 100*c*x/79 := by positivity
  have h₂ : 0 ≤ 100*e/21 := by positivity
  have hh := geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 79/100) (by norm_num : (0:ℝ) ≤ 21/100) h₁ h₂ (by norm_num)
  apply le_trans _ (hh.trans_eq (by ring :
    79/100*(100*c*x/79)+21/100*(100*e/21) = c*x+e))
  apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,R_hundred hx,mul_pow,← rpow_mul_natCast h₁,← rpow_mul_natCast h₂,
    show (79:ℝ)/100*↑(100:ℕ) = ↑(79:ℕ) by norm_num,
    show (21:ℝ)/100*↑(100:ℕ) = ↑(21:ℕ) by norm_num,rpow_natCast,rpow_natCast]
  linarith only [mul_le_mul_of_nonneg_right hk (pow_nonneg hx 79)]

theorem slope (ht : valid t) : E t * (1+t) ≤ 4*θ₀^2 := by
  have h₁ := young (g := 1.10562) (c := 1.758) (e := 0.01672) ht.flip.1
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := young (g := 1.10562) (c := 0.758) (e := 0.39578) (x := 1+t)
    (by linarith [ht.1]) (by norm_num) (by norm_num) (by norm_num)
  rw [show 4*θ₀^2 = 4*θ₀^2*1*1 by ring]
  apply Cert.product (g := 1.10562) (t := 3.9285) (by norm_num) (E_nn ht)
  · unfold E; linarith only [h₁,h₂]
  · norm_num [θ₀]

theorem start (ht : valid t) : E t * U t 176 ≤ 4*θ₀^2*177.30684 := by
  have h₁ := young (g := 195.54119) (c := 305.25350) (e := 3.16741) ht.flip.1
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := young (g := 195.54119) (c := 134.10553) (e := 69.90509) (x := 1+t)
    (by linarith [ht.1]) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := tangent ht.flip.1 (by norm_num : (0:ℝ) < 1/32)
  have h₄ := tangent (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.1) (by norm_num : (0:ℝ) < 2)
  rw [show (1:ℝ)/32 = ((2:ℝ)^5)⁻¹ by norm_num,log_inv,log_pow] at h₃
  push_cast at h₃
  have hl : 0.69314 ≤ log 2 := by linarith [log_two_gt_d9]
  have hu : log 2 ≤ 0.69315 := by linarith [log_two_lt_d9]
  rw [show 4*θ₀^2*177.30684 = 4*θ₀^2*1*177.30684 by ring]
  apply Cert.product (g := 195.54119) (t := 695.92853) (by norm_num) (E_nn ht)
  · unfold E U
    linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left hu ht.flip.1,
      mul_le_mul_of_nonneg_left hl ht.1]
  · norm_num [θ₀]

theorem linear (ht : valid t) (hw : 176 ≤ w) :
    E t * U t w ≤ 4*θ₀^2*(w+1.30684) := by
  have h₁ := mul_le_mul_of_nonneg_right (slope ht) (sub_nonneg.mpr hw)
  have h₂ := start ht
  unfold U at h₂ ⊢
  linarith only [h₁,h₂]

private theorem numerator (hs : Split p (p*t)) :
    2*p+B₀ p (p*t) ≤ p*U t (-log p) := by
  have h₁ := tangent hs.high.flip.1 (by norm_num : (0:ℝ)<1)
  rw [log_one] at h₁
  have h₂ : h (p-p*t) = (1-t)*h p+p*h (1-t) := by rw [← Cert.h_mul]; congr 1; ring
  have h₃ : h (2*(p*t)) = (2*t)*h p+p*h (2*t) := by rw [← Cert.h_mul]; congr 1; ring
  rw [Cert.h_twice] at h₃
  unfold B₀ J U
  rw [h₂,show h p = -p*log p from rfl]
  change 2*h (p*t)-2*(p*t)*log 2 = (2*t)*(-p*log p)+p*h (2*t) at h₃
  linarith only [h₁,h₃]

private theorem denominator (hp : 0 < p) (hs : Split p d) (hu : p ≤ dy 256) :
    p*(-log p+1.30684) ≤ p+H p-d*log 2 := by
  have he : p ≤ 0.00001 := hu.trans (by norm_num [dy])
  have h₁ : 0 < 1-p := by linarith
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h₁) h₁.le
  have h₃ : d*log 2 ≤ p*0.69315 :=
    mul_le_mul hs.2.1 (by linarith [log_two_lt_d9]) (log_nonneg (by norm_num)) hp.le
  unfold H h
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left he hp.le]

private theorem small_left (hp : 0 < p) (hu : p ≤ dy 256) (hs : Split p (p*t))
    (ht : valid t) :
    (A (p-p*t)+A (p+p*t))*(rare (p-p*t)+rare (p+p*t)+B₀ p (p*t)) ≤
      4*θ₀^2*A p*(rare p+H p-p*t*log 2) := by
  have he : p ≤ 1/4 := hu.trans (by norm_num [dy])
  have hv : 176 ≤ -log p := by
    have hl := log_le_log hp hu
    rw [dy,log_div one_ne_zero (by positivity),log_one,log_pow] at hl
    push_cast at hl; linarith [log_two_gt_d9]
  have hleft : rare (p-p*t) = p-p*t := min_eq_left (by linarith [hs.1])
  have hright : rare (p+p*t) = p+p*t := min_eq_left (by linarith [hs.2.1])
  have hmain : rare p = p := min_eq_left (by linarith)
  have heq : A (p-p*t)+A (p+p*t) = A p*E t := by
    unfold A E R
    rw [hleft,hright,hmain,show p-p*t = p*(1-t) by ring,show p+p*t = p*(1+t) by ring,
      mul_rpow hp.le ht.flip.1,mul_rpow hp.le (show 0 ≤ 1+t by linarith [ht.1])]
    ring
  rw [heq,hleft,hright,hmain,show p-p*t+(p+p*t) = 2*p by ring]
  have hA := A_nn hs.valid
  have h₁ := mul_le_mul_of_nonneg_left (numerator hs) (mul_nonneg hA (E_nn ht))
  have h₂ := mul_le_mul_of_nonneg_left (linear ht hv) (mul_nonneg hA hp.le)
  have h₃ := mul_le_mul_of_nonneg_left (denominator hp hs hu)
    (show 0 ≤ 4*θ₀^2*A p by positivity)
  linarith only [h₁,h₂,h₃]

private theorem left (hs : Split p d) (hu : p ≤ dy 256) :
    (A (p-d)+A (p+d))*(rare (p-d)+rare (p+d)+B₀ p d) ≤
      4*θ₀^2*A p*(rare p+H p-d*log 2) := by
  rcases hs.valid.1.eq_or_lt with hp|hp
  · have hd := le_antisymm (hs.2.1.trans hp.ge) hs.1
    subst p; subst d
    simp [rare,H,h,B₀,J]
  have ht : valid (d/p) := ⟨div_nonneg hs.1 hp.le,(div_le_one hp).mpr hs.2.1⟩
  have he : p*(d/p) = d := mul_div_cancel₀ _ hp.ne'
  have hh := small_left hp hu (by rw [he]; exact hs : Split p (p*(d/p))) ht
  rwa [he] at hh

/-- Unlike the main certificate this estimate is required only locally. -/
theorem edge (hs : Split p d) (hu : rare p ≤ dy 256) :
    (A (p-d)+A (p+d))*(rare (p-d)+rare (p+d)+B₀ p d) ≤
      4*θ₀^2*A p*(rare p+H p-d*log 2) := by
  rcases min_le_iff.mp hu with hu|hu
  · exact left hs hu
  have h₁ (x : ℝ) : rare (1-x) = rare x := by rw [rare,rare,sub_sub_cancel,min_comm]
  have h₂ (x : ℝ) : A (1-x) = A x := by rw [A,A,h₁]
  have h₃ : H (1-p) = H p := by rw [H,H,sub_sub_cancel,add_comm]
  have h₄ : B₀ (1-p) d = B₀ p d := by
    rw [B₀,J,show 1-p-d=1-(p+d) by ring,show 1-(1-p+d)=p-d by ring,B₀,J]; ring
  have hh := left (show Split (1-p) d from ⟨hs.1,hs.2.2,by linarith [hs.2.1]⟩) hu
  rw [h₄,h₃,h₁,h₂,show 1-p-d=1-(p+d) by ring,show 1-p+d=1-(p-d) by ring,
    h₁,h₁,h₂,h₂,add_comm (A (p+d)),add_comm (rare (p+d))] at hh
  exact hh

end
end AKS701.Law.Fusion
