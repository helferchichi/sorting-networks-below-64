import AKS701.FaceLaw
import AKS701.TwoTools

/-! The scalar endpoint condition at the sharper rate. -/
namespace AKS701.Law.Two.Sharp.Cert
open Real
open AKS701.Law.Cert (h_twice)
open AKS701.Law.Two.Cert (first second K)
noncomputable section
set_option maxHeartbeats 2800000
variable {p d x y a b c g e t r s l q : ℝ}

theorem product (hg : 0 < g) (ha : 0 ≤ a) (hu : g*a+b ≤ t)
    (ht : t^2 ≤ 16*g*θ₃^2*r*s) : a*b ≤ 4*θ₃^2*r*s := by
  apply le_of_mul_le_mul_left _ hg
  rcases le_total b 0 with hb|hb
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg.le ha) hb
    linarith only [h₁,ht,sq_nonneg t]
  have h₁ := pow_le_pow_left₀ (add_nonneg (mul_nonneg hg.le ha) hb) hu 2
  linarith only [h₁,ht,sq_nonneg (g*a-b)]


theorem score (h : first p d * (second p d+18*(l+r)-500*q) ≤
    4*θ₃^2*A₂ p*(K p d-250*q)) : Score p d l r q := by
  have h₂ : second p d = 500*(Y₂ (p-d)+Y₂ (p+d)+B₀ p d) := by
    unfold second Y₂ H B₀ J; rw [h_twice]; ring
  have h₃ : K p d = 500*(base p d+H p-d*log 2) := by unfold K base Y₂; ring
  rw [first,h₂,h₃] at h
  unfold Score
  linarith only [h]

theorem reflect (hh : TestAt (1-p) d) : TestAt p d := by
  have he (x : ℝ) : X (1-x) = X x := by unfold X; ring
  have hf (x : ℝ) : A₂ (1-x) = A₂ x := by rw [A₂,A₂,he]
  have hh' (x : ℝ) : H (1-x) = H x := by rw [H,H,sub_sub_cancel,add_comm]
  have hy (x : ℝ) : Y₂ (1-x) = Y₂ x := by rw [Y₂,Y₂,he,hh']
  have hb : base (1-p) d = base p d := by rw [base,base,hy,memo,memo,he]
  have h₀ : B₀ (1-p) d = B₀ p d := by
    rw [B₀,B₀,J,J,show 1-p-d=1-(p+d) by ring,show 1-(1-p+d)=p-d by ring]; ring
  intro l r hl hl' hr hr'
  have ha : 1-p-d = 1-(p+d) := by ring
  have hz : 1-p+d = 1-(p-d) := by ring
  obtain ⟨q,hq,hs⟩ := hh r l hr (by rw [ha,he]; exact hr') hl (by rw [hz,he]; exact hl')
  refine ⟨q,?_,?_⟩
  · rwa [charge,sub_sub_cancel,add_comm] at hq
  rw [Score,hb,h₀,ha,hz,hf,hf,hf,hy,hy,hh'] at hs
  unfold Score
  linarith only [hs]

theorem compression (hsmall : ∀ p d : ℝ, 0 < p → p ≤ 1/2 → Split p d → TestAt p d) :
    Test := by
  have hhalf (p d : ℝ) (hp : p ≤ 1/2) (hs : Split p d) : TestAt p d := by
    rcases hs.valid.1.eq_or_lt with hz|hz
    · have hd := le_antisymm (hs.2.1.trans hz.ge) hs.1
      subst p; subst d
      intro l r hl _ hr _
      exact ⟨0,charge_nn hs hl hr,by simp [Score,A₂,X,zero_rpow (by norm_num : (3:ℝ)/4 ≠ 0)]⟩
    exact hsmall p d hz hp hs
  intro p d hs
  rcases le_total p (1/2) with h|h
  · exact hhalf _ _ h hs
  exact reflect (hhalf _ _ (by linarith) ⟨hs.1,hs.2.2,by linarith [hs.2.1]⟩)
end
end AKS701.Law.Two.Sharp.Cert
