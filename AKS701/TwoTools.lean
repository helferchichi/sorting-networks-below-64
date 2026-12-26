import AKS701.TwoLaw
import AKS701.CertPlane
import AKS701.TwoDefs

/-! Scaling and reflection, with two child memories. -/
namespace AKS701.Law.Two.Cert
open Real
open AKS701.Law.Cert (h_mul h_twice)
noncomputable section
set_option maxHeartbeats 2800000
variable {p d x y a b c g e t r s l q : ℝ}

def R (x : ℝ) := x^((3:ℝ)/4)
def first (p d : ℝ) := A₂ (p-d) + A₂ (p+d)
def second (p d : ℝ) := 703*h (p-d)+203*h (1-(p-d))+203*h (p+d)+703*h (1-(p+d))+
  500*h (2*d)-306*(X (p-d)+X (p+d))+48*((X (p-d))^2+(X (p+d))^2)
def K (p d : ℝ) := 703*H p-306*X p+48*(X p)^2-500*d*log 2+18*memo p d

theorem R_nn (hx : 0 ≤ x) : 0 ≤ R x := rpow_nonneg hx _
theorem R_mono (hx : 0 ≤ x) (hxy : x ≤ y) : R x ≤ R y :=
  rpow_le_rpow hx hxy (by norm_num)
theorem R_mul (hx : 0 ≤ x) (hy : 0 ≤ y) : R (x*y) = R x*R y := mul_rpow hx hy
theorem R_four (hx : 0 ≤ x) : R x ^ 4 = x ^ 3 := by
  rw [R,← rpow_mul_natCast hx,show (3:ℝ)/4*↑(4:ℕ) = ↑(3:ℕ) by norm_num,rpow_natCast]

theorem R_tangent (hx : 0 ≤ x) : R x ≤ (3*x+1)/4 := by
  have hh := geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (0:ℝ) ≤ 1/4) hx zero_le_one (by norm_num)
  rw [one_rpow,mul_one] at hh
  unfold R; linarith only [hh]

/-- Exact Young inequality. It handles zero arguments as well. -/
theorem young (hx : 0 ≤ x) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hk : 27*g^4 ≤ 256*c^3*e) : g*R x ≤ c*x+e := by
  have h₁ : 0 ≤ 4*c*x/3 := by positivity
  have h₂ : 0 ≤ 4*e := by positivity
  have hh := geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (0:ℝ) ≤ 1/4) h₁ h₂ (by norm_num)
  apply le_trans _ (hh.trans_eq (by ring : 3/4*(4*c*x/3)+1/4*(4*e) = c*x+e))
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,R_four hx,mul_pow,← rpow_mul_natCast h₁,← rpow_mul_natCast h₂,
    show (3:ℝ)/4*↑(4:ℕ) = ↑(3:ℕ) by norm_num,
    show (1:ℝ)/4*↑(4:ℕ) = ↑(1:ℕ) by norm_num,rpow_natCast,rpow_natCast,pow_one]
  linarith only [mul_le_mul_of_nonneg_right hk (pow_nonneg hx 3)]

theorem product (hg : 0 < g) (ha : 0 ≤ a) (hu : g*a+b ≤ t)
    (ht : t^2 ≤ 16*g*θ₂^2*r*s) : a*b ≤ 4*θ₂^2*r*s := by
  apply le_of_mul_le_mul_left _ hg
  rcases le_total b 0 with hb|hb
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg.le ha) hb
    linarith only [h₁,ht,sq_nonneg t]
  have h₁ := pow_le_pow_left₀ (add_nonneg (mul_nonneg hg.le ha) hb) hu 2
  linarith only [h₁,ht,sq_nonneg (g*a-b)]


theorem score (h : first p d * (second p d+18*(l+r)-500*q) ≤
    4*θ₂^2*A₂ p*(K p d-250*q)) : Score p d l r q := by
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
end AKS701.Law.Two.Cert
