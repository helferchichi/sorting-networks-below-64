import AKS701.CertLog
import Mathlib.Analysis.MeanInequalities

/-! Scaling, reflection and a rational tangent for the seven-ninths
power. We only bound the product: the second factor need not be assumed
strictly positive. -/
namespace AKS701.Law.Cert
open Real
noncomputable section
set_option maxHeartbeats 2200000
variable {p d x y a b c g e t r s : ℝ}

def R (x : ℝ) := x^((7:ℝ)/9)
def first (p d : ℝ) := A₀ (p-d) + A₀ (p+d)
def second (p d : ℝ) := 65*h (p-d)+15*h (1-(p-d))+15*h (p+d)+65*h (1-(p+d))+
  50*h (2*d)-11*(X (p-d)+X (p+d))+4*((X (p-d))^2+(X (p+d))^2)
def K (p d : ℝ) := 65*H p-11*X p+4*(X p)^2-50*d*log 2
def Goal (p d : ℝ) := first p d * second p d ≤ 4*θ₀^2*A₀ p*K p d

theorem h_mul (x y : ℝ) : h (x*y) = y*h x+x*h y := negMulLog_mul x y
theorem h_twice (x : ℝ) : h (2*x) = 2*h x - 2*x*log 2 := by
  rw [h_mul]; unfold h; ring

theorem R_nn (hx : 0 ≤ x) : 0 ≤ R x := rpow_nonneg hx _
theorem R_mono (hx : 0 ≤ x) (hxy : x ≤ y) : R x ≤ R y :=
  rpow_le_rpow hx hxy (by norm_num)
theorem R_mul (hx : 0 ≤ x) (hy : 0 ≤ y) : R (x*y) = R x*R y := mul_rpow hx hy
theorem R_nine (hx : 0 ≤ x) : R x ^ 9 = x ^ 7 := by
  rw [R,← rpow_mul_natCast hx,show (7:ℝ)/9*↑(9:ℕ) = ↑(7:ℕ) by norm_num,rpow_natCast]

theorem R_tangent (hx : 0 ≤ x) : R x ≤ (7*x+2)/9 := by
  have hh := geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 7/9) (by norm_num : (0:ℝ) ≤ 2/9) hx zero_le_one (by norm_num)
  rw [one_rpow,mul_one] at hh
  unfold R; linarith only [hh]

/-- Exact Young inequality. It handles zero arguments as well. -/
theorem young (hx : 0 ≤ x) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hk : 4*7^7*g^9 ≤ 9^9*c^7*e^2) : g*R x ≤ c*x+e := by
  have h₁ : 0 ≤ 9*c*x/7 := by positivity
  have h₂ : 0 ≤ 9*e/2 := by positivity
  have hh := geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 7/9) (by norm_num : (0:ℝ) ≤ 2/9) h₁ h₂ (by norm_num)
  apply le_trans _ (hh.trans_eq (by ring : 7/9*(9*c*x/7)+2/9*(9*e/2) = c*x+e))
  apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,R_nine hx,mul_pow,← rpow_mul_natCast h₁,← rpow_mul_natCast h₂,
    show (7:ℝ)/9*↑(9:ℕ) = ↑(7:ℕ) by norm_num,
    show (2:ℝ)/9*↑(9:ℕ) = ↑(2:ℕ) by norm_num,rpow_natCast,rpow_natCast]
  linarith only [mul_le_mul_of_nonneg_right hk (pow_nonneg hx 7)]

theorem product (hg : 0 < g) (ha : 0 ≤ a) (hu : g*a+b ≤ t)
    (ht : t^2 ≤ 16*g*θ₀^2*r*s) : a*b ≤ 4*θ₀^2*r*s := by
  apply le_of_mul_le_mul_left _ hg
  rcases le_total b 0 with hb|hb
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg.le ha) hb
    linarith only [h₁,ht,sq_nonneg t]
  have h₁ := pow_le_pow_left₀ (add_nonneg (mul_nonneg hg.le ha) hb) hu 2
  linarith only [h₁,ht,sq_nonneg (g*a-b)]

theorem reflect (hh : Goal (1-p) d) : Goal p d := by
  have he (x : ℝ) : X (1-x) = X x := by unfold X; ring
  have hf (x : ℝ) : A₀ (1-x) = A₀ x := by rw [A₀,A₀,he]
  have hk : K (1-p) d = K p d := by rw [K,K,H,H,he,sub_sub_cancel]; ring
  unfold Goal first second at hh ⊢
  rw [hk,show 1-p-d = 1-(p+d) by ring,show 1-p+d = 1-(p-d) by ring,
    hf,hf,hf,he,he,sub_sub_cancel,sub_sub_cancel] at hh
  linarith only [hh]

theorem compression (hsmall : ∀ p d : ℝ, 0 < p → p ≤ 1/2 → Split p d → Goal p d) :
    CompressionTest θ₀ := by
  have hhalf (p d : ℝ) (hp : p ≤ 1/2) (hs : Split p d) : Goal p d := by
    rcases hs.valid.1.eq_or_lt with hz|hz
    · have hd := le_antisymm (hs.2.1.trans hz.ge) hs.1
      subst p; subst d
      simp [Goal,first,second,K,H,h,X]
    exact hsmall p d hz hp hs
  intro p d hs
  have hh : Goal p d := by
    rcases le_total p (1/2) with h|h
    · exact hhalf _ _ h hs
    exact reflect (hhalf _ _ (by linarith) ⟨hs.1,hs.2.2,by linarith [hs.2.1]⟩)
  have h₂ : second p d = 50*(Y (p-d)+Y (p+d)+B₀ p d) := by
    unfold second Y H B₀ J; rw [h_twice]; ring
  have h₃ : K p d = 50*(Y p+H p-d*log 2) := by unfold K Y; ring
  rw [Goal,first,h₂,h₃] at hh
  linarith only [hh]
end
end AKS701.Law.Cert
