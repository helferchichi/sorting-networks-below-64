import AKS701.CertTools
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Extend four point tests to a closed quadrilateral.
An affine upper bound T is compared with a family of concave functions
indexed by a nonnegative real u. There is no division by a rounded
value and no sampling assumption. -/
namespace AKS701.Law.Cert
open Real Set
noncomputable section
set_option maxHeartbeats 2200000
variable {p q d e a b t x y g w : ℝ} {T : ℝ → ℝ → ℝ}

def Plane (T : ℝ → ℝ → ℝ) : Prop :=
  ∀ p q d e a b : ℝ, a+b = 1 → T (a*p+b*q) (a*d+b*e) = a*T p d+b*T q e

def Bound (g : ℝ) (T : ℝ → ℝ → ℝ) (p d : ℝ) : Prop :=
  valid p ∧ ∀ u : ℝ, 0 ≤ u → u*T p d ≤ u^2*A₀ p + 4*g*θ₀^2*K p d

theorem A_pos (hp : 0 < p) (hp' : p < 1) : 0 < A₀ p :=
  (div_pos (mul_pos hp (sub_pos.mpr hp')) (by norm_num : (0:ℝ) < 2)).trans_le
    (valid.A_lower ⟨hp.le,hp'.le⟩)

theorem bound_of_corner (hp : 0 < p) (hp' : p < 1)
    (ht : T p d ≤ w) (hw : w^2 ≤ 16*g*θ₀^2*A₀ p*K p d) : Bound g T p d := by
  refine ⟨⟨hp.le,hp'.le⟩,fun u hu => ?_⟩
  apply (mul_le_mul_of_nonneg_left ht hu).trans
  apply le_of_mul_le_mul_left _ (A_pos hp hp')
  linarith only [sq_nonneg (2*u*A₀ p-w),hw]

theorem Bound.finish (hb : Bound g T p d) (hs : Split p d)
    (hp : 0 < p) (hp' : p < 1) (hg : 0 < g) (ht : g*first p d+second p d ≤ T p d) :
    Goal p d := by
  let u := g*first p d / A₀ p
  have ha := A_pos hp hp'
  have hu : 0 ≤ u :=
    div_nonneg (mul_nonneg hg.le (add_nonneg hs.low.A_nn hs.high.A_nn)) ha.le
  have hu' : u*A₀ p = g*first p d := div_mul_cancel₀ _ ha.ne'
  have hh := (mul_le_mul_of_nonneg_left ht hu).trans (hb.2 u hu)
  have h : u*second p d ≤ 4*g*θ₀^2*K p d := by
    linarith only [hh,congrArg (fun z => u*z) hu']
  unfold Goal
  apply le_of_mul_le_mul_left _ hg
  linarith only [mul_le_mul_of_nonneg_right h ha.le,congrArg (fun z => z*second p d) hu']

theorem corrected_mono (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    R x-3*x/8 ≤ R y-3*y/8 := by
  rcases (hx.trans hxy).eq_or_lt with he|hpos
  · rw [show x = y by linarith]
  have hl := R_tangent (div_nonneg hx hpos.le)
  have ht := mul_le_mul_of_nonneg_left hl (R_nn hpos.le)
  rw [← R_mul hpos.le (div_nonneg hx hpos.le),mul_div_cancel₀ _ hpos.ne'] at ht
  have hr : y ≤ R y := by
    have h := rpow_le_rpow_of_exponent_ge' hpos.le hy (by norm_num : (0:ℝ) ≤ 7/9)
      (by norm_num : (7:ℝ)/9 ≤ 1)
    rw [rpow_one] at h; exact h
  have h₁ := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr ((div_le_one hpos).mpr hxy))
  rw [mul_sub y,mul_one,mul_div_cancel₀ _ hpos.ne'] at h₁
  linarith only [h₁,ht,hxy]

theorem concave_A (hp : valid p) (hq : valid q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : a+b = 1) : a*A₀ p+b*A₀ q ≤ A₀ (a*p+b*q) := by
  have hc := (concaveOn_rpow (by norm_num : (0:ℝ) ≤ 7/9) (by norm_num)).2
    (show X p ∈ Ici (0:ℝ) from hp.X_nn) (show X q ∈ Ici (0:ℝ) from hq.X_nn) ha hb hw
  simp only [smul_eq_mul] at hc
  have hv : valid (a*p+b*q) :=
    ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
      (add_le_add (mul_le_of_le_one_right ha hp.2) (mul_le_of_le_one_right hb hq.2)).trans_eq hw⟩
  have he : X (a*p+b*q) = a*X p+b*X q+a*b*(p-q)^2 := by
    rw [show b = 1-a by linarith]; unfold X; ring
  have hm := corrected_mono (add_nonneg (mul_nonneg ha hp.X_nn) (mul_nonneg hb hq.X_nn))
    (by rw [he]; exact le_add_of_nonneg_right (by positivity) :
      a*X p+b*X q ≤ X (a*p+b*q)) hv.X_le
  unfold R at hm; unfold A₀
  linarith only [hc,hm]

theorem concave_K (hp : valid p) (hq : valid q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : a+b = 1) : a*K p d+b*K q e ≤ K (a*p+b*q) (a*d+b*e) := by
  have hc : ConcaveOn ℝ (Icc 0 1) H := by rw [H_eq]; exact strictConcave_binEntropy.concaveOn
  have hp' : p ∈ Icc (0:ℝ) 1 := hp
  have hq' : q ∈ Icc (0:ℝ) 1 := hq
  have h₁ := hc.2 hp' hq' ha hb hw
  have h₂ := Y_concave.2 hp' hq' ha hb hw
  simp only [smul_eq_mul,Y] at h₁ h₂
  unfold K; linarith only [h₁,h₂]

theorem Bound.mix (h₁ : Bound g T p d) (h₂ : Bound g T q e)
    (hg : 0 ≤ g) (hT : Plane T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : a+b = 1) :
    Bound g T (a*p+b*q) (a*d+b*e) := by
  constructor
  · exact ⟨add_nonneg (mul_nonneg ha h₁.1.1) (mul_nonneg hb h₂.1.1),
      (add_le_add (mul_le_of_le_one_right ha h₁.1.2)
        (mul_le_of_le_one_right hb h₂.1.2)).trans_eq hw⟩
  intro u hu
  rw [hT _ _ _ _ _ _ hw]
  have h₃ := mul_le_mul_of_nonneg_left (concave_A h₁.1 h₂.1 ha hb hw) (sq_nonneg u)
  have h₄ := mul_le_mul_of_nonneg_left (concave_K (d := d) (e := e) h₁.1 h₂.1 ha hb hw)
    (show 0 ≤ 4*g*θ₀^2 by positivity)
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left (h₁.2 u hu) ha,
    mul_le_mul_of_nonneg_left (h₂.2 u hu) hb]

theorem mix_coeff (h₁ : x ≤ t) (h₂ : t ≤ y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧ a*x+b*y = t := by
  rcases (h₁.trans h₂).eq_or_lt with h|h
  · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by linarith⟩
  have hl := sub_pos.mpr h
  refine ⟨(y-t)/(y-x),(t-x)/(y-x),div_nonneg (sub_nonneg.mpr h₂) hl.le,
    div_nonneg (sub_nonneg.mpr h₁) hl.le,?_,?_⟩
  · rw [← add_div,div_eq_iff hl.ne']; ring
  · field_simp; ring

theorem Bound.slice (h₁ : Bound g T p (p*x)) (h₂ : Bound g T p (p*y))
    (hg : 0 ≤ g) (hT : Plane T) (hl : x ≤ t) (hu : t ≤ y) : Bound g T p (p*t) := by
  obtain ⟨a,b,ha,hb,hw,he⟩ := mix_coeff hl hu
  have hh := h₁.mix h₂ hg hT ha hb hw
  rw [show a*p+b*p = p by rw [← add_mul,hw,one_mul],
    show a*(p*x)+b*(p*y) = p*t by rw [← he]; ring] at hh
  exact hh

theorem Bound.box (h₁ : Bound g T p (p*x)) (h₂ : Bound g T p (p*y))
    (h₃ : Bound g T q (q*x)) (h₄ : Bound g T q (q*y))
    (hg : 0 ≤ g) (hT : Plane T) (hl : x ≤ t) (hu : t ≤ y) (hp : p ≤ w) (hq : w ≤ q) :
    Bound g T w (w*t) := by
  obtain ⟨a,b,ha,hb,hw,he⟩ := mix_coeff hp hq
  have hh := (h₁.slice h₂ hg hT hl hu).mix (h₃.slice h₄ hg hT hl hu) hg hT ha hb hw
  rw [show a*(p*t)+b*(q*t) = w*t by rw [← he]; ring,he] at hh
  exact hh
end
end AKS701.Law.Cert
