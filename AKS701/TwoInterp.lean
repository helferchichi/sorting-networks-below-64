import AKS701.TwoTools

/-! A single concave comparison, with two affine corrections. -/
namespace AKS701.Law.Two.Cert
open Real Set
open AKS701.Law.Cert (Plane mix_coeff)
noncomputable section
set_option maxHeartbeats 2600000
variable {p q d e a b t x y g w l r k : ℝ} {T Z : ℝ → ℝ → ℝ}

def Pt (g p w k : ℝ) : Prop :=
  valid p ∧ ∀ u : ℝ, 0 ≤ u → u*w ≤ u^2*A₂ p + 4*g*θ₂^2*k
def Bound (g : ℝ) (T Z : ℝ → ℝ → ℝ) (p d : ℝ) : Prop :=
  Pt g p (T p d) (K p d-250*Z p d)

theorem A_pos (hp : 0 < p) (hp' : p < 1) : 0 < A₂ p :=
  (div_pos (mul_pos hp (sub_pos.mpr hp')) (by norm_num : (0:ℝ) < 2)).trans_le
    (A_lower ⟨hp.le,hp'.le⟩)

theorem bound_of_corner (hp : 0 < p) (hp' : p < 1)
    (ht : t ≤ w) (hw : w^2 ≤ 16*g*θ₂^2*A₂ p*k) : Pt g p t k := by
  refine ⟨⟨hp.le,hp'.le⟩,fun u hu => ?_⟩
  apply (mul_le_mul_of_nonneg_left ht hu).trans
  apply le_of_mul_le_mul_left _ (A_pos hp hp')
  linarith only [sq_nonneg (2*u*A₂ p-w),hw]

theorem finish (hb : Pt g p t (K p d-250*q)) (hs : Split p d)
    (hp : 0 < p) (hp' : p < 1) (hg : 0 < g)
    (ht : g*first p d + second p d+18*(l+r)-500*q ≤ t) :
    Score p d l r q := by
  let u := g*first p d / A₂ p
  have ha := A_pos hp hp'
  have hu : 0 ≤ u :=
    div_nonneg (mul_nonneg hg.le (add_nonneg (A_nn hs.low) (A_nn hs.high))) ha.le
  have hu' : u*A₂ p = g*first p d := div_mul_cancel₀ _ ha.ne'
  have hh := (mul_le_mul_of_nonneg_left ht hu).trans (hb.2 u hu)
  have h : u*(second p d+18*(l+r)-500*q) ≤ 4*g*θ₂^2*(K p d-250*q) := by
    linarith only [hh,congrArg (fun z => u*z) hu']
  apply score
  apply le_of_mul_le_mul_left _ hg
  linarith only [mul_le_mul_of_nonneg_right h ha.le,
    congrArg (fun z => z*(second p d+18*(l+r)-500*q)) hu']

theorem corrected_mono (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    R x-12*x/125 ≤ R y-12*y/125 := by
  rcases (hx.trans hxy).eq_or_lt with he|hpos
  · rw [show x = y by linarith]
  have hl := R_tangent (div_nonneg hx hpos.le)
  have ht := mul_le_mul_of_nonneg_left hl (R_nn hpos.le)
  rw [← R_mul hpos.le (div_nonneg hx hpos.le),mul_div_cancel₀ _ hpos.ne'] at ht
  have hr : y ≤ R y := by
    have h := rpow_le_rpow_of_exponent_ge' hpos.le hy (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num : (3:ℝ)/4 ≤ 1)
    rw [rpow_one] at h; exact h
  have h₁ := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr ((div_le_one hpos).mpr hxy))
  rw [mul_sub y,mul_one,mul_div_cancel₀ _ hpos.ne'] at h₁
  linarith only [h₁,ht,hxy]

theorem concave_A (hp : valid p) (hq : valid q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : a+b = 1) : a*A₂ p+b*A₂ q ≤ A₂ (a*p+b*q) := by
  have hc := (concaveOn_rpow (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).2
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
  unfold R at hm; unfold A₂
  linarith only [hc,hm]


theorem concave_K (hp : valid p) (hq : valid q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : a+b = 1) : a*K p d+b*K q e ≤ K (a*p+b*q) (a*d+b*e) := by
  have hc : ConcaveOn ℝ (Icc 0 1) H := by rw [H_eq]; exact strictConcave_binEntropy.concaveOn
  have hp' : p ∈ Icc (0:ℝ) 1 := hp
  have hq' : q ∈ Icc (0:ℝ) 1 := hq
  have h₁ := hc.2 hp' hq' ha hb hw
  have h₂ := Two.Y_concave.2 hp' hq' ha hb hw
  simp only [smul_eq_mul,Y₂] at h₁ h₂
  have hm : a*memo p d+b*memo q e ≤ memo (a*p+b*q) (a*d+b*e) := by
    apply le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb))
    have he : X (a*p+b*q) = a*X p+b*X q+a*b*(p-q)^2 := by
      rw [show b = 1-a by linarith]; unfold X; ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (min_le_right d (16*X p/25)) ha,
      mul_le_mul_of_nonneg_left (min_le_right e (16*X q/25)) hb,
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p-q))]
  unfold K; linarith only [h₁,h₂,hm]

theorem Bound.mix (h₁ : Bound g T Z p d) (h₂ : Bound g T Z q e)
    (hg : 0 ≤ g) (hT : Plane T) (hZ : Plane Z) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : a+b = 1) :
    Bound g T Z (a*p+b*q) (a*d+b*e) := by
  unfold Bound Pt at *
  constructor
  · exact ⟨add_nonneg (mul_nonneg ha h₁.1.1) (mul_nonneg hb h₂.1.1),
      (add_le_add (mul_le_of_le_one_right ha h₁.1.2)
        (mul_le_of_le_one_right hb h₂.1.2)).trans_eq hw⟩
  intro u hu
  rw [hT _ _ _ _ _ _ hw,hZ _ _ _ _ _ _ hw]
  have h₃ := mul_le_mul_of_nonneg_left (concave_A h₁.1 h₂.1 ha hb hw) (sq_nonneg u)
  have h₄ := mul_le_mul_of_nonneg_left (concave_K (d := d) (e := e) h₁.1 h₂.1 ha hb hw)
    (show 0 ≤ 4*g*θ₂^2 by positivity)
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left (h₁.2 u hu) ha,
    mul_le_mul_of_nonneg_left (h₂.2 u hu) hb]

theorem Bound.slice (h₁ : Bound g T Z p (p*x)) (h₂ : Bound g T Z p (p*y))
    (hg : 0 ≤ g) (hT : Plane T) (hZ : Plane Z) (hl : x ≤ t) (hu : t ≤ y) : Bound g T Z p (p*t) := by
  obtain ⟨a,b,ha,hb,hw,he⟩ := mix_coeff hl hu
  have hh := h₁.mix h₂ hg hT hZ ha hb hw
  rw [show a*p+b*p = p by rw [← add_mul,hw,one_mul],
    show a*(p*x)+b*(p*y) = p*t by rw [← he]; ring] at hh
  exact hh

theorem Bound.box (h₁ : Bound g T Z p (p*x)) (h₂ : Bound g T Z p (p*y))
    (h₃ : Bound g T Z q (q*x)) (h₄ : Bound g T Z q (q*y))
    (hg : 0 ≤ g) (hT : Plane T) (hZ : Plane Z) (hl : x ≤ t) (hu : t ≤ y) (hp : p ≤ w) (hq : w ≤ q) :
    Bound g T Z w (w*t) := by
  obtain ⟨a,b,ha,hb,hw,he⟩ := mix_coeff hp hq
  have hh := (h₁.slice h₂ hg hT hZ hl hu).mix (h₃.slice h₄ hg hT hZ hl hu) hg hT hZ ha hb hw
  rw [show a*(p*t)+b*(q*t) = w*t by rw [← he]; ring,he] at hh
  exact hh
end
end AKS701.Law.Two.Cert
