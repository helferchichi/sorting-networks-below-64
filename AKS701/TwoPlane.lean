import AKS701.TwoInterp

/-! The upper tangent for g*first + second before memory adjustments.
All logarithm estimates are inherited from CertLog. -/
namespace AKS701.Law.Two.Cert
open Real
open AKS701.Law.Cert (v Q v_nn qp nH nR nB lineH lineR lineX lineB
  lineH_upper lineB_upper Plane at_H at_R at_B v_sub v_add v_flip)
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
noncomputable section
def T (r : Witness) (p d : ℝ) :=
  lineR r.z r.c r.e (p-d)+lineR r.w r.f r.l (p+d)+
  (703*lineH r.z (p-d)+203*lineH (Q-r.z) (1-(p-d))+
   203*lineH r.w (p+d)+703*lineH (Q-r.w) (1-(p+d))+500*lineH (r.w-r.z) (2*d))+
  48*(lineB r.z (p-d)+lineB r.w (p+d))

variable {z c e g i j : ℕ} {p d x : ℝ} {r : Witness}


theorem beta_upper (h : slopeOK c e g = true) :
    27*(v g)^4 ≤ 256*(v c+354+12*v g/125)^3*v e := by
  simp only [slopeOK,decide_eq_true_eq] at h
  have h' : 27*125^3*(g:ℝ)^4 ≤ 256*(125*(c:ℝ)+44250*Q+12*g)^3*(e:ℝ) :=
    by exact_mod_cast h
  have hq := qp
  have he : v c+354+12*v g/125 = (125*(c:ℝ)+44250*Q+12*g)/(125*Q) := by
    unfold v; field_simp; ring
  rw [he]
  unfold v
  field_simp
  linarith only [h']

theorem cap_upper (z : ℕ) (x : ℝ) : X x ≤ lineX z x := by
  unfold X lineX; linarith only [sq_nonneg (x-v z)]

theorem lineR_upper (z : ℕ) (h : slopeOK c e g = true) (hx : valid x) :
    v g*A₂ x - 354*X x ≤ lineR z c e x := by
  have hc := v_nn c
  have hg := v_nn g
  have h₁ := young hx.X_nn (by positivity : 0 ≤ v c+354+12*v g/125) (v_nn e) (beta_upper h)
  unfold lineR
  change v g*(R (X x)-12*X x/125) - 354*X x ≤ _
  linarith only [h₁,mul_le_mul_of_nonneg_left (cap_upper z x) hc]

theorem ok_g (hr : ok r = true) : 0 < v r.g := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hr
  exact div_pos (by exact_mod_cast hr.2) qp

theorem upper (hr : ok r = true) (hs : Split p d) :
    v r.g*first p d + second p d ≤ T r p d := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,hz⟩,hw⟩,hc⟩,hf⟩,_⟩ := hr
  unfold T first second
  linarith only [lineR_upper r.z hc hs.low,lineR_upper r.w hf hs.high,
    lineB_upper hz hs.low,lineB_upper hw hs.high,
    lineH_upper h₁ hs.low.1,lineH_upper h₂ hs.low.flip.1,
    lineH_upper h₃ hs.high.1,lineH_upper h₄ hs.high.flip.1,
    lineH_upper h₅ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs.1)]

theorem affine (r : Witness) : Plane (T r) := by
  intro p q d e a b hab
  rw [show b = 1-a by linarith]
  unfold T lineR lineX lineH lineB; ring


theorem at_T (r : Witness) (hj : j ≤ i) (hi : i+j ≤ Q) :
    T r (v i) (v j) ≤ (nT r i j:ℝ)/Q^4 := by
  have hq := qp
  have hq2 := sq_nonneg (Q:ℝ)
  have h₁ := at_H r.z (i-j)
  have h₂ := at_H (Q-r.z) (Q-(i-j))
  have h₃ := at_H r.w (i+j)
  have h₄ := at_H (Q-r.w) (Q-(i+j))
  have h₅ := at_H (r.w-r.z) (2*j)
  rw [le_div_iff₀ (by positivity)]
  unfold T nT
  rw [← v_sub hj,← v_add i j,← v_flip (by omega : i-j ≤ Q),← v_flip hi,
    show 2*v j = v (2*j) by rw [two_mul,two_mul,← v_add]]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [at_B r.z (i-j),at_B r.w (i+j),
    mul_le_mul_of_nonneg_left (at_R r.z r.c r.e (i-j)) hq.le,
    mul_le_mul_of_nonneg_left (at_R r.w r.f r.l (i+j)) hq.le,
    mul_le_mul_of_nonneg_left h₁ hq2,mul_le_mul_of_nonneg_left h₂ hq2,
    mul_le_mul_of_nonneg_left h₃ hq2,mul_le_mul_of_nonneg_left h₄ hq2,
    mul_le_mul_of_nonneg_left h₅ hq2]


def debit (r : Witness) (l h : ℝ) := v r.left*l+v r.right*h
def point (r : Witness) (p d l h : ℝ) :=
  Pt (v r.g) p (T r p d+18*(l+h)-500*debit r l h) (K p d-250*debit r l h)

theorem point.mix {a b l h x y : ℝ} (h₁ : point r p d l h) (h₂ : point r p d x y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : a+b = 1) :
    point r p d (a*l+b*x) (a*h+b*y) := by
  refine ⟨h₁.1,fun u hu => ?_⟩
  have hl := mul_le_mul_of_nonneg_left (h₁.2 u hu) ha
  have hr := mul_le_mul_of_nonneg_left (h₂.2 u hu) hb
  unfold debit at hl hr ⊢
  rw [show b = 1-a by linarith] at hr ⊢
  linarith only [hl,hr]

theorem rectangle {l h x y : ℝ} (h₀ : point r p d 0 0) (h₁ : point r p d x 0)
    (h₂ : point r p d 0 y) (h₃ : point r p d x y)
    (hl : 0 ≤ l) (hl' : l ≤ x) (hh : 0 ≤ h) (hh' : h ≤ y) : point r p d l h := by
  obtain ⟨a,b,ha,hb,hw,he⟩ := AKS701.Law.Cert.mix_coeff hl hl'
  obtain ⟨c,f,hc,hf,hw',he'⟩ := AKS701.Law.Cert.mix_coeff hh hh'
  have ht := (h₀.mix h₁ ha hb hw).mix (h₂.mix h₃ ha hb hw) hc hf hw'
  rwa [he,show a*0+b*0=0 by ring,show a*y+b*y=y by rw [← add_mul,hw,one_mul],
    he',← add_mul,hw',one_mul] at ht

/- Affine extensions. The two multipliers range over [0,1]. -/
def memL (r : Witness) (a p d : ℝ) := a*(16*lineX r.z (p-d)/25)
def memR (r : Witness) (b p d : ℝ) := b*(16*lineX r.w (p+d)/25)
def Z (r : Witness) (a b p d : ℝ) := debit r (memL r a p d) (memR r b p d)
def F (r : Witness) (a b p d : ℝ) :=
  T r p d+18*(memL r a p d+memR r b p d)-500*Z r a b p d

theorem affineZ (r : Witness) (x y : ℝ) : Plane (Z r x y) := by
  intro p q d e a b hab
  rw [show b = 1-a by linarith]
  unfold Z debit memL memR lineX; ring
theorem affineF (r : Witness) (x y : ℝ) : Plane (F r x y) := by
  intro p q d e a b hab
  unfold F
  rw [affine r p q d e a b hab,affineZ r x y p q d e a b hab,
    show b = 1-a by linarith]
  unfold memL memR lineX; ring

end
end AKS701.Law.Two.Cert
