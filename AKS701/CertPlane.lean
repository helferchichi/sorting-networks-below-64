import AKS701.CertInterp

/-! A plane upper-bounding g*first+second. The arguments at which it
is evaluated and the two tangent centers are fixed-point numbers.
Truncating a natural subtraction can only enlarge these upper bounds. -/
namespace AKS701.Law.Cert
open Real
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000

noncomputable section
def lineH (z : ℕ) (x : ℝ) := x*v (hi z)+v z-x
def lineX (z : ℕ) (x : ℝ) := x+(v z)^2-2*x*v z
def lineR (z c e : ℕ) (x : ℝ) := v e+v c*lineX z x
def lineB (z : ℕ) (x : ℝ) :=
  x*(1+4*(v z)^3)+4*(v z)^3-(6*x*(v z)^2+3*(v z)^4)
def T (r : Witness) (p d : ℝ) :=
  lineR r.z r.c r.e (p-d)+lineR r.w r.f r.l (p+d)+
  (65*lineH r.z (p-d)+15*lineH (Q-r.z) (1-(p-d))+
   15*lineH r.w (p+d)+65*lineH (Q-r.w) (1-(p+d))+50*lineH (r.w-r.z) (2*d))+
  4*(lineB r.z (p-d)+lineB r.w (p+d))

variable {z c e g i j : ℕ} {p d x : ℝ} {r : Witness}

theorem beta_upper (h : slopeOK c e g = true) :
    4*7^7*(v g)^9 ≤ 9^9*(v c+15+3*v g/8)^7*(v e)^2 := by
  simp only [slopeOK,decide_eq_true_eq] at h
  have h' : 4*7^7*8^7*(g:ℝ)^9 ≤ 9^9*(8*(c:ℝ)+120*Q+3*g)^7*(e:ℝ)^2 :=
    by exact_mod_cast h
  have hq := qp
  have he : v c+15+3*v g/8 = (8*(c:ℝ)+120*Q+3*g)/(8*Q) := by
    unfold v; field_simp; ring
  rw [he]
  unfold v
  field_simp
  linarith only [h']

theorem lineH_upper (hg : good z = true) (hx : 0 ≤ x) : h x ≤ lineH z x := by
  have h₁ := tangent hx (good_pos hg)
  have h₂ := mul_le_mul_of_nonneg_left (log_bounds hg).2 hx
  unfold lineH; linarith only [h₁,h₂]

theorem lineR_upper (z : ℕ) (h : slopeOK c e g = true) (hx : valid x) :
    v g*A₀ x - 15*X x ≤ lineR z c e x := by
  have hc := v_nn c
  have hg := v_nn g
  have h₁ := young hx.X_nn (by positivity : 0 ≤ v c+15+3*v g/8) (v_nn e) (beta_upper h)
  have h₂ : X x ≤ lineX z x := by unfold X lineX; linarith only [sq_nonneg (x-v z)]
  unfold lineR
  change v g*(R (X x)-3*X x/8) - 15*X x ≤ _
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hc]

/-- X + X² has an affine upper tangent on the entire interval.
Its difference from that tangent is factored, including at 0 and 1. -/
theorem lineB_upper (hz : z ≤ Q) (hx : valid x) :
    X x + (X x)^2 ≤ lineB z x := by
  have hv : valid (v z) := ⟨v_nn _,(v_mono hz).trans_eq v_one⟩
  have hh : 0 ≤ X x + x*(1-v z) + v z*(1-x) + 3*X (v z) :=
    add_nonneg (add_nonneg (add_nonneg hx.X_nn (mul_nonneg hx.1 hv.flip.1))
      (mul_nonneg hv.1 hx.flip.1)) (mul_nonneg (by norm_num) hv.X_nn)
  have hm := mul_nonneg (sq_nonneg (x-v z)) hh
  unfold X at hm
  unfold lineB X; linarith only [hm]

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

theorem clamp (i j : ℕ) : (i:ℝ)-j ≤ ↑(i-j:ℕ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega : i ≤ i-j+j)

theorem at_H (z i : ℕ) : lineH z (v i)*(Q:ℝ)^2 ≤ nH z i := by
  have hq := qp
  apply le_trans _ (clamp _ _)
  unfold lineH v; push_cast; field_simp
  apply le_of_eq; ring

theorem at_X (z i : ℕ) : lineX z (v i)*(Q:ℝ)^2 ≤ nX z i := by
  have hq := qp
  apply le_trans _ (clamp _ _)
  unfold lineX v; push_cast; field_simp
  apply le_of_eq; ring

theorem at_R (z c e i : ℕ) : lineR z c e (v i)*(Q:ℝ)^3 ≤ nR z c e i := by
  have hq := qp
  have h := mul_le_mul_of_nonneg_left (at_X z i) (v_nn c)
  have h' := mul_le_mul_of_nonneg_left h hq.le
  unfold lineR nR
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,v_val e,v_val c]
  linarith only [h']

theorem at_B (z i : ℕ) : lineB z (v i)*(Q:ℝ)^4 ≤ nB z i := by
  have hq := qp
  apply le_trans _ (clamp _ _)
  unfold lineB v; push_cast; field_simp
  apply le_of_eq; ring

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
end
end AKS701.Law.Cert
