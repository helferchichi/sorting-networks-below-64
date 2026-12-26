import AKS701.FaceDefs
import AKS701.FaceInterp
import AKS701.TwoCover

/-! The support multiplier is held fixed on just one memory face. -/
namespace AKS701.Law.Two.Sharp.Cert
open Real
open AKS701.Law.Cert (v Q v_nn qp v_one v_mono v_flip good good_pos nX lineX)
open AKS701.Law.Two.Cert (Witness K R R_nn R_four A_pos cap_upper cap_valid
  unit debit higher lower F Z memL memR)
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
noncomputable section
variable {i j g u k x y : ℕ} {r : Witness} {p d : ℝ} {top : Bool}

def point (r : Witness) (p d l h : ℝ) :=
  Pt (v r.g) p (AKS701.Law.Two.Cert.T r p d+18*(l+h)-500*debit r l h) (K p d-250*debit r l h)

theorem point.mix {a b l h x y : ℝ} (h₁ : point r p d l h) (h₂ : point r p d x y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : a+b = 1) :
    point r p d (a*l+b*x) (a*h+b*y) := by
  refine ⟨h₁.1,fun u hu => ?_⟩
  have hl := mul_le_mul_of_nonneg_left (h₁.2 u hu) ha
  have hr := mul_le_mul_of_nonneg_left (h₂.2 u hu) hb
  unfold debit at hl hr ⊢
  rw [show b = 1-a by linarith] at hr ⊢
  linarith only [hl,hr]

/-- Fourth powers compare nonnegative sides after moving the correction
to A to the left. -/
theorem scaled (hi : i ≤ Q) (hc : cmp i k g u = true) :
    (unit u)^2 ≤ 16*v g*θ₃^2*A₂ (v i)*unit k := by
  have hq := qp
  have hv : valid (v i) := ⟨v_nn i,(v_mono hi).trans_eq v_one⟩
  have hr := R_nn hv.X_nn
  have he : X (v i) = (i:ℝ)*↑(Q-i:ℕ)/Q^2 := by
    rw [X,← v_flip hi,v,v,div_mul_div_comm,sq]
  simp only [cmp,decide_eq_true_eq] at hc
  have hc' : (5*(u:ℝ)^2*31250000^2+192*29144819^2*(g:ℝ)*k*((i:ℝ)*↑(Q-i:ℕ))*Q)^4 ≤
      (2000*29144819^2*(g:ℝ)*k)^4*((i:ℝ)*↑(Q-i:ℕ))^3*(Q:ℝ)^6 := by exact_mod_cast hc
  have hb : 5*(u:ℝ)^2*31250000^2+192*29144819^2*(g:ℝ)*k*((i:ℝ)*↑(Q-i:ℕ))*Q ≤
      (2000*29144819^2*(g:ℝ)*k)*(Q:ℝ)^3*R (X (v i)) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    apply hc'.trans_eq
    rw [mul_pow _ (R (X (v i))),R_four hv.X_nn,he]
    field_simp
  have hb' : A₂ (v i) = R (X (v i))-12*((i:ℝ)*↑(Q-i:ℕ)/Q^2)/125 := by
    rw [← he]; rfl
  rw [hb']
  unfold unit v θ₃ at *
  field_simp
  linarith only [hb]

theorem vertex_bound (hj : j ≤ i) (hi : i+j ≤ Q) (h₁ : good i = true)
    (h₂ : good (Q-i) = true) (hc : vertex r i j x y = true) :
    point r (v i) (v j) (Two.Cert.val x) (Two.Cert.val y) := by
  simp only [vertex,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h₀ : i ≤ Q := by omega
  have hp := good_pos h₁
  have hp' : v i < 1 := by have h := good_pos h₂; rw [v_flip h₀] at h; linarith
  apply bound_of_corner hp hp' (higher r x y hj hi)
  apply (scaled h₀ hc.2).trans
  exact mul_le_mul_of_nonneg_left (lower h₀ h₁ h₂ hc.1)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (v_nn _)) (sq_nonneg _)) (A_pos hp hp').le)

/-- The top face needs equality here, not just an enclosing interval:
a nonnegative tangent means that natural subtraction does not truncate. -/
theorem tangent_value (hi : i ≤ Q) (z : ℕ) :
    Two.Cert.val (16*nX z i) = 16*lineX z (v i)/25 := by
  have hp : valid (v i) := ⟨v_nn i,(v_mono hi).trans_eq v_one⟩
  have hx := hp.X_nn.trans (cap_upper z (v i))
  have hq := qp
  have he : (i:ℝ)*Q+(z:ℝ)^2-2*i*z = lineX z (v i)*(Q:ℝ)^2 := by
    unfold lineX v; field_simp
  have hn : 2*i*z ≤ i*Q+z^2 := by
    have hh : 2*(i:ℝ)*z ≤ (i:ℝ)*Q+(z:ℝ)^2 := by
      linarith only [he,mul_nonneg hx (sq_nonneg (Q:ℝ))]
    exact_mod_cast hh
  rw [Two.Cert.val,nX,Nat.cast_mul,Nat.cast_sub hn]
  push_cast
  rw [he]; field_simp

def side (b : Bool) : ℝ := if b then 1 else 0

theorem rim_bound (hc : rim r top i j = true) {a : ℝ} (ha : valid a) :
    Bound (v r.g) (F r a (side top)) (Z r a (side top)) (v i) (v j) := by
  simp only [rim,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hj,hi⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hc
  have hm := cap_valid ha.1 ha.2 (by omega : i-j ≤ Q) r.z
  rw [AKS701.Law.Cert.v_sub hj] at hm
  have hz : Two.Cert.val 0 = 0 := by simp [Two.Cert.val]
  have hy : Two.Cert.val (if top then 16*nX r.w (i+j) else 0) =
      side top * (16*lineX r.w (v i+v j)/25) := by
    cases top
    · simp [side,hz]
    · simp only [side,if_true,one_mul]
      rw [tangent_value hi,AKS701.Law.Cert.v_add]
  have h₃' := vertex_bound hj hi h₁ h₂ h₃
  have h₄' := vertex_bound hj hi h₁ h₂ h₄
  rw [hz,hy] at h₃'
  rw [hy] at h₄'
  obtain ⟨s,t,hs,ht,hw,he⟩ := AKS701.Law.Cert.mix_coeff hm.1 hm.2
  have h := h₃'.mix h₄' hs ht hw
  rw [he,← add_mul,hw,one_mul] at h
  exact h

end
end AKS701.Law.Two.Sharp.Cert
