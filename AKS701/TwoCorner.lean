import AKS701.TwoPlane
import AKS701.CertCorner

/-! The score is affine in each child memory at fixed density and spread.
The only subtraction used for a lower bound is guarded before it occurs. -/
namespace AKS701.Law.Two.Cert
open Real
open AKS701.Law.Cert (v Q v_nn qp v_val v_U v_one v_flip v_mono
  U lo nX good good_pos lower_H clamp at_X lineX)
set_option maxHeartbeats 4600000
set_option maxRecDepth 9000
noncomputable section
variable {i j g u k x y : ℕ} {r : Witness}

def val (x : ℕ) := (x:ℝ)/(25*Q^2)
def unit (x : ℕ) := (x:ℝ)/(25*Q^4)

theorem at_K (hi : i ≤ Q) (h₁ : good i = true) (h₂ : good (Q-i) = true) (j : ℕ) :
    unit (posK i j)-unit (negK i j) ≤ K (v i) (v j) := by
  have hq := qp
  have hq2 := sq_nonneg (Q:ℝ)
  have h₃ := lower_H h₂
  rw [v_flip hi] at h₃
  have h₄ := mul_le_mul_of_nonneg_left v_U (v_nn j)
  have h₅ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ (Q:ℝ)^4 by positivity)
  unfold unit
  rw [← sub_div,div_le_iff₀ (by positivity)]
  unfold posK negK K H
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_min]
  have he : (Q:ℝ)-i = (1-v i)*Q := by rw [sub_mul,one_mul,← v_val]
  have he' : (i:ℝ)*↑(Q-i:ℕ) = X (v i)*Q^2 := by
    rw [Nat.cast_sub hi,he,v_val i]; unfold X; ring
  have hm : min (25*(j:ℝ)*Q) (16*((i:ℝ)*↑(Q-i:ℕ))) =
      25*(Q:ℝ)^2 * memo (v i) (v j) := by
    rw [memo,mul_min_of_nonneg _ _ (by positivity),he',v_val j]
    congr 1 <;> ring
  rw [hm,mul_assoc (306:ℝ) (i:ℝ),he',v_val j,v_val U]
  linarith only [mul_le_mul_of_nonneg_right (lower_H h₁) hq2,
    mul_le_mul_of_nonneg_right h₃ hq2,h₅]

theorem debit_val (r : Witness) (x y : ℕ) :
    unit ((r.left*x+r.right*y)*Q) = debit r (val x) (val y) := by
  have hq := qp
  unfold unit debit v val; push_cast; field_simp

theorem lower (hi : i ≤ Q) (h₁ : good i = true) (h₂ : good (Q-i) = true)
    (hk : negK i j+250*((r.left*x+r.right*y)*Q) ≤ posK i j) :
    unit (posK i j-(negK i j+250*((r.left*x+r.right*y)*Q))) ≤
      K (v i) (v j)-250*debit r (val x) (val y) := by
  rw [← debit_val]
  have hh := at_K hi h₁ h₂ j
  unfold unit at *
  rw [Nat.cast_sub hk,Nat.cast_add,Nat.cast_mul (250:ℕ),Nat.cast_ofNat]
  rw [sub_div,add_div,mul_div_assoc (250:ℝ)]
  linarith only [hh]

theorem higher (r : Witness) (x y : ℕ) (hj : j ≤ i) (hi : i+j ≤ Q) :
    T r (v i) (v j)+18*(val x+val y)-500*debit r (val x) (val y) ≤
      unit (25*nT r i j + 18*(x+y)*Q^2-500*((r.left*x+r.right*y)*Q)) := by
  rw [← debit_val]
  have hq := qp
  apply le_trans _ (div_le_div_of_nonneg_right (clamp _ _) (by positivity : (0:ℝ) ≤ 25*Q^4))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply (sub_le_sub (add_le_add (at_T r hj hi) le_rfl) le_rfl).trans
  unfold val unit
  push_cast
  field_simp
  <;> exact le_of_eq (by ring)

/-- Fourth powers compare nonnegative sides after moving the correction
to A to the left. -/
theorem scaled (hi : i ≤ Q) (hc : cmp i k g u = true) :
    (unit u)^2 ≤ 16*v g*θ₂^2*A₂ (v i)*unit k := by
  have hq := qp
  have hv : valid (v i) := ⟨v_nn i,(v_mono hi).trans_eq v_one⟩
  have hr := R_nn hv.X_nn
  have he : X (v i) = (i:ℝ)*↑(Q-i:ℕ)/Q^2 := by
    rw [X,← v_flip hi,v,v,div_mul_div_comm,sq]
  simp only [cmp,decide_eq_true_eq] at hc
  have hc' : (5*(u:ℝ)^2*10000^2+192*9327^2*(g:ℝ)*k*((i:ℝ)*↑(Q-i:ℕ))*Q)^4 ≤
      (2000*9327^2*(g:ℝ)*k)^4*((i:ℝ)*↑(Q-i:ℕ))^3*(Q:ℝ)^6 := by exact_mod_cast hc
  have hb : 5*(u:ℝ)^2*10000^2+192*9327^2*(g:ℝ)*k*((i:ℝ)*↑(Q-i:ℕ))*Q ≤
      (2000*9327^2*(g:ℝ)*k)*(Q:ℝ)^3*R (X (v i)) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    apply hc'.trans_eq
    rw [mul_pow _ (R (X (v i))),R_four hv.X_nn,he]
    field_simp
  have hb' : A₂ (v i) = R (X (v i))-12*((i:ℝ)*↑(Q-i:ℕ)/Q^2)/125 := by
    rw [← he]; rfl
  rw [hb']
  unfold unit v θ₂ at *
  field_simp
  linarith only [hb]

theorem vertex_bound (hj : j ≤ i) (hi : i+j ≤ Q) (h₁ : good i = true)
    (h₂ : good (Q-i) = true) (hc : vertex r i j x y = true) :
    point r (v i) (v j) (val x) (val y) := by
  simp only [vertex,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h₀ : i ≤ Q := by omega
  have hp := good_pos h₁
  have hp' : v i < 1 := by have h := good_pos h₂; rw [v_flip h₀] at h; linarith
  apply bound_of_corner hp hp' (higher r x y hj hi)
  apply (scaled h₀ hc.2).trans
  exact mul_le_mul_of_nonneg_left (lower h₀ h₁ h₂ hc.1)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (v_nn _)) (sq_nonneg _)) (A_pos hp hp').le)

theorem cap_valid {a : ℝ} (h₁ : 0 ≤ a) (h₂ : a ≤ 1) {i : ℕ} (hi : i ≤ Q) (z : ℕ) :
    0 ≤ a*(16*lineX z (v i)/25) ∧ a*(16*lineX z (v i)/25) ≤ val (16*nX z i) := by
  have hv : valid (v i) := ⟨v_nn i,(v_mono hi).trans_eq v_one⟩
  have hl := hv.X_nn.trans (cap_upper z _)
  have hq := qp
  refine ⟨by positivity,(mul_le_of_le_one_left (by positivity) h₂).trans ?_⟩
  rw [val,Nat.cast_mul,Nat.cast_ofNat,le_div_iff₀ (by positivity)]
  linarith only [at_X z i]

theorem corner_bound (hc : corner r i j = true) {a b : ℝ}
    (ha : valid a) (hb : valid b) :
    Bound (v r.g) (F r a b) (Z r a b) (v i) (v j) := by
  simp only [corner,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hj,hi⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := hc
  have hm := cap_valid ha.1 ha.2 (by omega : i-j ≤ Q) r.z
  have hn := cap_valid hb.1 hb.2 hi r.w
  rw [AKS701.Law.Cert.v_sub hj] at hm
  rw [AKS701.Law.Cert.v_add] at hn
  have hz : val 0 = 0 := by simp [val]
  have h₃' := vertex_bound hj hi h₁ h₂ h₃
  have h₄' := vertex_bound hj hi h₁ h₂ h₄
  have h₅' := vertex_bound hj hi h₁ h₂ h₅
  rw [hz] at h₃' h₄' h₅'
  exact rectangle h₃' h₄' h₅' (vertex_bound hj hi h₁ h₂ h₆) hm.1 hm.2 hn.1 hn.2
end
end AKS701.Law.Two.Cert
