import AKS701.CertPlane

/-! Complete integer comparison at one vertex. A check before the
subtraction for nK is important because this is a *lower* bound. -/
namespace AKS701.Law.Cert
open Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

noncomputable section
variable {i j g u k : ℕ} {r : Witness}

theorem lower_H (hg : good i = true) :
    (i:ℝ)*lo i ≤ h (v i)*(Q:ℝ)^2 := by
  have h₁ := (log_bounds hg).1
  have h₂ := mul_le_mul_of_nonneg_left h₁ (v_nn i)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (Q:ℝ))
  rw [v_val i,v_val (lo i)]
  unfold h; linarith only [h₃]

theorem at_K (hi : i ≤ Q) (h₁ : good i = true) (h₂ : good (Q-i) = true)
    (hk : negK i j ≤ posK i) : (nK i j:ℝ)/Q^4 ≤ K (v i) (v j) := by
  have hq := qp
  have hq2 := sq_nonneg (Q:ℝ)
  have h₃ := lower_H h₂
  rw [v_flip hi] at h₃
  have h₄ := mul_le_mul_of_nonneg_left v_U (v_nn j)
  have h₅ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ (Q:ℝ)^4 by positivity)
  rw [nK,Nat.cast_sub hk,div_le_iff₀ (by positivity)]
  unfold posK negK K H
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  have he : (Q:ℝ)-i = (1-v i)*Q := by rw [sub_mul,one_mul,← v_val]
  have he' : (i:ℝ)*↑(Q-i:ℕ) = X (v i)*Q^2 := by
    rw [Nat.cast_sub hi,he,v_val i]; unfold X; ring
  rw [mul_assoc (11:ℝ) (i:ℝ),he',v_val j,v_val U]
  linarith only [mul_le_mul_of_nonneg_right (lower_H h₁) hq2,
    mul_le_mul_of_nonneg_right h₃ hq2,h₅]

/-- Move the negative part of A to the left BEFORE taking ninth
powers. The test then compares two nonnegative integer quantities. -/
theorem scaled (hi : i ≤ Q) (hc : cmp i k g u = true) :
    ((u:ℝ)/Q^4)^2 ≤ 16*v g*θ₀^2*A₀ (v i)*((k:ℝ)/Q^4) := by
  have hq := qp
  have hv : valid (v i) := ⟨v_nn i,(v_mono hi).trans_eq v_one⟩
  have hr := R_nn hv.X_nn
  have he : X (v i) = (i:ℝ)*↑(Q-i:ℕ)/Q^2 := by
    rw [X,← v_flip hi,v,v,div_mul_div_comm,sq]
  simp only [cmp,decide_eq_true_eq] at hc
  have hc' : ((u:ℝ)^2*10000^2+6*9344^2*(g:ℝ)*k*((i:ℝ)*↑(Q-i:ℕ))*Q)^9 ≤
      (16*9344^2*(g:ℝ)*k)^9*((i:ℝ)*↑(Q-i:ℕ))^7*(Q:ℝ)^13 := by exact_mod_cast hc
  have hb : (u:ℝ)^2*10000^2+6*9344^2*(g:ℝ)*k*((i:ℝ)*↑(Q-i:ℕ))*Q ≤
      (16*9344^2*(g:ℝ)*k)*(Q:ℝ)^3*R (X (v i)) := by
    apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by positivity)
    apply hc'.trans_eq
    rw [mul_pow _ (R (X (v i))),R_nine hv.X_nn,he]
    field_simp
    <;> ring
  have hb' : A₀ (v i) = R (X (v i))-3*((i:ℝ)*↑(Q-i:ℕ)/Q^2)/8 := by
    rw [← he]; rfl
  rw [hb']
  unfold v θ₀ at *
  field_simp
  linarith only [hb]

theorem corner_bound (hc : corner r i j = true) :
    Bound (v r.g) (T r) (v i) (v j) := by
  simp only [corner,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hj,hi⟩,h₁⟩,h₂⟩,hk⟩,hw⟩ := hc
  have h₀ : i ≤ Q := by omega
  have hp := good_pos h₁
  have hp' : v i < 1 := by have h := good_pos h₂; rw [v_flip h₀] at h; linarith
  apply bound_of_corner hp hp' (at_T r hj hi)
  apply (scaled h₀ hw).trans
  exact mul_le_mul_of_nonneg_left (at_K h₀ h₁ h₂ hk)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (v_nn _)) (sq_nonneg _)) (A_pos hp hp').le)
end
end AKS701.Law.Cert
