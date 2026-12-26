import AKS701.CertTools

/-!
# Two explicit obstructions for the compression test

These are lower bounds on the admissible nonnegative contraction
factor in a specified scalar inequality. They are not lower bounds on
the performance of compression algorithms or on sorting depth.
-/
namespace AKS701.Law.Limits
open Real Cert
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def oldA (p : ℝ) := (X p)^((3:ℝ)/4)
def oldY (p : ℝ) := (13*H p-20*X p)/25

def OldTest (θ : ℝ) : Prop :=
  ∀ p d : ℝ, Split p d →
    (oldA (p-d)+oldA (p+d))*(oldY (p-d)+oldY (p+d)+B₀ p d) ≤
    4*θ^2*oldA p*(oldY p+H p-d*log 2)

private theorem exclude {a b r s l m u w θ q : ℝ}
    (hθ : 0 ≤ θ) (ht : a*b ≤ 4*θ^2*r*s) (hr : 0 ≤ r)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hw : 0 ≤ w)
    (ha : l ≤ a) (hb : m ≤ b) (hu : r ≤ u) (hs : s ≤ w)
    (bad : 4*q^2*u*w < l*m) : q < θ := by
  by_contra! hq
  have h₁ := mul_le_mul ha hb hm (hl.trans ha)
  have h₂ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*θ^2*r by positivity)
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ hq 2)
      (by norm_num : (0:ℝ) ≤ 4)) hu hr (by positivity)) hw
  exact (not_lt.mpr (h₁.trans (ht.trans (h₂.trans h₃)))) bad

private theorem lower (i k : ℕ) (g : good (i*2^90) = true)
    (b : k*16384*Q ≤ i*Cert.lo (i*2^90)*1000000000000) :
    (k:ℝ)/1000000000000 ≤ h (i/16384) := by
  have h₁ : (k:ℝ)*16384*Q ≤ (i:ℝ)*Cert.lo (i*2^90)*1000000000000 := by exact_mod_cast b
  have h₂ := (log_bounds g).1
  rw [show v (i*2^90) = (i:ℝ)/16384 by norm_num [v,Q]; ring, v] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg i)
  norm_num [Q] at h₁ h₃
  unfold h
  linarith only [h₁,h₃]

private theorem upperH (i k : ℕ) (g : good (i*2^90) = true)
    (b : i*Cert.hi (i*2^90)*1000000000000 ≤ k*16384*Q) :
    h (i/16384) ≤ (k:ℝ)/1000000000000 := by
  have h₁ : (i:ℝ)*Cert.hi (i*2^90)*1000000000000 ≤ (k:ℝ)*16384*Q := by exact_mod_cast b
  have h₂ := (log_bounds g).2
  rw [show v (i*2^90) = (i:ℝ)/16384 by norm_num [v,Q]; ring, v] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg i)
  norm_num [Q] at h₁ h₃
  unfold h
  linarith only [h₁,h₃]

private theorem ternary (p d : ℝ) :
    B₀ p d = h (p-d)+h (2*d)+h (1-(p+d)) := by
  rw [B₀,J,h_twice]; ring

private theorem fourth {x : ℝ} (hx : 0 ≤ x) : (x^((3:ℝ)/4))^4 = x^3 := by
  rw [← rpow_mul_natCast hx,show (3:ℝ)/4*↑(4:ℕ) = ↑(3:ℕ) by norm_num,rpow_natCast]

private theorem two : (6931471803:ℝ)/10000000000 ≤ log 2 := by
  linarith [log_two_gt_d9]

/-- Old potential: take p = 665/16384 and d = 442/16384. -/
theorem old_obstruction {θ : ℝ} (hθ : 0 ≤ θ) (ht : OldTest θ) :
    (93461:ℝ)/100000 < θ := by
  apply exclude (l := 165191578283/1000000000000) (m := 386136109065/1000000000000)
    (u := 87660715377/1000000000000) (w := 208258365683/1000000000000)
    hθ (ht (665/16384) (442/16384) (by norm_num [Split]))
  · exact rpow_nonneg (by norm_num [X]) _
  · norm_num
  · norm_num
  · norm_num
  · have h₁ : (39441181032:ℝ)/1000000000000 ≤ oldA (223/16384) := by
      apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (rpow_nonneg (by norm_num [X]) _)
      rw [fourth (by norm_num [X])]; norm_num [X]
    have h₂ : (125750397251:ℝ)/1000000000000 ≤ oldA (1107/16384) := by
      apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (rpow_nonneg (by norm_num [X]) _)
      rw [fourth (by norm_num [X])]; norm_num [X]
    norm_num at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  · have h₁ := lower 223 58484264668 (by decide +kernel) (by decide +kernel)
    have h₂ := lower 16161 13517789233 (by decide +kernel) (by decide +kernel)
    have h₃ := lower 1107 182066608568 (by decide +kernel) (by decide +kernel)
    have h₄ := lower 15277 65230122747 (by decide +kernel) (by decide +kernel)
    have h₅ := lower 884 157527433002 (by decide +kernel) (by decide +kernel)
    norm_num [ternary,oldY,H,X] at h₁ h₂ h₃ h₄ h₅ ⊢
    linarith only [h₁,h₂,h₃,h₄,h₅]
  · apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num)
    unfold oldA
    rw [fourth (by norm_num [X])]; norm_num [X]
  · have h₁ := upperH 665 130056267879 (by decide +kernel) (by decide +kernel)
    have h₂ := upperH 15719 39753298396 (by decide +kernel) (by decide +kernel)
    norm_num [oldY,H,X] at h₁ h₂ ⊢
    linarith only [h₁,h₂,two]
  · norm_num

/-- New potential: take p = 973/16384 and d = 639/16384. -/
theorem new_obstruction {θ : ℝ} (hθ : 0 ≤ θ) (ht : CompressionTest θ) :
    (93437777:ℝ)/100000000 < θ := by
  apply exclude (l := 158864138815/1000000000000) (m := 474799236131/1000000000000)
    (u := 85105901107/1000000000000) (w := 253788081815/1000000000000)
    hθ (ht (973/16384) (639/16384) (by norm_num [Split]))
  · exact valid.A_nn (by norm_num [valid])
  · norm_num
  · norm_num
  · norm_num
  · have h₁ : (47651282866:ℝ)/1000000000000 ≤ R (X (334/16384)) := by
      apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (R_nn (by norm_num [X]))
      rw [R_nine (by norm_num [X])]; norm_num [X]
    have h₂ : (151967295259:ℝ)/1000000000000 ≤ R (X (1612/16384)) := by
      apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (R_nn (by norm_num [X]))
      rw [R_nine (by norm_num [X])]; norm_num [X]
    norm_num [A₀,R,X] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  · have h₁ := lower 334 79360053967 (by decide +kernel) (by decide +kernel)
    have h₂ := lower 16050 20176526395 (by decide +kernel) (by decide +kernel)
    have h₃ := lower 1612 228146565041 (by decide +kernel) (by decide +kernel)
    have h₄ := lower 14772 93381464756 (by decide +kernel) (by decide +kernel)
    have h₅ := lower 1278 198986167244 (by decide +kernel) (by decide +kernel)
    norm_num [ternary,Y,H,X] at h₁ h₂ h₃ h₄ h₅ ⊢
    linarith only [h₁,h₂,h₃,h₄,h₅]
  · have h₁ : R (X (973/16384)) ≤ (106053538609:ℝ)/1000000000000 := by
      apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by norm_num)
      rw [R_nine (by norm_num [X])]; norm_num [X]
    norm_num [A₀,R,X] at h₁ ⊢
    linarith only [h₁]
  · have h₁ := upperH 973 167690258021 (by decide +kernel) (by decide +kernel)
    have h₂ := upperH 15411 57587809226 (by decide +kernel) (by decide +kernel)
    norm_num [Y,H,X] at h₁ h₂ ⊢
    linarith only [h₁,h₂,two]
  · norm_num

private theorem price {x : ℝ} (i k : ℕ) (hg : good i = true) (hb : v i ≤ x)
    (hu : x < 1) (hw : k * Cert.hi i < L * 100000000) :
    (k:ℝ)/100000000 < log 2 / (-log x) := by
  have hh := good_pos hg
  have h₁ : -log x ≤ v (Cert.hi i) :=
    (neg_le_neg (log_le_log hh hb)).trans (log_bounds hg).2
  have h₂ : (k:ℝ)*Cert.hi i < L*100000000 := by exact_mod_cast hw
  have h₃ : (k:ℝ)/100000000 * v (Cert.hi i) < v L := by
    unfold v
    have hq := qp
    field_simp
    linarith only [h₂]
  rw [lt_div_iff₀ (neg_pos.mpr (log_neg (hh.trans_le hb) hu))]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_lt (h₃.trans_le v_L)

private theorem order_floor : (368423969:ℝ)/100000000 < log 2 / (-log φ₀) :=
  price 16803976356625408946240297690464 _ (by decide +kernel)
    (by norm_num [v,Q,φ₀]) (by norm_num [φ₀]) (by decide +kernel)

/-- Even the best scalar certificate for the old factors cannot bring
the original price formula down to the new coefficient. -/
theorem old_price_floor {θ : ℝ} (hθ : 0 ≤ θ) (hu : θ < 1) (ht : OldTest θ) :
    (65666752:ℝ)/1000000 < 17/4*(log 2 / (-log θ))+6*(log 2 / (-log φ₀)) := by
  have hb : v 18956142839668887694925340524423 ≤ θ :=
    le_trans (by norm_num [v,Q]) (old_obstruction hθ ht).le
  have h := price _ 1024972100 (by decide +kernel) hb hu (by decide +kernel)
  linarith only [h,order_floor]

/-- Test-specific limitation, with the same exponent, weights and
ordering estimate. Improving the test alone cannot get below 65.22. -/
theorem new_price_floor {θ : ℝ} (hθ : 0 ≤ θ) (hu : θ < 1) (ht : CompressionTest θ) :
    (65223589:ℝ)/1000000 < 38/9*(log 2 / (-log θ))+6*(log 2 / (-log φ₀)) := by
  have hb : v 18951432655686631667502787254257 ≤ θ :=
    le_trans (by norm_num [v,Q]) (new_obstruction hθ ht).le
  have h := price _ 1021219370 (by decide +kernel) hb hu (by decide +kernel)
  linarith only [h,order_floor]

end
end AKS701.Law.Limits
