import AKS701.FusionPotential
import AKS701.FusionClock

/-! # The new short-packet bound

Either of two scalar estimates can be used for the minimum. With
V = 2^m the two conditions are 9m ≥ 8h or 25(m-5) ≥ 21h.
The 5 extra bits account for the constant 32 in the sparse potential.
-/
namespace AKS701.Stream
open Law Real
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000
variable {Z : Param} {M c p : ℝ}

theorem entropy_line (Z : Param) (hp : valid p) :
    H p ≤ 8*(Z.h:ℝ)*rare p + Z.r0 := by
  have he : H p = H (rare p) := by
    unfold rare
    rcases le_total p (1-p) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,H_eq,binEntropy_one_sub]
  have hi := tangent hp.rare_nn Z.r0_pos
  have hj := tangent hp.rare_valid.flip.1 (by norm_num : (0:ℝ)<1)
  rw [log_one] at hj
  have hl : -log Z.r0 ≤ 8*(Z.h:ℝ) := by
    rw [Param.r0,dy,log_div one_ne_zero (by positivity),log_one,log_pow,Param.z]
    push_cast
    have ht : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) Z.h)]
  rw [he,H]
  linarith [mul_le_mul_of_nonneg_right hl hp.rare_nn]

theorem interior_line (Z : Param) (hp : valid p) (hv : liftBits Z.h = (8*Z.h+8)/9) :
    A₀ p ≤ Z.V^2*(rare p + Z.r0) := by
  have hr := Z.r0_pos
  have hx := hp.X_nn
  have hy := hp.rare_nn
  apply hp.A_upper.trans
  apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by positivity)
  rw [← rpow_mul_natCast hx,show (7:ℝ)/9*↑(9:ℕ) = ↑(7:ℕ) by norm_num,rpow_natCast]
  have hv : 1 ≤ Z.V^9*(rare p+Z.r0) :=
    (Z.V_cover hv).trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg Z.V_pos.le _))
  calc
    _ ≤ (rare p+Z.r0)^7 := pow_le_pow_left₀ hx (by linarith [hp.X_rare]) _
    _ ≤ (Z.V^9*(rare p+Z.r0))^2*(rare p+Z.r0)^7 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hv)
    _ = _ := by ring


theorem sparse_line (Z : Param) (hp : valid p) (hv : liftBits Z.h = (21*Z.h+24)/25+5) :
    Fusion.A p ≤ Z.V^2*(rare p + Z.r0) := by
  have hr := Z.r0_pos
  have hy := hp.rare_nn
  have hk : 0 < rare p+Z.r0 := by positivity
  have H : 1024 ≤ (rare p+Z.r0)^((21:ℝ)/100)*Z.V^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,← rpow_mul_natCast hk.le,
      show (21:ℝ)/100*↑(100:ℕ) = ↑(21:ℕ) by norm_num,rpow_natCast,← pow_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr.le (le_add_of_nonneg_left hy) 21) (pow_nonneg Z.V_pos.le _))
    rw [Param.V,Param.r0,dy,div_pow,one_pow,← pow_mul,← pow_mul,
      div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),
      show (1024:ℝ) = 2^10 by norm_num,← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold Param.z; omega)
  have hm := mul_le_mul H (rpow_le_rpow hy (le_add_of_nonneg_right hr.le)
    (show (0:ℝ) ≤ 79/100 by norm_num)) (rpow_nonneg hy _) (by positivity)
  refine hm.trans_eq ?_
  rw [mul_right_comm,← rpow_add hk,show (21:ℝ)/100+79/100 = 1 by norm_num,rpow_one,mul_comm]

private theorem packet_line (hp : valid p) (hm : 0 ≤ M) (hc : 0 ≤ c)
    (hv : M ≤ 2*Z.r0*c) (hs : M*rare p ≤ Z.r0^2*c/16)
    {A Y : ℝ} (ha' : 0 ≤ A) (hy : 0 ≤ Y) (hy' : Y ≤ H p)
    (hA : A ≤ Z.V^2*(rare p+Z.r0)) :
    M*√(A*(Y+H p)) ≤ Z.V*√(3*((Z.h:ℝ)+5))*Z.r0^2*c := by
  have hr := Z.r0_pos
  have ht := Z.V_pos
  have ha : M*A ≤ 3*Z.V^2*Z.r0^2*c := by
    linarith [mul_le_mul_of_nonneg_left hA hm,
      mul_le_mul_of_nonneg_left hs (sq_nonneg Z.V),
      mul_le_mul_of_nonneg_left hv (show 0 ≤ Z.V^2*Z.r0 by positivity),
      show 0 ≤ Z.V^2*Z.r0^2*c by positivity]
  have hb : M*(Y+H p) ≤ ((Z.h:ℝ)+5)*Z.r0^2*c := by
    linarith [mul_le_mul_of_nonneg_left (entropy_line Z hp) hm,
      mul_le_mul_of_nonneg_left hy' hm,
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) Z.h),
      mul_le_mul_of_nonneg_right hv hr.le,show 0 ≤ Z.r0^2*c by positivity]
  have hn := add_nonneg hy (hy.trans hy')
  have hk := mul_le_mul ha hb (mul_nonneg hm hn) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow M,sq_sqrt (mul_nonneg ha' hn),mul_pow,mul_pow (Z.V*_),
    mul_pow Z.V,sq_sqrt (by positivity)]
  linarith

theorem fast_potential (hp : valid p) (hm : 0 ≤ M) (hc : 0 ≤ c)
    (hv : M ≤ 2*Z.r0*c) (hs : M*rare p ≤ Z.r0^2*c/16) :
    M*Fusion.best p (H p) ≤ Z.V*√(3*((Z.h:ℝ)+5))*Z.r0^2*c := by
  rcases le_total ((8*Z.h+8)/9) ((21*Z.h+24)/25+5) with h|h
  · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hm).trans
    exact packet_line hp hm hc hv hs hp.A_nn hp.Y_nn hp.Y_le
      (interior_line Z hp (min_eq_left h))
  · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hm).trans
    exact packet_line hp hm hc hv hs (Fusion.A_nn hp) hp.rare_nn (hp.rare_X.trans hp.H_lower)
      (sparse_line Z hp (min_eq_right h))

theorem fast_cost (hp : valid p) (hm : 0 ≤ M) (hc : 0 ≤ c)
    (hv : M ≤ 2*Z.r0*c) (hs : M*rare p ≤ Z.r0^2*c/16) :
    M*(8*θ₀^Z.fast*Fusion.best p (H p)) ≤ Z.thin*c := by
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  have h₁ := mul_le_mul_of_nonneg_left (fast_potential hp hm hc hv hs)
    (show 0 ≤ θ₀^Z.fast by positivity)
  have h₂ := mul_le_mul_of_nonneg_right Z.rate_fast (show 0 ≤ Z.r0^2*c by positivity)
  unfold Param.thin
  linarith

end
end AKS701.Stream

/-! One common tolerance for the two compressions and the ordering tree. -/
namespace AKS701.Stream
open Law Real
noncomputable section
set_option maxHeartbeats 1600000
variable {Z : Param} {M p C η t t' : ℝ} {l a : ℕ}

def tol (Z : Param) (l : ℕ) (t : ℝ) :=
  if t ≤ Z.r0^2*2^l/16 then Z.thin*2^l else Z.bulk*2^l

theorem tol_lo (Z : Param) (l : ℕ) (t : ℝ) : Z.thin*2^l ≤ tol Z l t := by
  unfold tol; split
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right Z.thin_le (by positivity)
theorem tol_hi (Z : Param) (l : ℕ) (t : ℝ) : tol Z l t ≤ Z.bulk*2^l := by
  unfold tol; split
  · exact mul_le_mul_of_nonneg_right Z.thin_le (by positivity)
  · exact le_rfl
theorem tol_nn (Z : Param) (l : ℕ) (t : ℝ) : 0 ≤ tol Z l t :=
  (mul_nonneg Z.thin_pos.le (by positivity)).trans (tol_lo Z l t)
theorem tol_mono (Z : Param) (l : ℕ) (ht : t ≤ t') : tol Z l t ≤ tol Z l t' := by
  unfold tol
  split
  · exact tol_lo Z l t'
  next h => rw [if_neg (by linarith : ¬ t' ≤ Z.r0^2*2^l/16)]

theorem common_cost (Z : Param) (hp : valid p) (hm : 0 ≤ M) (hv : M ≤ 2*2^l)
    (hf : M*rare p ≤ 2*t) : Z.bulk/2*(M*√(rare p)) ≤ tol Z l t := by
  unfold tol
  split
  next hs =>
    have hh : M*√(rare p) ≤ Z.r0*2^l/2 := by
      apply le_of_sq_le_sq _ (by have := Z.r0_pos; positivity)
      rw [mul_pow,sq_sqrt hp.rare_nn]
      have hu : M*rare p ≤ Z.r0^2*2^l/8 := by linarith
      linarith [mul_le_mul hv hu (mul_nonneg hm hp.rare_nn) (by positivity)]
    apply (mul_le_mul_of_nonneg_left hh (div_nonneg Z.bulk_pos.le (by norm_num))).trans
    unfold Param.thin Param.bulk
    linarith [show 0 ≤ Z.r0^3*(2:ℝ)^l by have := Z.r0_pos; positivity]
  · have hw : √(rare p) ≤ 1 := sqrt_le_one.mpr hp.rare_le
    have hx := (mul_le_of_le_one_right hm hw).trans hv
    linarith [mul_le_mul_of_nonneg_left hx Z.bulk_pos.le]

theorem polar_cost (Z : Param) (hp : valid p) (hm : 0 ≤ M) (hv : M ≤ 2*2^l)
    (hf : M*rare p ≤ 2*t) : M*(4*φ₀^Z.polar*√(rare p)) ≤ tol Z l t := by
  apply le_trans _ (common_cost Z hp hm hv hf)
  have hr := mul_le_mul_of_nonneg_right Z.rate_polar (mul_nonneg hm (sqrt_nonneg (rare p)))
  linarith [mul_nonneg Z.bulk_pos.le (mul_nonneg hm (sqrt_nonneg (rare p)))]

def Mode (Z : Param) (l a : ℕ) (M : ℝ) :=
  a = Z.full ∨ a = Z.fast ∧ M ≤ 2*Z.r0*2^l

theorem Mode.mono (h : Mode Z l a M) {x : ℝ} (hx : x ≤ M) : Mode Z l a x :=
  h.imp_right (fun hh => ⟨hh.1,hx.trans hh.2⟩)
theorem Mode.le (h : Mode Z l a M) : a ≤ Z.full := by
  rcases h with h|⟨h,_⟩
  · exact h.le
  · exact h.le.trans Z.fast_le

theorem prep_main (hp : valid p) (hm : 0 ≤ M) (hv : M ≤ 2*2^l) (ha : Mode Z l a M) :
    M*(8*θ₀^a*Fusion.best p (H p)) ≤ tol Z l (M*rare p) := by
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  have hh : Fusion.best p (H p) ≤ 2*√(rare p) := Fusion.best_bound hp
  have hn := mul_le_mul_of_nonneg_left hh (show 0 ≤ M*θ₀^a by positivity)
  rcases ha with rfl|⟨rfl,hs⟩
  · have hc := common_cost Z hp hm hv (show M*rare p ≤ 2*(M*rare p) by
      linarith [mul_nonneg hm hp.rare_nn])
    linarith [mul_le_mul_of_nonneg_right Z.rate_full (mul_nonneg hm (sqrt_nonneg (rare p)))]
  unfold tol
  split
  next hf => exact fast_cost hp hm (by positivity) hs hf
  · have hh' := mul_le_of_le_one_right hm (sqrt_le_one.mpr hp.rare_le)
    have hk := (mul_le_mul_of_nonneg_right Z.rate_fast_bulk (mul_nonneg hm (sqrt_nonneg (rare p)))).trans
      (mul_le_mul_of_nonneg_left (hh'.trans hs) (by have := Z.r0_pos; positivity))
    unfold Param.bulk
    linarith

theorem prep_cost (hp : valid p) (hm : 0 ≤ M) (hv : M ≤ 2*2^l) (ha : Mode Z l a M)
    (he : 0 ≤ η) (hc : C ≤ H p+η) (hn : M*(136*√η) ≤ Z.thin*2^l) :
    M*radius a θ₀ η (Fusion.best p C) ≤ 2*tol Z l (M*rare p) := by
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  have hh := mul_le_mul_of_nonneg_left (Fusion.best_noise hp he hc) (show 0 ≤ M*θ₀^a by positivity)
  unfold radius
  linarith [prep_main hp hm hv ha,tol_lo Z l (M*rare p),
    show 0 ≤ M*θ₀^a*√η by positivity,show 0 ≤ M*√η by positivity]

end
end AKS701.Stream
