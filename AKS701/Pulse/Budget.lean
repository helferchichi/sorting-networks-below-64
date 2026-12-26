import AKS701.Pulse.Sparse
import AKS701.Pulse.Intake

/-! One common tolerance for the two compressions and the ordering tree. -/
namespace AKS701.Pulse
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
    M*(8*θ₀^a*W p (H p)) ≤ tol Z l (M*rare p) := by
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  have hh : W p (H p) ≤ 2*√(rare p) := by
    simpa using hp.W_hi (le_refl 0) (by rw [add_zero] : H p ≤ H p+0)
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
    M*radius a θ₀ η (W p C) ≤ 2*tol Z l (M*rare p) := by
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  have hh := mul_le_mul_of_nonneg_left (W_noise hp he hc) (show 0 ≤ M*θ₀^a by positivity)
  unfold radius
  linarith [prep_main hp hm hv ha,tol_lo Z l (M*rare p),
    show 0 ≤ M*θ₀^a*√η by positivity,show 0 ≤ M*√η by positivity]

end
end AKS701.Pulse
