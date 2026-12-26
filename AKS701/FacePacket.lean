import AKS701.TwoPotential
import AKS701.FaceClock

/-! Two short-packet bounds. One uses the interior estimate, the
other uses the power 89/99 with the individual child budget. -/
namespace AKS701.Shuttle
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

theorem interior_line (Z : Param) (hp : valid p) (hv : liftBits Z.h = Z.h) :
    Two.A₂ p ≤ Z.V^2*(rare p + Z.r0) := by
  have hr := Z.r0_pos
  have hx := hp.X_nn
  have hy := hp.rare_nn
  apply (Two.A_upper hp).trans
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [← rpow_mul_natCast hx,show (3:ℝ)/4*↑(4:ℕ) = ↑(3:ℕ) by norm_num,rpow_natCast]
  have hv : 1 ≤ Z.V^8*(rare p+Z.r0) :=
    (Z.V_cover hv).trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg Z.V_pos.le _))
  calc
    _ ≤ (rare p+Z.r0)^3 := pow_le_pow_left₀ hx (by linarith [hp.X_rare]) _
    _ ≤ (Z.V^8*(rare p+Z.r0))*(rare p+Z.r0)^3 :=
      le_mul_of_one_le_left (by positivity) hv
    _ = _ := by ring

def tailFactor (p : ℝ) := (8388608:ℝ)^2 * (rare p + H p)^((79:ℝ)/99)

theorem tail_eq (hp : valid p) :
    Two.T p (H p) = √(tailFactor p * (rare p + H p)) := by
  have hh := hp.rare_nn.trans (hp.rare_X.trans hp.H_lower)
  have hx := add_nonneg hp.rare_nn hh
  have ht : 0 ≤ Two.T p (H p) := mul_nonneg (by norm_num) (rpow_nonneg hx _)
  rw [← sqrt_sq ht]
  congr 1
  rw [Two.T,tailFactor,mul_pow,← rpow_mul_natCast hx,
    show Two.β*↑(2:ℕ) = 79/99+1 by norm_num [Two.β],rpow_add' hx (by norm_num),rpow_one]
  ring

theorem tail_line (Z : Param) (hp : valid p) (hv : liftBits Z.h = tailBits Z.h) :
    tailFactor p ≤ Z.V^2*(rare p+Z.r0) := by
  let j := entropyBits Z.h
  let x := rare p+Z.r0
  have hr := Z.r0_pos
  have hy := hp.rare_nn
  have hx : 0 ≤ x := add_nonneg hy hr.le
  have hH := hp.rare_nn.trans (hp.rare_X.trans hp.H_lower)
  have hh := add_nonneg hy hH
  have he : (8:ℝ)*Z.h+1 ≤ 2^j := by
    exact_mod_cast (show 8*Z.h+1 ≤ 2^j from Nat.le_pow_clog (by decide) _)
  have hl : rare p+H p ≤ 2^j*x := by
    apply le_trans _ (mul_le_mul_of_nonneg_right he hx)
    unfold x
    linarith only [entropy_line Z hp,mul_nonneg (Nat.cast_nonneg (α := ℝ) Z.h) hr.le]
  have hb : (2:ℝ)^(4554+79*j) ≤ (Z.V^2)^99*x^20 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le (show Z.r0 ≤ x from le_add_of_nonneg_left hy) 20)
      (by positivity : (0:ℝ) ≤ (Z.V^2)^99))
    rw [Param.V,Param.r0,dy,div_pow,one_pow,← pow_mul,← pow_mul,← pow_mul,
      ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold j
    rw [hv]; unfold Param.z tailBits; omega
  apply le_of_pow_le_pow_left₀ (by decide : (99:ℕ) ≠ 0) (by positivity)
  rw [tailFactor,mul_pow,← rpow_mul_natCast hh,
    show (79:ℝ)/99*↑(99:ℕ) = ↑(79:ℕ) by norm_num,rpow_natCast]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hl 79)
    (by positivity : (0:ℝ) ≤ ((8388608:ℝ)^2)^99)).trans
  calc
    _ = (2:ℝ)^(4554+79*j)*x^79 := by
      rw [mul_pow,show (8388608:ℝ) = 2^23 by norm_num,← pow_mul,← pow_mul,← pow_mul,
        ← mul_assoc,← pow_add,show 23*2*99+j*79 = 4554+79*j by omega]
    _ ≤ (Z.V^2)^99*x^20*x^79 := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by change _ = (Z.V^2*x)^99; rw [mul_pow,mul_assoc,← pow_add]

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
    M*Two.best p (H p) 0 ≤ Z.V*√(3*((Z.h:ℝ)+5))*Z.r0^2*c := by
  rcases le_total Z.h (tailBits Z.h) with ho|ho
  · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hm).trans
    rw [Two.W₂,Two.base_zero hp]
    exact packet_line hp hm hc hv hs (Two.A_nn hp) (Two.Y_nn hp) (Two.Y_le hp)
      (interior_line Z hp (min_eq_left ho))
  · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hm).trans
    rw [tail_eq hp]
    have hH := hp.rare_X.trans hp.H_lower
    have hA : 0 ≤ tailFactor p :=
      mul_nonneg (sq_nonneg _) (rpow_nonneg (add_nonneg hp.rare_nn (hp.rare_nn.trans hH)) _)
    exact packet_line hp hm hc hv hs hA hp.rare_nn hH (tail_line Z hp (min_eq_right ho))

theorem fast_cost (hp : valid p) (hm : 0 ≤ M) (hc : 0 ≤ c)
    (hv : M ≤ 2*Z.r0*c) (hs : M*rare p ≤ Z.r0^2*c/16) :
    M*(8*θ₃^Z.fast*Two.best p (H p) 0) ≤ Z.thin*c := by
  have hθ : 0 ≤ θ₃ := by norm_num [θ₃]
  have h₁ := mul_le_mul_of_nonneg_left (fast_potential hp hm hc hv hs)
    (show 0 ≤ θ₃^Z.fast by positivity)
  have h₂ := mul_le_mul_of_nonneg_right Z.rate_fast (show 0 ≤ Z.r0^2*c by positivity)
  unfold Param.thin
  linarith

end
end AKS701.Shuttle

/-! One common tolerance for the two compressions and the ordering tree. -/
namespace AKS701.Shuttle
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
    M*(8*θ₃^a*Two.best p (H p) 0) ≤ tol Z l (M*rare p) := by
  have hθ : 0 ≤ θ₃ := by norm_num [θ₃]
  have hh : Two.best p (H p) 0 ≤ 2*√(rare p) := Two.best_bound hp
  have hn := mul_le_mul_of_nonneg_left hh (show 0 ≤ M*θ₃^a by positivity)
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
    {d : ℝ} (he : 0 ≤ η) (hc₀ : 0 ≤ C) (hd : 0 ≤ d)
    (hc : C+18*Two.memo p d/500 ≤ H p+η) (hn : M*(136*√η) ≤ Z.thin*2^l) :
    M*radius a θ₃ η (Two.best p C d) ≤ 2*tol Z l (M*rare p) := by
  have hθ : 0 ≤ θ₃ := by norm_num [θ₃]
  have hh := mul_le_mul_of_nonneg_left (Two.best_noise hp he hc₀ hd hc) (show 0 ≤ M*θ₃^a by positivity)
  unfold radius
  linarith [prep_main hp hm hv ha,tol_lo Z l (M*rare p),
    show 0 ≤ M*θ₃^a*√η by positivity,show 0 ≤ M*√η by positivity]

end
end AKS701.Shuttle
