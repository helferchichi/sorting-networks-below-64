import AKS701.FinePotential
import AKS701.FineClock

/-! # A new short-packet bound

Use the minimum of all four potentials. Both of the last two
estimates use the entropy logarithm; the new power 86/107
reduces the required sparse loss without changing the packet test. -/
namespace AKS701.Loom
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

/-- At cost H the third potential has the same square-root form as
the first two, now with an entropy-dependent power factor. -/
def childFactor (p : ℝ) := (1024:ℝ)^2 * (rare p + H p)^((45:ℝ)/56)

theorem child_eq (hp : valid p) :
    Child.T p (H p) = √(childFactor p * (rare p + H p)) := by
  have hh := hp.rare_nn.trans (hp.rare_X.trans hp.H_lower)
  have hx := add_nonneg hp.rare_nn hh
  have ht : 0 ≤ Child.T p (H p) := mul_nonneg (by norm_num) (rpow_nonneg hx _)
  rw [← sqrt_sq ht]
  congr 1
  rw [Child.T,childFactor,mul_pow,← rpow_mul_natCast hx,
    show Child.β*↑(2:ℕ) = 45/56+1 by norm_num [Child.β],rpow_add' hx (by norm_num),rpow_one]
  ring

theorem child_line (Z : Param) (hp : valid p) (hv : liftBits Z.h = childBits Z.h) :
    childFactor p ≤ Z.V^2*(rare p+Z.r0) := by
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
  have hb : (2:ℝ)^(1120+45*j) ≤ (Z.V^2)^56*x^11 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le (show Z.r0 ≤ x from le_add_of_nonneg_left hy) 11)
      (by positivity : (0:ℝ) ≤ (Z.V^2)^56))
    rw [Param.V,Param.r0,dy,div_pow,one_pow,← pow_mul,← pow_mul,← pow_mul,
      ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold j
    rw [hv]; unfold Param.z childBits; omega
  apply le_of_pow_le_pow_left₀ (by decide : (56:ℕ) ≠ 0) (by positivity)
  rw [childFactor,mul_pow,← rpow_mul_natCast hh,
    show (45:ℝ)/56*↑(56:ℕ) = ↑(45:ℕ) by norm_num,rpow_natCast]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hl 45)
    (by positivity : (0:ℝ) ≤ ((1024:ℝ)^2)^56)).trans
  calc
    _ = (2:ℝ)^(1120+45*j)*x^45 := by
      rw [mul_pow,show (1024:ℝ) = 2^10 by norm_num,← pow_mul,← pow_mul,← pow_mul,
        ← mul_assoc,← pow_add,show 10*2*56+j*45 = 1120+45*j by omega]
    _ ≤ (Z.V^2)^56*x^11*x^45 := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by change _ = (Z.V^2*x)^56; rw [mul_pow,mul_assoc,← pow_add]

/-- At cost H the fourth potential has the same square-root form as
the previous three, now with an entropy-dependent power factor. -/
def fineFactor (p : ℝ) := (1048576:ℝ)^2 * (rare p + H p)^((86:ℝ)/107)

theorem fine_eq (hp : valid p) :
    Fine.T p (H p) = √(fineFactor p * (rare p + H p)) := by
  have hh := hp.rare_nn.trans (hp.rare_X.trans hp.H_lower)
  have hx := add_nonneg hp.rare_nn hh
  have ht : 0 ≤ Fine.T p (H p) := mul_nonneg (by norm_num) (rpow_nonneg hx _)
  rw [← sqrt_sq ht]
  congr 1
  rw [Fine.T,fineFactor,mul_pow,← rpow_mul_natCast hx,
    show Fine.β*↑(2:ℕ) = 86/107+1 by norm_num [Fine.β],rpow_add' hx (by norm_num),rpow_one]
  ring

theorem fine_line (Z : Param) (hp : valid p) (hv : liftBits Z.h = fineBits Z.h) :
    fineFactor p ≤ Z.V^2*(rare p+Z.r0) := by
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
  have hb : (2:ℝ)^(4280+86*j) ≤ (Z.V^2)^107*x^21 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le (show Z.r0 ≤ x from le_add_of_nonneg_left hy) 21)
      (by positivity : (0:ℝ) ≤ (Z.V^2)^107))
    rw [Param.V,Param.r0,dy,div_pow,one_pow,← pow_mul,← pow_mul,← pow_mul,
      ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold j
    rw [hv]; unfold Param.z fineBits; omega
  apply le_of_pow_le_pow_left₀ (by decide : (107:ℕ) ≠ 0) (by positivity)
  rw [fineFactor,mul_pow,← rpow_mul_natCast hh,
    show (86:ℝ)/107*↑(107:ℕ) = ↑(86:ℕ) by norm_num,rpow_natCast]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hl 86)
    (by positivity : (0:ℝ) ≤ ((1048576:ℝ)^2)^107)).trans
  calc
    _ = (2:ℝ)^(4280+86*j)*x^86 := by
      rw [mul_pow,show (1048576:ℝ) = 2^20 by norm_num,← pow_mul,← pow_mul,← pow_mul,
        ← mul_assoc,← pow_add,show 20*2*107+j*86 = 4280+86*j by omega]
    _ ≤ (Z.V^2)^107*x^21*x^86 := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by change _ = (Z.V^2*x)^107; rw [mul_pow,mul_assoc,← pow_add]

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
    M*Fine.best p (H p) ≤ Z.V*√(3*((Z.h:ℝ)+5))*Z.r0^2*c := by
  rcases le_total (priorBits Z.h) (fineBits Z.h) with ho|ho
  · have he : liftBits Z.h = priorBits Z.h := min_eq_left ho
    apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hm).trans
    rcases le_total (min ((8*Z.h+8)/9) ((21*Z.h+24)/25+5)) (childBits Z.h) with h|h
    · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hm).trans
      rcases le_total ((8*Z.h+8)/9) ((21*Z.h+24)/25+5) with hi|hi
      · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hm).trans
        exact packet_line hp hm hc hv hs hp.A_nn hp.Y_nn hp.Y_le
          (interior_line Z hp (he.trans ((min_eq_left h).trans (min_eq_left hi))))
      · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hm).trans
        exact packet_line hp hm hc hv hs (Fusion.A_nn hp) hp.rare_nn (hp.rare_X.trans hp.H_lower)
          (sparse_line Z hp (he.trans ((min_eq_left h).trans (min_eq_right hi))))
    · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hm).trans
      rw [child_eq hp]
      have hH := hp.rare_X.trans hp.H_lower
      have hA : 0 ≤ childFactor p :=
        mul_nonneg (sq_nonneg _) (rpow_nonneg (add_nonneg hp.rare_nn (hp.rare_nn.trans hH)) _)
      exact packet_line hp hm hc hv hs hA hp.rare_nn hH (child_line Z hp (he.trans (min_eq_right h)))
  · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hm).trans
    rw [fine_eq hp]
    have hH := hp.rare_X.trans hp.H_lower
    have hA : 0 ≤ fineFactor p :=
      mul_nonneg (sq_nonneg _) (rpow_nonneg (add_nonneg hp.rare_nn (hp.rare_nn.trans hH)) _)
    exact packet_line hp hm hc hv hs hA hp.rare_nn hH (fine_line Z hp (min_eq_right ho))

theorem fast_cost (hp : valid p) (hm : 0 ≤ M) (hc : 0 ≤ c)
    (hv : M ≤ 2*Z.r0*c) (hs : M*rare p ≤ Z.r0^2*c/16) :
    M*(8*θ₀^Z.fast*Fine.best p (H p)) ≤ Z.thin*c := by
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  have h₁ := mul_le_mul_of_nonneg_left (fast_potential hp hm hc hv hs)
    (show 0 ≤ θ₀^Z.fast by positivity)
  have h₂ := mul_le_mul_of_nonneg_right Z.rate_fast (show 0 ≤ Z.r0^2*c by positivity)
  unfold Param.thin
  linarith

end
end AKS701.Loom

/-! One common tolerance for the two compressions and the ordering tree. -/
namespace AKS701.Loom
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
    M*(8*θ₀^a*Fine.best p (H p)) ≤ tol Z l (M*rare p) := by
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  have hh : Fine.best p (H p) ≤ 2*√(rare p) := Fine.best_bound hp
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
    (he : 0 ≤ η) (hc₀ : 0 ≤ C) (hc : C ≤ H p+η) (hn : M*(136*√η) ≤ Z.thin*2^l) :
    M*radius a θ₀ η (Fine.best p C) ≤ 2*tol Z l (M*rare p) := by
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  have hh := mul_le_mul_of_nonneg_left (Fine.best_noise hp he hc₀ hc) (show 0 ≤ M*θ₀^a by positivity)
  unfold radius
  linarith [prep_main hp hm hv ha,tol_lo Z l (M*rare p),
    show 0 ≤ M*θ₀^a*√η by positivity,show 0 ≤ M*√η by positivity]

end
end AKS701.Loom
