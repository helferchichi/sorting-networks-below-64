import AKS701.Relay.Parameters
import AKS701.LawRates
import AKS701.Relay.Reserve
import AKS701.Relay.Clock

/-! ## Relay: Rates -/

/-!
The input volume bound and contraction rates use a single dyadic unit.
The sparse estimate retains the dependence on the minority density.
-/
namespace AKS701.Relay
open Law Real
noncomputable section
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 400

namespace Param
variable (Z : Param)

def r0 := dy (8*Z.h)
def bulk := Z.r0^2/8388608
def thin := Z.r0^3/8388608
def V : ℝ := 2^Z.h

theorem r0_pos : 0 < Z.r0 := dy_pos _
theorem r0_le : Z.r0 ≤ 1 := by
  apply (dy_anti (by omega : 0 ≤ 8*Z.h)).trans
  norm_num [dy]
  exact le_rfl
theorem V_one : 1 ≤ Z.V := one_le_pow₀ (by norm_num)
theorem V_pos : 0 < Z.V := lt_of_lt_of_le zero_lt_one Z.V_one
theorem V_cancel : Z.V^8 * Z.r0 = 1 := by
  rw [V,← pow_mul,show Z.h*8 = 8*Z.h by omega]; exact dy_cancel _
theorem bulk_pos : 0 < Z.bulk := by have := Z.r0_pos; unfold bulk; positivity
theorem thin_pos : 0 < Z.thin := by have := Z.r0_pos; unfold thin; positivity
theorem thin_le : Z.thin ≤ Z.bulk := by
  have hr : Z.r0 ≤ 1/8 := by
    exact (dy_anti (by have := Z.base; omega : 3 ≤ 8*Z.h)).trans (by norm_num [dy])
  have := mul_le_mul_of_nonneg_left hr (sq_nonneg Z.r0)
  unfold thin bulk
  linarith [sq_nonneg Z.r0]
theorem thin_dy : Z.thin^2 = dy (48*Z.h+46) := by
  unfold thin r0
  rw [div_pow,← pow_mul]
  have hx : ∀ i j : ℕ, dy i^j = dy (i*j) := fun i j => by
    unfold dy; rw [pow_mul,div_pow,one_pow]
  rw [hx,show 8*Z.h*6 = 48*Z.h by omega,dy_add]
  norm_num [dy]
  ring
theorem bits : Z.x = 8*Z.h := by unfold x y z; omega
theorem inv : (Z.b:ℝ)*Z.r0 = 1 := by rw [b,Z.bits,Nat.cast_pow,Nat.cast_ofNat]; exact dy_cancel _
theorem mu_dy : Z.mu = Z.r0^2/1536 := by
  rw [mu,← Z.bg]; push_cast
  have hp : (0:ℝ) < Z.b := by exact_mod_cast Nat.zero_lt_of_lt Z.b_gt
  field_simp
  nlinarith [congrArg (fun x : ℝ => x^2) Z.inv,show (Z.b:ℝ)^2*Z.r0^2 = (Z.b*Z.r0)^2 by ring]
theorem eps_dy : Z.eps = Z.r0/256 := by
  rw [eps,Z.r_eq]; push_cast
  have he : (Z.rad:ℝ)^2 = Z.b := by
    rw [rad,b,Nat.cast_pow,Nat.cast_pow,← pow_mul,mul_comm Z.y 2]; rfl
  have := Z.real_rad; field_simp
  rw [he]
  nlinarith [Z.inv]
theorem small_volume {m c : ℕ} (h : 4*Z.b*m ≤ c) :
    (m:ℝ) ≤ Z.r0*c/4 := by
  have hp : (0:ℝ) < Z.b := by exact_mod_cast Nat.zero_lt_of_lt Z.b_gt
  rw [le_div_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc (Z.b:ℝ) Z.r0,Z.inv,one_mul]
  rw [← mul_assoc,mul_comm _ (4:ℝ),← mul_assoc]
  exact_mod_cast h

private theorem step_dy {x : ℝ} {j k : ℕ} (hx : 0 ≤ x) (h : x^j ≤ dy k) (m : ℕ) :
    x^(j*m) ≤ dy (k*m) := by
  rw [pow_mul]
  apply (pow_le_pow_left₀ (by positivity) h _).trans
  unfold dy; rw [pow_mul,div_pow,one_pow]

theorem rate_full : θ₀^Z.full ≤ 8*Z.bulk := by
  have hx : 0 ≤ θ₀ := by norm_num [θ₀]
  have h := step_dy hx (by norm_num [θ₀,dy] : θ₀^165 ≤ dy 16) Z.h
  have hh : θ₀^206 ≤ dy 20 := by norm_num [θ₀,dy]
  rw [full,pow_add]
  apply (mul_le_mul h hh (by positivity) (dy_pos _).le).trans
  have he : dy (16*Z.h) = Z.r0^2 := by
    rw [sq,r0,← dy_add]; congr 1; omega
  rw [he,bulk,show dy 20 = 1/1048576 by norm_num [dy]]
  exact le_of_eq (by ring)

theorem rate_polar : φ₀^Z.polar ≤ 16*Z.bulk := by
  have hx : 0 ≤ φ₀ := by norm_num [φ₀]
  have h := step_dy hx (by norm_num [φ₀,dy] : φ₀^59 ≤ dy 16) Z.h
  have hh : φ₀^71 ≤ dy 19 := by norm_num [φ₀,dy]
  rw [polar,pow_add]
  apply (mul_le_mul h hh (by positivity) (dy_pos _).le).trans
  have he : dy (16*Z.h) = Z.r0^2 := by
    rw [sq,r0,← dy_add]; congr 1; omega
  rw [he,bulk,show dy 19 = 1/524288 by norm_num [dy]]
  exact le_of_eq (by ring)

private theorem extra (i : ℕ) :
    ((31:ℝ)/32)^i * √(8*i+9:ℝ) ≤ 8 := by
  have h : ((31:ℝ)/32)^(i*2) * (8*i+9:ℝ) ≤ 64 := by
    by_cases hi : i ≤ 16
    · interval_cases i <;> norm_num
    have ha : 17 ≤ i := by omega
    clear hi
    induction i,ha using Nat.le_induction with
    | base => norm_num
    | succ i ha ih =>
      rw [Nat.succ_mul,pow_add,Nat.cast_succ]
      have hi : (17:ℝ) ≤ i := by exact_mod_cast ha
      have hle : (31/32:ℝ)^2*(8*((i:ℝ)+1)+9) ≤ 8*i+9 := by linarith
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans ih
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,← pow_mul,sq_sqrt (by positivity)]; linarith

theorem rate_fast :
    θ₀^Z.fast * Z.V * √(8*Z.h+9:ℝ) ≤ Z.r0/32768 := by
  have hx : 0 ≤ θ₀ := by norm_num [θ₀]
  have hh : θ₀^93 ≤ 31/32 * dy 9 := by norm_num [θ₀,dy]
  have ht : θ₀^186 ≤ dy 18 := by norm_num [θ₀,dy]
  have hr := pow_le_pow_left₀ (by positivity) hh Z.h
  rw [mul_pow] at hr
  have hv : dy 9 ^ Z.h * Z.V = Z.r0 := by
    rw [r0,V,dy,dy,div_pow,one_pow,← pow_mul,show 9*Z.h = 8*Z.h+Z.h by omega,pow_add]; field_simp
  have := Z.V_pos
  rw [fast,pow_add,pow_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hr ht (by positivity) (by have := dy_pos 9; positivity)) this.le)
    (sqrt_nonneg _)).trans
  rw [show dy 18 = 1/262144 by norm_num [dy]]
  calc
    _ = Z.r0 * (((31:ℝ)/32)^Z.h * √(8*Z.h+9:ℝ)) / 262144 := by rw [← hv]; ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (extra Z.h) Z.r0_pos.le]

theorem rate_fast_bulk : θ₀^Z.fast ≤ Z.r0/8388608 := by
  have hx : 0 ≤ θ₀ := by norm_num [θ₀]
  have h := step_dy hx (by norm_num [θ₀,dy] : θ₀^93 ≤ dy 9) Z.h
  have hh : θ₀^186 ≤ dy 18 := by norm_num [θ₀,dy]
  rw [fast,pow_add]
  apply (mul_le_mul h hh (by positivity) (dy_pos _).le).trans
  rw [← dy_add]
  apply (dy_anti (by have := Z.base; omega : 8*Z.h+23 ≤ 9*Z.h+18)).trans
  rw [dy_add,show dy 23 = 1/8388608 by norm_num [dy],r0]; exact le_of_eq (by ring)

end Param
end
end AKS701.Relay

/-! ## Relay: Intake -/

/-!
The concentration tolerance is absolute: thin times the capacity, not
thin times the actual number of wires. Thus even a very short nonempty
arrival can use the floor quotient, with no padding by artificial bits.
-/
namespace AKS701.Relay
open Real Law
noncomputable section
set_option maxHeartbeats 1400000
variable {Z : Param} {a l m w : ℕ}

def room (Z : Param) (l : ℕ) := (2:ℝ)^l * Z.thin^2 / 16
theorem room_nn (Z : Param) (l : ℕ) : 0 ≤ room Z l := by unfold room; positivity

theorem log_vol {v : ℝ} (hv : 0 ≤ v) (h : v ≤ 2*(2:ℝ)^l) :
    log (v+1) ≤ (l:ℝ)+2 := by
  have hp : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
  apply (log_le_log (by linarith : 0 < v+1) (show v+1 ≤ 2^(l+2) by
    rw [pow_add]; linarith)).trans
  rw [log_pow,Nat.cast_add,Nat.cast_ofNat]
  have hx : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (l:ℝ)+2)

theorem intake_price (ha : a ≤ Z.full) (hl : a+Z.block ≤ l) :
    200000*((l:ℝ)+2)*2^a ≤ (2:ℝ)^l*Z.thin^2 := by
  induction l,hl using Nat.le_induction with
  | base =>
    have hb : 200000*(a+Z.block+2) ≤ (2:ℕ)^(36+Z.h/64) := by
      rw [pow_add,show (2:ℕ)^36=68719476736 by decide]
      have ht : Z.h/64 < 2^(Z.h/64) := Nat.lt_two_pow_self
      have hp := Z.sizes.2.2.2.2.2
      unfold Param.full at ha
      omega
    have hb' : 200000*((↑(a+Z.block:ℕ):ℝ)+2) ≤ (2:ℝ)^(36+Z.h/64) := by exact_mod_cast hb
    apply (mul_le_mul_of_nonneg_right hb' (by positivity : (0:ℝ) ≤ 2^a)).trans
    rw [Z.thin_dy,dy,← mul_div_assoc,le_div_iff₀ (by positivity),mul_one,
      ← pow_add,← pow_add,show 36+Z.h/64+a+(48*Z.h+46) = a+Z.block by unfold Param.block; omega]
  | succ l h ih =>
    rw [Nat.cast_succ,pow_succ (2:ℝ) l]
    linarith [mul_nonneg (show 0 ≤ (l:ℝ)+1 by positivity) (show (0:ℝ) ≤ 2^a by positivity)]

theorem log_room (hl : Z.block ≤ l) {v : ℝ} (hv : 0 ≤ v) (h : v ≤ 2*(2:ℝ)^l) :
    log (v+1) ≤ room Z l := by
  have hh := intake_price (a := 0) (Nat.zero_le _) (by simpa using hl : 0+Z.block ≤ l)
  rw [pow_zero,mul_one] at hh
  unfold room
  linarith [log_vol hv h,Nat.cast_nonneg (α := ℝ) l]

theorem entropy_room (ha : a ≤ Z.full) (hl : a+Z.block ≤ l) :
    ((2:ℝ)^(2*2^a:ℕ)) ≤ exp (room Z l) := by
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]; push_cast
  have hx : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := intake_price ha hl
  unfold room
  linarith [mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2^a),
    show 0 ≤ (l:ℝ)*2^a by positivity,show (0:ℝ) ≤ 2^a by positivity]

theorem block_room (hl : Z.block ≤ l) :
    ((2:ℝ)^Z.block+1)^(2*2^(l+1-Z.block):ℕ) ≤ exp (room Z l) := by
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]; push_cast
  have hp := log_vol (l := Z.block) (by positivity : (0:ℝ) ≤ 2^Z.block)
    (by linarith [show (0:ℝ) ≤ 2^Z.block by positivity])
  have hh := intake_price (Z := Z) (a := 0) (Nat.zero_le _) (by simp)
    (l := Z.block)
  rw [pow_zero,mul_one] at hh
  have h₀ : 64*log (2^Z.block+1) ≤ (2:ℝ)^Z.block*Z.thin^2 := by
    linarith [Nat.cast_nonneg (α := ℝ) Z.block]
  have h₁ := mul_le_mul_of_nonneg_left h₀ (by positivity : (0:ℝ) ≤ 2^(l+1-Z.block))
  rw [← mul_assoc _ ((2:ℝ)^Z.block),← pow_add,Nat.sub_add_cancel (by omega : Z.block ≤ l+1),
    pow_succ] at h₁
  unfold room
  linarith

theorem noise_room (ha : a ≤ Z.full) (hl : a+Z.block ≤ l) (hw : 0 < w)
    (h : (2:ℝ)^a*w ≤ 2*2^l) :
    ∃ η : ℝ, 0 ≤ η ∧ 5*log ((2:ℝ)^a*w+1) ≤ w*η ∧
      (2:ℝ)^a*w*(136*√η) ≤ Z.thin*2^l := by
  let M := (2:ℝ)^a*w
  let η := 5*log (M+1)/(w:ℝ)
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hm : 0 < M := by unfold M; positivity
  have he : 0 ≤ η := div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith))) hw'.le
  have hr : M*η = 5*log (M+1)*2^a := by unfold η M; field_simp
  refine ⟨η,he,?_,?_⟩
  · change 5*log (M+1) ≤ _
    unfold η
    exact le_of_eq (mul_div_cancel₀ _ hw'.ne').symm
  change M*(136*√η) ≤ _
  apply le_of_sq_le_sq _ (mul_nonneg Z.thin_pos.le (by positivity))
  rw [mul_pow,mul_pow 136,sq_sqrt he,mul_pow Z.thin]
  have hx : 2*136^2*(M*η) ≤ (2:ℝ)^l*Z.thin^2 := by
    rw [hr]
    apply le_trans _ (intake_price ha hl)
    linarith [mul_le_mul_of_nonneg_right (log_vol hm.le h) (show (0:ℝ) ≤ 2^a by positivity),
      show 0 ≤ ((l:ℝ)+2)*2^a by positivity]
  have ht := mul_le_mul_of_nonneg_right (show M ≤ 2*2^l from h)
    (show 0 ≤ 136^2*(M*η) by positivity)
  linarith [mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ 2^l by positivity)]

theorem centers_room {v k j : ℝ} (hl : Z.block ≤ l) (hv : 0 < v)
    (h : v ≤ 2*2^l) (_hk : 0 ≤ k) (hk' : k ≤ exp (room Z l))
    (hj : 0 ≤ j) (hj' : j ≤ exp (room Z l)) :
    k*j*(v+1) ≤ exp (v*(Z.thin*2^l/v)^2/2) := by
  have hm := (log_le_iff_le_exp (by positivity : 0 < v+1)).mp (log_room hl hv.le h)
  apply (mul_le_mul (mul_le_mul hk' hj' hj (exp_pos _).le) hm (by positivity) (by positivity)).trans
  rw [← exp_add,← exp_add]
  apply exp_le_exp.mpr
  have ht := Z.thin_pos
  unfold room
  field_simp
  nlinarith [show (0:ℝ) ≤ 2^l by positivity]

end
end AKS701.Relay

/-! ## Relay: Sparse -/

/-!
The half-height arrival is much smaller. We keep the entropy in the
potential until after multiplying it by that volume. This saves a
power of the sparsity that the uniform square-root estimate loses.
-/
namespace AKS701.Relay
open Law Real
noncomputable section
set_option maxHeartbeats 1600000
variable {Z : Param} {M c p C η : ℝ}

theorem entropy_line (Z : Param) (hp : valid p) :
    H p ≤ (8*(Z.h:ℝ)+8)*rare p + Z.r0/256 := by
  have he : H p = H (rare p) := by
    unfold rare
    rcases le_total p (1-p) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,H_eq,binEntropy_one_sub]
  have hi := tangent hp.rare_nn (show 0 < Z.r0/256 by have := Z.r0_pos; positivity)
  have hj := tangent hp.rare_valid.flip.1 (by norm_num : (0:ℝ)<1)
  rw [log_one] at hj
  have hl : -log (Z.r0/256) ≤ 8*(Z.h:ℝ)+8 := by
    rw [show Z.r0/256 = dy (8*Z.h+8) by rw [dy_add,Param.r0]; norm_num [dy]; ring,
      dy,log_div one_ne_zero (by positivity),log_one,log_pow]
    push_cast
    have ht : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) Z.h)]
  rw [he,H]
  linarith [mul_le_mul_of_nonneg_right hl hp.rare_nn]

theorem power_line (Z : Param) (hp : valid p) :
    A₀ p ≤ 4*Z.V^2*(rare p + Z.r0/256) := by
  have hr := Z.r0_pos
  have hx := hp.X_nn
  have hy := hp.rare_nn
  apply hp.A_upper.trans
  apply (rpow_le_rpow_of_exponent_ge' hx hp.X_le
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3:ℝ)/4 ≤ 7/9)).trans
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [← rpow_mul_natCast hx,show (3:ℝ)/4*↑(4:ℕ) = ↑(3:ℕ) by norm_num,rpow_natCast,
    mul_pow,mul_pow 4,← pow_mul,show 2*4=8 by decide,pow_succ _ 3]
  calc
    _ = (Z.V^8*Z.r0)*(X p)^3 := by rw [Z.V_cancel,one_mul]
    _ ≤ (Z.V^8*(256*(rare p+Z.r0/256)))*(rare p+Z.r0/256)^3 := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      · exact pow_le_pow_left₀ hx (by linarith [hp.X_rare]) _
    _ = _ := by ring

theorem W_noise (hp : valid p) (he : 0 ≤ η) (hc : C ≤ H p+η) :
    W p C ≤ W p (H p)+√η := by
  have hn : 0 ≤ A₀ p*(Y p+H p) := mul_nonneg hp.A_nn
    (add_nonneg hp.Y_nn (hp.Y_nn.trans hp.Y_le))
  unfold W
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hc hp.A_nn,mul_le_mul_of_nonneg_right hp.A_le he,
    sq_sqrt hn,sq_sqrt he,mul_nonneg (sqrt_nonneg (A₀ p*(Y p+H p))) (sqrt_nonneg η)]

theorem fast_potential (hp : valid p) (hm : 0 ≤ M) (hc : 0 ≤ c)
    (hv : M ≤ Z.r0*c/4) (hs : M*rare p ≤ Z.r0^2*c/768) :
    M*W p (H p) ≤ Z.V*√(8*(Z.h:ℝ)+9)*Z.r0^2*c/192 := by
  have hr := Z.r0_pos
  have ht := Z.V_pos
  have ha : M*A₀ p ≤ Z.V^2*Z.r0^2*c/96 := by
    linarith [mul_le_mul_of_nonneg_left (power_line Z hp) hm,
      mul_le_mul_of_nonneg_left hs (sq_nonneg Z.V),
      mul_le_mul_of_nonneg_left hv (show 0 ≤ Z.V^2*Z.r0 by positivity),
      show 0 ≤ Z.V^2*Z.r0^2*c by positivity]
  have hb : M*(Y p+H p) ≤ (8*(Z.h:ℝ)+9)*Z.r0^2*c/384 := by
    linarith [mul_le_mul_of_nonneg_left (entropy_line Z hp) hm,
      mul_le_mul_of_nonneg_left hp.Y_le hm,
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) Z.h),
      mul_le_mul_of_nonneg_right hv hr.le,show 0 ≤ Z.r0^2*c by positivity]
  have hn := add_nonneg hp.Y_nn (hp.Y_nn.trans hp.Y_le)
  have hk := mul_le_mul ha hb (mul_nonneg hm hn) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow M,W,sq_sqrt (mul_nonneg hp.A_nn hn),div_pow,mul_pow,mul_pow (Z.V*_),
    mul_pow Z.V,sq_sqrt (by positivity)]
  linarith

theorem fast_cost (hp : valid p) (hm : 0 ≤ M) (hc : 0 ≤ c)
    (hv : M ≤ Z.r0*c/4) (hs : M*rare p ≤ Z.r0^2*c/768) :
    M*(8*θ₀^Z.fast*W p (H p)) ≤ 11*Z.thin*c := by
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  have h₁ := mul_le_mul_of_nonneg_left (fast_potential hp hm hc hv hs)
    (show 0 ≤ θ₀^Z.fast by positivity)
  have h₂ := mul_le_mul_of_nonneg_right Z.rate_fast (show 0 ≤ Z.r0^2*c by positivity)
  unfold Param.thin
  linarith [show 0 ≤ Z.r0^3*c by have := Z.r0_pos; positivity]

end
end AKS701.Relay

/-! ## Relay: Budget -/

/-! Separate Hamming budgets for each preparation mode and for the common polar stage. -/
namespace AKS701.Relay
open Law Real
noncomputable section
set_option maxHeartbeats 1600000
variable {Z : Param} {M p C η t t' : ℝ} {l a : ℕ}

def quota (Z : Param) (l : ℕ) (t : ℝ) (a b : ℝ) :=
  if t ≤ Z.r0^2*2^l/768 then a*Z.thin*2^l else b*Z.bulk*2^l

def tol (Z : Param) (l : ℕ) (t : ℝ) := quota Z l t 20 44
def bid (Z : Param) (l k : ℕ) (t : ℝ) :=
  if k = Z.fast then quota Z l t 11 4 else quota Z l t 3 24

theorem tol_hi (Z : Param) (l : ℕ) (t : ℝ) : tol Z l t ≤ 44*Z.bulk*2^l := by
  unfold tol quota; split
  · exact mul_le_mul_of_nonneg_right (by linarith [Z.thin_le,Z.bulk_pos]) (by positivity)
  · exact le_rfl
theorem bid_nn (Z : Param) (l a : ℕ) (t : ℝ) : 0 ≤ bid Z l a t + Z.thin*2^l := by
  have := Z.bulk_pos; have := Z.thin_pos
  unfold bid quota; split_ifs <;> positivity

theorem bid_mono (Z : Param) (l a : ℕ) (ht : t ≤ t') : bid Z l a t ≤ bid Z l a t' := by
  have hr : Z.r0 ≤ 1/8 := (dy_anti (by have := Z.base; omega : 3 ≤ 8*Z.h)).trans (by norm_num [dy])
  have hh := mul_le_mul_of_nonneg_right hr (sq_nonneg Z.r0)
  have hh' : 11*Z.thin ≤ 4*Z.bulk := by
    unfold Param.thin Param.bulk; linarith [sq_nonneg Z.r0]
  have hb := mul_le_mul_of_nonneg_right hh' (show (0:ℝ) ≤ 2^l by positivity)
  have hw := mul_le_mul_of_nonneg_right (show 3*Z.thin ≤ 24*Z.bulk by linarith [Z.thin_le,Z.bulk_pos])
    (show (0:ℝ) ≤ 2^l by positivity)
  unfold bid quota; split_ifs <;> linarith

theorem small_sqrt (_hp : valid p) : √(rare p) ≤ 3/4 := by
  apply sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  unfold rare; rcases le_total p (1-p) with hi|hi
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem polar_cost (Z : Param) (hp : valid p) (hm : 0 ≤ M) (hv : 4*M ≤ 2^l)
    (hf : M*rare p ≤ 2*t) : M*(4*φ₀^Z.polar*√(rare p)) ≤ quota Z l t 2 12 := by
  have hr := mul_le_mul_of_nonneg_right Z.rate_polar (mul_nonneg hm (sqrt_nonneg (rare p)))
  unfold quota; split
  next hs =>
    have hh : M*√(rare p) ≤ Z.r0*2^l/32 := by
      apply le_of_sq_le_sq _ (by have := Z.r0_pos; positivity)
      rw [mul_pow,sq_sqrt hp.rare_nn]
      have hu : M*rare p ≤ Z.r0^2*2^l/384 := by linarith
      linarith [mul_le_mul hv hu (mul_nonneg hm hp.rare_nn) (by positivity),
        show 0 ≤ Z.r0^2*((2:ℝ)^l)^2 by positivity]
    have h := mul_le_mul_of_nonneg_left hh Z.bulk_pos.le
    unfold Param.thin Param.bulk at *; linarith
  · have hu : M*√(rare p) ≤ 3*2^l/16 := by linarith [mul_le_mul_of_nonneg_left (small_sqrt hp) hm]
    linarith [mul_le_mul_of_nonneg_left hu Z.bulk_pos.le]

theorem quota_total (Z : Param) (l : ℕ) (t : ℝ) :
    bid Z l Z.fast t + bid Z l Z.full t + quota Z l t 2 12 + 4*Z.thin*2^l ≤ tol Z l t := by
  have he : Z.full ≠ Z.fast := by unfold Param.fast Param.full; omega
  rw [bid,bid,if_pos rfl,if_neg he,tol]
  unfold quota; split
  · exact le_of_eq (by ring)
  · linarith [mul_le_mul_of_nonneg_right Z.thin_le (show (0:ℝ) ≤ 2^l by positivity)]

def Mode (Z : Param) (l a : ℕ) (M : ℝ) :=
  a = Z.full ∨ a = Z.fast ∧ M ≤ Z.r0*2^l/4

theorem Mode.mono (h : Mode Z l a M) {x : ℝ} (hx : x ≤ M) : Mode Z l a x :=
  h.imp_right (fun hh => ⟨hh.1,hx.trans hh.2⟩)
theorem Mode.le (h : Mode Z l a M) : a ≤ Z.full := by
  rcases h with h|⟨h,_⟩
  · exact h.le
  · exact h.le.trans Z.fast_le

theorem prep_main (hp : valid p) (hm : 0 ≤ M) (hv : 4*M ≤ 2^l) (ha : Mode Z l a M) :
    M*(8*θ₀^a*W p (H p)) ≤ bid Z l a (M*rare p) := by
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  have hh : W p (H p) ≤ 2*√(rare p) := by
    simpa using hp.W_hi (le_refl 0) (by rw [add_zero] : H p ≤ H p+0)
  have hn := mul_le_mul_of_nonneg_left hh (show 0 ≤ M*θ₀^a by positivity)
  rcases ha with rfl|⟨rfl,hs⟩
  · have he : Z.full ≠ Z.fast := by unfold Param.fast Param.full; omega
    have hr := mul_le_mul_of_nonneg_right Z.rate_full (mul_nonneg hm (sqrt_nonneg (rare p)))
    rw [bid,if_neg he,quota]; split
    next hf =>
      have hs : M*√(rare p) ≤ 3*Z.r0*2^l/128 := by
        apply le_of_sq_le_sq _ (by have := Z.r0_pos; positivity)
        rw [mul_pow,sq_sqrt hp.rare_nn]
        linarith [mul_le_mul hv hf (mul_nonneg hm hp.rare_nn) (by positivity),
          show 0 ≤ Z.r0^2*((2:ℝ)^l)^2 by positivity]
      have hi := mul_le_mul_of_nonneg_left hs Z.bulk_pos.le
      unfold Param.thin Param.bulk at *; linarith
    · have hu : M*√(rare p) ≤ 3*2^l/16 := by linarith [mul_le_mul_of_nonneg_left (small_sqrt hp) hm]
      linarith [mul_le_mul_of_nonneg_left hu Z.bulk_pos.le]
  rw [bid,if_pos rfl,quota]; split
  next hf => exact fast_cost hp hm (by positivity) hs hf
  · have hh' := mul_le_of_le_one_right hm (sqrt_le_one.mpr hp.rare_le)
    have hk := (mul_le_mul_of_nonneg_right Z.rate_fast_bulk (mul_nonneg hm (sqrt_nonneg (rare p)))).trans
      (mul_le_mul_of_nonneg_left (hh'.trans hs) (by have := Z.r0_pos; positivity))
    unfold Param.bulk
    linarith

theorem prep_cost (hp : valid p) (hm : 0 ≤ M) (hv : 4*M ≤ 2^l) (ha : Mode Z l a M)
    (he : 0 ≤ η) (hc : C ≤ H p+η) (hn : M*(136*√η) ≤ Z.thin*2^l) :
    M*radius a θ₀ η (W p C) ≤ bid Z l a (M*rare p) + Z.thin*2^l := by
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  have hh := mul_le_mul_of_nonneg_left (W_noise hp he hc) (show 0 ≤ M*θ₀^a by positivity)
  unfold radius
  linarith [prep_main hp hm hv ha,
    show 0 ≤ M*θ₀^a*√η by positivity,show 0 ≤ M*√η by positivity]

end
end AKS701.Relay

/-! ## Relay: Cover -/

/-!
Independent preprocessing. Short residual words pass unaltered, and all
of their possible values are included in the deterministic cover.
-/
namespace AKS701.Relay
open Law Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {Z : Param} {A D B : Type} [Fintype A] [Fintype D] [Fintype B] {l k m a : ℕ}

theorem num_split (x : Bits (A ⊕ D)) :
    (num x:ℝ) = (num (x ∘ Sum.inl):ℝ) + (num (x ∘ Sum.inr):ℝ) := by
  rw [num_sum,num_sum,num_sum,Fintype.sum_sum_type]; rfl

theorem N_split (A D : Type) [Fintype A] [Fintype D] : N (A ⊕ D) = N A + N D := by
  simp [N,Fintype.card_sum]

theorem few_right (x : Bits (A ⊕ D)) : few (x ∘ Sum.inr) ≤ few x := by
  have hl : (num (x ∘ Sum.inl):ℝ) ≤ N A := by unfold N; exact_mod_cast num_le _
  rw [few,few,num_split x,N_split]
  exact min_le_min (le_add_of_nonneg_left (by positivity)) (by linarith)

theorem close_same (x : Bits A) : CloseCount x x := by
  have h : (num x:ℝ) ≤ N A := by unfold N; exact_mod_cast num_le _
  constructor <;> linarith [show (0:ℝ) ≤ num x by positivity]

theorem close_sum {x : Bits (A ⊕ D)} {y : Bits A} {z : Bits D}
    (hy : CloseCount (x ∘ Sum.inl) y) (hz : CloseCount (x ∘ Sum.inr) z) :
    CloseCount x (Sum.elim y z) := by
  unfold CloseCount
  rw [num_split x,num_split (Sum.elim y z),N_split]
  change (num y:ℝ)+num z ≤ _ ∧ N A+N D-((num y:ℝ)+num z) ≤ _
  constructor <;> linarith [hy.1,hy.2,hz.1,hz.2]

theorem close_perm {x y : Bits A} (h : CloseCount x y) (e : B ≃ A) :
    CloseCount (x ∘ e) (y ∘ e) := by
  rw [CloseCount,num_map,num_map,N,Fintype.card_congr e]; exact h

theorem ham_sum (x y : Bits A) (u v : Bits D) :
    ham (Sum.elim x u) (Sum.elim y v) = ham x y + ham u v := by
  rw [ham,Fintype.sum_sum_type]; rfl

theorem ham_same (x : Bits A) : ham x x = 0 := by simp [ham,delta]

def together (s : Finset (Bits A)) (t : Finset (Bits D)) : Finset (Bits (A ⊕ D)) :=
  (s ×ˢ t).image (fun z => Sum.elim z.1 z.2)

theorem together_mem {s : Finset (Bits A)} {t : Finset (Bits D)} {x : Bits A} {y : Bits D}
    (hx : x ∈ s) (hy : y ∈ t) : Sum.elim x y ∈ together s t :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem together_card (s : Finset (Bits A)) (t : Finset (Bits D)) :
    #(together s t) ≤ #s*#t := card_image_le.trans_eq (card_product _ _)

def Covers (Z : Param) (l k : ℕ) (f : Bits A → Bits A) (s : Finset (Bits A)) :=
  ∀ x, ∃ z ∈ s, CloseCount x z ∧ ham (f x) z ≤ bid Z l k (few x) + Z.thin*2^l

structure Ready (Z : Param) (l k : ℕ) (f : Bits A → Bits A) : Prop where
  net : Net k f
  family : ∃ s, (#s:ℝ) ≤ exp (room Z l) ∧ Covers Z l k f s

theorem shield {f : Bits A → Bits A} {s : Finset (Bits A)} (hn : Net k f)
    (hc : Covers Z l k f s) (hm : Fintype.card A+Fintype.card D = m)
    (hr : (#s:ℝ)*2^(Fintype.card D) ≤ exp (room Z l)) :
    ∃ g : Bits (Fin m) → Bits (Fin m), Ready Z l k g := by
  let i : (A ⊕ D) ≃ Fin m := Fintype.equivOfCardEq (by rw [Fintype.card_sum,hm,Fintype.card_fin])
  let t := together s (univ : Finset (Bits D))
  refine ⟨_,((hn.bypass D).pre i).post i.symm,t.image (fun z => z ∘ i.symm),?_,?_⟩
  · have h₁ : #(t.image (fun z => z ∘ i.symm)) ≤ #s*2^(Fintype.card D) := by
      apply card_image_le.trans
      apply (together_card _ _).trans
      simp [Bits]
    exact (show (↑(#(t.image (fun z => z ∘ i.symm))):ℝ) ≤ (#s:ℝ)*2^(Fintype.card D)
      by exact_mod_cast h₁).trans hr
  intro x
  let y := x ∘ i
  obtain ⟨z,hz,hs,hh⟩ := hc (y ∘ Sum.inl)
  let w := Sum.elim z (y ∘ Sum.inr)
  refine ⟨w ∘ i.symm,mem_image.mpr ⟨w,together_mem hz (mem_univ _),rfl⟩,?_,?_⟩
  · have he : y ∘ i.symm = x := by ext; simp [y]
    have hw : CloseCount y w := close_sum hs (close_same _)
    exact he ▸ close_perm hw i.symm
  · change ham ((bypass D f y) ∘ i.symm) (w ∘ i.symm) ≤ _
    rw [ham_map,bypass,show w = Sum.elim z (y ∘ Sum.inr) from rfl,ham_sum,ham_same,add_zero]
    have h₀ : few (y ∘ Sum.inl) ≤ few x := (few_part y).trans_eq (few_perm x i)
    exact hh.trans (add_le_add (bid_mono Z l k h₀) le_rfl)

theorem bits_card (A : Type) [Fintype A] :
    (#(univ : Finset (Bits A)):ℝ) = 2^(Fintype.card A) := by simp [Bits]

theorem uncovered (k : ℕ) (hr : (2:ℝ)^m ≤ exp (room Z l)) :
    ∃ g : Bits (Fin m) → Bits (Fin m), Ready Z l k g := by
  refine ⟨id,Net.identity _ _,univ,by simpa [Bits] using hr,fun x =>
    ⟨x,mem_univ _,close_same _,?_⟩⟩
  rw [id_eq,ham_same]
  exact bid_nn _ _ _ _

theorem prepare (ht : CompressionTest θ₀) (ha : Mode Z l a m) (hl : a+Z.block ≤ l)
    (hm : 4*m ≤ 2^l) :
    ∃ g : Bits (Fin m) → Bits (Fin m), Ready Z l a g := by
  have hr := entropy_room ha.le hl
  by_cases hw : m < 2^a
  · exact uncovered _ ((pow_le_pow_right₀ (by norm_num) (show m ≤ 2*2^a by omega)).trans hr)
  let w := m/2^a
  have hw' : 0 < w := Nat.div_pos (by omega) (by positivity)
  have hi : 2^a*w ≤ m := Nat.mul_div_le m (2^a)
  have hj : m-2^a*w ≤ 2^a := by
    have he : m%2^a+2^a*w = m := Nat.mod_add_div _ _
    have := Nat.mod_lt m (by positivity : 0 < 2^a)
    omega
  have hv : (2:ℝ)^a*w ≤ 2*2^l := by exact_mod_cast (show 2^a*w ≤ 2*2^l by omega)
  obtain ⟨η,he,hη,hn⟩ := noise_room ha.le hl hw' hv
  obtain ⟨A,u,v,r,hA,C,f,s,hp⟩ := packed (a := a) ht (by norm_num [θ₀]) (by norm_num [θ₀])
    he hw' (R := 2^a*(w:ℝ)) (by push_cast; exact le_rfl) hη
  have hN : N A = 2^a*(w:ℝ) := by rw [N,hA]; push_cast; rfl
  have hb : N A ≤ m := by rw [N,hA]; exact_mod_cast hi
  have hc : Covers Z l a f s := by
    intro x
    obtain ⟨z,hz,hs,hg⟩ := hp.cover x
    refine ⟨z,hz,hs,?_⟩
    rw [few_eq]
    exact hg.trans (prep_cost (dens_valid x) (Nnonneg A) (by rw [hN]; exact_mod_cast (show 4*(2^a*w) ≤ 2^l by omega)) (ha.mono hb) he
      (hp.hi x) (by rw [hN]; exact hn))
  apply shield (D := Fin (m-2^a*w)) hp.net hc (by rw [Fintype.card_fin,hA]; omega)
  rw [Fintype.card_fin]
  apply le_trans _ hr
  have hh : (#s:ℝ) ≤ 2^(2^a:ℕ) := by exact_mod_cast hp.count
  rw [two_mul (2^a:ℕ),pow_add]
  exact mul_le_mul hh (pow_le_pow_right₀ (by norm_num) hj) (by positivity) (by positivity)

end
end AKS701.Relay

/-! ## Relay: Common -/

/-!
A single polar ordering stage, for arbitrary input cardinality. Its
shuffle and output permutation are chosen simultaneously for all words.
-/
namespace AKS701.Relay
open Law Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D] {m k l : ℕ} {Z : Param}

theorem av_inl (D : Type) [Fintype D] [DecidableEq D] (p : ℝ) (f : Bits A → ℝ) :
    av p (fun x : Bits (A ⊕ D) => f (x ∘ Sum.inl)) = av p f := by
  unfold av
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow A D Bool).symm
    (fun x => prob p x * f (x ∘ Sum.inl)),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change ∑ y : Bits D, prob p (Sum.elim x y) * f x = _
  have he (y : Bits D) : prob p (Sum.elim x y) = prob p x * prob p y := by
    rw [prob,Fintype.prod_sum_type]; rfl
  simp_rw [he]
  rw [← sum_mul,← mul_sum,prob_total,mul_one]

theorem rem_polar (hl : Z.cut ≤ l) : (2:ℝ)^Z.polar ≤ Z.thin*2^l := by
  have hu := Z.sizes.1
  have hh := intake_price (hu.trans Z.fast_le) (by unfold Param.cut at hl; omega : Z.polar+Z.block ≤ l)
  have ht : Z.thin ≤ 1 := by
    have hx := pow_le_one₀ Z.r0_pos.le Z.r0_le (n := 3)
    unfold Param.thin; linarith
  linarith [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right Z.thin_pos.le ht)
    (show (0:ℝ) ≤ 2^l by positivity),show (0:ℝ) ≤ 2^Z.polar by positivity,
    show 0 ≤ (l:ℝ)*2^Z.polar by positivity]

theorem polar_mean (ho : OrderingTest φ₀) (hl : Z.cut ≤ l) (hm : Fintype.card A = m) :
    ∃ (g : Bits A → Bits (Fin m)) (t : Fin m → ℝ), Net Z.polar g ∧
      (∀ p, Monotone (threshold t p)) ∧ ∀ p, valid p →
        av p (fun x => ham (g x) (threshold t p)) ≤ N A*(4*φ₀^Z.polar*√(rare p))+Z.thin*2^l := by
  let b := Z.polar
  let d := m%2^b
  let u := 2^b*(m/2^b)
  have hd : d+u = m := Nat.mod_add_div _ _
  have hd' : d ≤ 2^b := (Nat.mod_lt _ (by positivity)).le
  have hU : 2^b ∣ Fintype.card (Fin u) := by rw [Fintype.card_fin]; exact dvd_mul_right _ _
  obtain ⟨B,tB,eB,hB,f,q,hf,hq⟩ := ordering ho (by norm_num [φ₀]) le_rfl hU
  let i : (Fin u ⊕ Fin d) ≃ A := Fintype.equivOfCardEq
    (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,hm]; omega)
  let o : Fin m ≃ (B ⊕ Fin d) := Fintype.equivOfCardEq
    (by rw [Fintype.card_sum,hB,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]; omega)
  let s : B ⊕ Fin d → ℝ := Sum.elim q (fun _ => 0)
  obtain ⟨r,hr⟩ := exists_sorting_perm (fun j => -s (o j))
  let j := r.symm.trans o
  refine ⟨_,s ∘ j,((hf.bypass (Fin d)).pre i).post j,?_,?_⟩
  · intro p x y hxy
    have he : -s (j x) ≤ -s (j y) := hr hxy
    simp only [threshold,Function.comp_apply,Bool.le_iff_imp,decide_eq_true_eq]
    intro h; linarith
  intro p hp
  have he (x : Bits A) :
      ham (bypass (Fin d) f (x ∘ i) ∘ j) (threshold (s ∘ j) p) ≤
        ham (f ((x ∘ i) ∘ Sum.inl)) (threshold q p) + N (Fin d) := by
    change ham (bypass (Fin d) f (x ∘ i) ∘ j) (threshold s p ∘ j) ≤ _
    rw [ham_map]
    exact ham_bypass (Fin d) f (x ∘ i) (threshold s p)
  apply (av_mono hp he).trans
  rw [av_add,av_const,av_map p i (fun y => ham (f (y ∘ Sum.inl)) (threshold q p)),
    av_inl (Fin d) p (fun y => ham (f y) (threshold q p))]
  apply add_le_add ((hq p hp).trans _) _
  · have hw : N (Fin u) ≤ N A := by
      rw [N,N,hm,Fintype.card_fin]; exact_mod_cast (by omega : u ≤ m)
    have hz : 0 ≤ φ₀ := by norm_num [φ₀]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  · rw [N,Fintype.card_fin]
    exact (show (d:ℝ) ≤ 2^Z.polar by exact_mod_cast hd').trans (rem_polar hl)

theorem select_order [Nonempty A] (ho : OrderingTest φ₀) (hl : Z.cut ≤ l) (hm : Fintype.card A = m)
    (hv : 4*m ≤ 2^l) (s : Finset (Bits A))
    (hs : (#s:ℝ)*(N A+1) ≤ exp (N A*(Z.thin*2^l/N A)^2/2)) :
    ∃ g : Bits A → Bits (Fin m), Net Z.polar g ∧ ∀ x y : Bits A, ∀ z ∈ s,
      CloseCount x z → ham y z ≤ bid Z l Z.fast (few x) + bid Z l Z.full (few x) + 2*Z.thin*2^l →
        (Wave.wrong (Wave.zeros (g y)):ℝ) ≤ tol Z l (few x) := by
  have hn := Npos A
  have hr := Z.thin_pos
  have ht : 0 < Z.thin*2^l/N A := by positivity
  obtain ⟨g,t,hg,hmon,hav⟩ := polar_mean ho hl hm
  obtain ⟨e,he⟩ := uniform_centers s (fun z y => ham (g y) (threshold t (dens z)))
    (fun _ => hg.stable _) ht hs
  refine ⟨_,hg.pre e,?_⟩
  intro x y z hz hc hdist
  apply (wrong_le _ _ (hmon (dens z))).trans
  apply (ham_tri (g (y ∘ e)) (g (z ∘ e)) _).trans
  have h₁ := hg.nonexp (y ∘ e) (z ∘ e)
  rw [ham_map] at h₁
  have h₂ := (he z hz).trans (add_le_add_left (hav (dens z) (dens_valid z)) _)
  rw [mul_div_cancel₀ _ hn.ne'] at h₂
  have h₃ : N A*rare (dens z) ≤ 2*few x := by
    rw [few_eq,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left hc.pop hn.le
  have hw : 4*N A ≤ 2^l := by rw [N,hm]; exact_mod_cast hv
  linarith [polar_cost Z (dens_valid z) hn.le hw h₃,quota_total Z l (few x)]

end
end AKS701.Relay

/-! ## Relay: Columns -/

/-!
At intermediate volumes only the upward packet is sorted in independent
columns. We encode each column by one cut, not by its entire word.
-/
namespace AKS701.Relay
open Law Real Finset Circuit
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {Z : Param} {m n k l d q w : ℕ}

theorem bag_eq (x : Fin m → Key n) : bagOf x = (↑(List.ofFn x):Data n) := by
  rw [Wave.section_all]; rfl

theorem bits_mask (x : Fin m → Key n) (p : Input n) (b : ℕ) :
    readBits x p b = Wave.word (Wave.mask p b x) := Wave.slots_word x p b

theorem zeros_size (x : Bits (Fin d)) : #(Wave.zeros x) = zeros x := by
  simp [zeros,Wave.zeros]

theorem raw_net (S : ComparatorNetwork d) (hd : S.depth ≤ k) : Net k (fun x => S.exec x) := by
  refine ⟨fun _ _ => Wave.exec_mono S _ _,fun x => ?_,?_⟩
  · rw [num_zeros,num_zeros,zeros_size,zeros_size,zeros_exec]
  intro n x s
  obtain ⟨y,hy,he⟩ := Wave.emulate_visible S (Equiv.refl _) x s hd
  refine ⟨y,by rw [bag_eq,bag_eq]; exact hy,?_⟩
  intro p b
  rw [bits_mask,bits_mask,he]
  funext i
  simp [Wave.word,Wave.mem_pattern]

theorem column_net (hd : d ≤ 2^w) :
    ∃ g : Bits (Fin d) → Bits (Fin d), Net (196*w) g ∧ ∀ x, Monotone (g x) := by
  rcases Nat.eq_zero_or_pos d with hd₀|hd₀
  · subst d
    exact ⟨id,Net.identity _ _,fun _ i => Fin.elim0 i⟩
  obtain ⟨S,hs,hD⟩ := achieved_196 d hd₀
  have hl : logb 2 (d:ℝ) ≤ w := by
    apply (logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
    rw [rpow_natCast]; exact_mod_cast hd
  have ht : S.depth ≤ 196*w := by
    exact_mod_cast hD.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  exact ⟨_,raw_net S ht,fun x => hs Bool x⟩

def stripe (q : ℕ) (g : Bits (Fin d) → Bits (Fin d)) (x : Bits (Fin q × Fin d)) :
    Bits (Fin q × Fin d) := fun i => g (fun j => x (i.1,j)) i.2

theorem stripe_net {g : Bits (Fin d) → Bits (Fin d)} (hg : Net k g) (q : ℕ) :
    Net k (stripe q g) := by
  refine ⟨?_,?_,?_⟩
  · intro x y h i
    exact hg.mono (show (fun j => x (i.1,j)) ≤ fun j => y (i.1,j) from fun _ => h _) _
  · intro x
    rw [num_sum,num_sum,Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    have hh := hg.conserve (fun j => x (i,j))
    rw [num_sum,num_sum] at hh; exact hh
  intro n x s
  choose y hy hm using fun i : Fin q => hg.build (fun j => x (i,j)) s
  refine ⟨fun i => y i.1 i.2,?_,fun p b => funext (fun i => congrFun (hm i.1 p b) i.2)⟩
  rw [bagOf,bagOf,Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact Build.collect (fun i _ => hy i)

theorem stripe_cover {g : Bits (Fin d) → Bits (Fin d)} (hg : Net k g) (ho : ∀ x, Monotone (g x))
    (q : ℕ) (Z : Param) (l : ℕ) :
    ∃ s, #s ≤ (d+1)^q ∧ Covers Z l k (stripe q g) s := by
  let code (a : Fin q → Fin (d+1)) (i : Fin q × Fin d) := decide ((a i.1).val ≤ i.2.val)
  refine ⟨univ.image code,card_image_le.trans (by simp),?_⟩
  intro x
  let y := stripe q g x
  refine ⟨y,?_,?_,?_⟩
  · have hi (i : Fin q) : zeros (fun j => y (i,j)) ≤ d := by
      rw [← zeros_size]; simpa using card_le_univ (Wave.zeros (fun j => y (i,j)))
    let a (i : Fin q) : Fin (d+1) := ⟨_,Nat.lt_succ_of_le (hi i)⟩
    refine mem_image.mpr ⟨a,mem_univ _,?_⟩
    funext i
    apply Bool.eq_iff_iff.mpr
    unfold code; rw [decide_eq_true_eq]
    exact (exact_cut (fun j => y (i.1,j)) (ho (fun j => x (i.1,j))) i.2).symm
  · have he : (num y:ℝ) = num x := (stripe_net hg q).conserve _
    rw [CloseCount,he]; exact close_same x
  · change ham y y ≤ _
    rw [ham_same]; exact bid_nn _ _ _ _

theorem columns (Z : Param) (hl : Z.block ≤ l) (hm : m ≤ 2*2^l) :
    ∃ g : Bits (Fin m) → Bits (Fin m), Ready Z l (196*Z.block) g := by
  let q := 2^(l+1-Z.block)
  let d := m/q
  have hq : 0 < q := by unfold q; positivity
  have hd : d ≤ 2^Z.block := by
    apply Nat.le_of_mul_le_mul_left _ hq
    apply (Nat.mul_div_le _ _).trans (hm.trans _)
    rw [show q = 2^(l+1-Z.block) from rfl,← pow_add,Nat.sub_add_cancel
      (by omega : Z.block ≤ l+1),pow_succ']
  obtain ⟨g,hg,ho⟩ := column_net hd
  obtain ⟨s,hs,hc⟩ := stripe_cover hg ho q Z l
  apply shield (D := Fin (m%q)) (stripe_net hg q) hc
  · simp only [Fintype.card_fin,Fintype.card_prod]
    exact Nat.div_add_mod m q
  rw [Fintype.card_fin]
  apply le_trans _ (block_room hl)
  rw [two_mul,pow_add]
  have hd' : (d:ℝ) ≤ 2^Z.block := by exact_mod_cast hd
  have hh : (#s:ℝ) ≤ (d+1:ℝ)^q := by exact_mod_cast hs
  have ht : (2:ℝ) ≤ 2^Z.block+1 := by linarith [one_le_pow₀ (n := Z.block) (by norm_num : (1:ℝ) ≤ 2)]
  exact mul_le_mul (hh.trans (pow_le_pow_left₀ (by positivity) (by linarith) q))
    ((pow_le_pow_right₀ (by norm_num) (Nat.mod_lt m hq).le).trans
      (pow_le_pow_left₀ (by norm_num) ht q)) (by positivity) (by positivity)

end
end AKS701.Relay

/-! ## Relay: Joint -/

/-! The fixed permutation is certified on the synchronous realization of
the local circuit. We run that same Boolean map on staggered arrivals. -/
namespace AKS701.Relay
open Law Finset Circuit
open Wave (word mask pattern rotate monotone_pattern pattern_card)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {A D : Type} [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D]
  {m k j n l s u t F : ℕ} {Z : Param} {f : Bits A → Bits A} {g : Bits D → Bits D}

def both (f : Bits A → Bits A) (g : Bits D → Bits D) (x : Bits (A ⊕ D)) : Bits (A ⊕ D) :=
  Sum.elim (f (x ∘ Sum.inl)) (g (x ∘ Sum.inr))

theorem both_build (hf : Net k f) (hg : Net j g) (x : A → Key n) (y : D → Key n)
    (hs : s+k ≤ t) (hu : u+j ≤ t) :
    ∃ z : (A ⊕ D) → Key n, Build (stamp s (bagOf x) + stamp u (bagOf y)) (stamp t (bagOf z))
    ∧ ∀ p r, readBits z p r = both f g (readBits (Sum.elim x y) p r) := by
  obtain ⟨a,ha,ha'⟩ := hf.build x s
  obtain ⟨b,hb,hb'⟩ := hg.build y u
  refine ⟨Sum.elim a b,?_,?_⟩
  · unfold bagOf; rw [Fintype.sum_sum_type,stamp_add]
    exact (ha.later_end hs).join (hb.later_end hu)
  intro p r
  funext i; cases i with
  | inl i => exact congrFun (ha' p r) i
  | inr i => exact congrFun (hb' p r) i

theorem both_net (hf : Net k f) (hg : Net j g) : Net (k+j) (both f g) := by
  refine ⟨?_,?_,?_⟩
  · intro x y h i
    cases i with
    | inl i => exact hf.mono (show x ∘ Sum.inl ≤ y ∘ Sum.inl from fun _ => h _) i
    | inr i => exact hg.mono (show x ∘ Sum.inr ≤ y ∘ Sum.inr from fun _ => h _) i
  · intro x; rw [num_split,num_split x]
    exact congrArg₂ (·+·) (hf.conserve (x ∘ Sum.inl)) (hg.conserve (x ∘ Sum.inr))
  intro n x s
  obtain ⟨z,hz,hz'⟩ := both_build hf hg (x ∘ Sum.inl) (x ∘ Sum.inr)
    (s := s) (u := s) (t := s+(k+j)) (by omega) (by omega)
  have he : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by ext i; cases i <;> rfl
  rw [he] at hz'
  refine ⟨z,?_,hz'⟩
  unfold bagOf; rw [Fintype.sum_sum_type,stamp_add]; exact hz

theorem joint_order [Nonempty (A ⊕ D)] (ho : OrderingTest φ₀) (hl : Z.cut ≤ l)
    (hm : Fintype.card (A ⊕ D) = m) (hv : 4*m ≤ 2^l) (hk : k = Z.fast) (hj : j ≠ Z.fast)
    (hf : Ready Z l k f) (hg : Ready Z l j g) :
    ∃ h : Bits (A ⊕ D) → Bits (Fin m), Net Z.polar h ∧
      ∀ x, (Wave.wrong (Wave.zeros (h (both f g x))):ℝ) ≤ tol Z l (few x) := by
  obtain ⟨a,ha,ha'⟩ := hf.family
  obtain ⟨b,hb,hb'⟩ := hg.family
  have hc : (#(together a b):ℝ) ≤ (#a:ℝ)*#b := by exact_mod_cast together_card a b
  have hw : N (A ⊕ D) ≤ 2*2^l := by rw [N,hm]; exact_mod_cast (by omega : m ≤ 2*2^l)
  have hr := centers_room (by unfold Param.cut at hl; omega : Z.block ≤ l) (Npos _) hw
    (by positivity) ha (by positivity) hb
  obtain ⟨h,hh,hh'⟩ := select_order ho hl hm hv (together a b)
    ((mul_le_mul_of_nonneg_right hc (by linarith [Nnonneg (A ⊕ D)] : 0 ≤ N (A ⊕ D)+1)).trans hr)
  refine ⟨h,hh,fun x => ?_⟩
  obtain ⟨y,hy,cy,dy⟩ := ha' (x ∘ Sum.inl)
  obtain ⟨z,hz,cz,dz⟩ := hb' (x ∘ Sum.inr)
  apply hh' x _ _ (together_mem hy hz) (close_sum cy cz)
  rw [both,ham_sum]
  have he : bid Z l j (few x) = bid Z l Z.full (few x) := by
    have : Z.full ≠ Z.fast := by unfold Param.fast Param.full; omega
    rw [bid,bid,if_neg hj,if_neg this]
  rw [← hk,← he]
  linarith [bid_mono Z l k (few_part x),bid_mono Z l j (few_right x)]

theorem pattern_fix {h : Bits (Fin m) → Bits (Fin m)} (hh : Net k h)
    (hf : F = 0 ∨ Z.g*F = 2^l) (hl : 2*F ≤ m)
    (hw : ∀ x, (Wave.wrong (Wave.zeros (h x)):ℝ) ≤ tol Z l (few x)) :
    ∃ (S : ComparatorNetwork m) (e π : Equiv.Perm (Fin m)), Fixed Z (2^l) F (pattern S e) ∧
      ∀ a, pattern S e a = rotate π (Wave.zeros (h (word a))) := by
  obtain ⟨S,u,_,hu⟩ := hh.compile
  have ha : Approx Z (2^l) (pattern S u) := by
    constructor
    · intro a
      rw [hu,Z.mu_dy]; push_cast
      apply (hw _).trans
      have hb := tol_hi Z l (few (word a))
      unfold Param.bulk at hb
      linarith [show 0 ≤ Z.r0^2*(2:ℝ)^l by positivity]
    intro a hs
    rw [hu,Z.mu_dy,Z.eps_dy]; push_cast
    rw [Z.mu_dy] at hs; push_cast at hs
    apply (hw _).trans
    rw [word_few,tol,quota,if_pos (by linarith : (Wave.pop a:ℝ) ≤ Z.r0^2*2^l/768)]
    unfold Param.thin
    linarith [show 0 ≤ Z.r0^3*(2:ℝ)^l by have := Z.r0_pos; positivity]
  obtain ⟨π,hπ⟩ := ha.repair (monotone_pattern _ _) (pattern_card _ _) hf hl
  have he : pattern S (π.trans u) = fun a => rotate π (pattern S u a) := by
    funext a; ext i; simp [pattern]
  exact ⟨S,π.trans u,π,by rw [he]; exact hπ,fun a => by rw [he]; simp only [hu]⟩

end
end AKS701.Relay

/-! ## Relay: Physical -/

/-! Transfer of the all-word estimate to staggered symbolic rank signals. -/
namespace AKS701.Relay
open Law Finset Circuit
open Wave (word mask rotate)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {Z : Param} {m n d a l k j s u t F : ℕ}

theorem local_output {h : Bits (Fin m) → Bits (Fin m)} (hh : Net k h)
    (hf : F = 0 ∨ Z.g*F = 2^l) (hl : 2*F ≤ m)
    (hw : ∀ x, (Wave.wrong (Wave.zeros (h x)):ℝ) ≤ tol Z l (few x))
    (x y : Fin m → Key n) (he : ∀ p b, readBits y p b = h (readBits x p b)) :
    ∃ z : Packet n, bagOf y = ↑z ∧ Local Z (2^l) F z := by
  obtain ⟨S,e,π,hfix,hπ⟩ := pattern_fix hh hf hl hw
  refine ⟨List.ofFn (y ∘ π),?_,hfix.transfer x (y ∘ π) hl ?_⟩
  · rw [← bag_eq]
    exact (Equiv.sum_comp π (fun i => ({y i}:Data n))).symm
  intro p b
  rw [hπ,← bits_mask,← he,bits_mask,word_zeros]
  ext i; simp [mask]

theorem label (M : Data n) : ∃ x : Fin M.card → Key n, bagOf x = M := by
  let x : Fin M.card → Key n := fun i => M.toList.get (Fin.cast (by simp : M.card = M.toList.length) i)
  have hx : List.ofFn x = M.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'; simp [x]
  exact ⟨x,by rw [bag_eq,hx,Multiset.coe_toList]⟩

theorem staggered (ho : OrderingTest φ₀) (hc : Z.cut ≤ l)
    (x : Cell n) (hm : 0 < x.live.card) (hv : 4*x.live.card ≤ 2^l)
    (hf : F = 0 ∨ Z.g*F = 2^l) (hl : 2*F ≤ x.live.card)
    {f : Bits (Fin x.D.card) → Bits (Fin x.D.card)}
    {g : Bits (Fin x.U.card) → Bits (Fin x.U.card)}
    (hk : k = Z.fast) (hj : j ≠ Z.fast)
    (hd : Ready Z l k f) (ha : Ready Z l j g)
    (hs : s+k+Z.polar ≤ t) (hu : u+j+Z.polar ≤ t) :
    ∃ z : Packet n, Build (x.atTimes s u) (stamp t z) ∧ Local Z (2^l) F z := by
  let A := Fin x.D.card ⊕ Fin x.U.card
  have hA : Fintype.card A = x.live.card := by
    simp [A,Fintype.card_sum,Cell.live]
  letI : Nonempty (Fin x.D.card ⊕ Fin x.U.card) := Fintype.card_pos_iff.mp (hm.trans_eq hA.symm)
  obtain ⟨h,hh,hw⟩ := joint_order ho hc hA hv hk hj hd ha
  obtain ⟨D,hD⟩ := label x.D
  obtain ⟨U,hU⟩ := label x.U
  obtain ⟨y,hy,ey⟩ := both_build hd.net ha.net D U (s := s) (u := u) (t := t-Z.polar)
    (by omega) (by omega)
  rw [hD,hU] at hy
  obtain ⟨z,hz,ez⟩ := hh.build y (t-Z.polar)
  rw [Nat.sub_add_cancel (by omega : Z.polar ≤ t)] at hz
  let i : A ≃ Fin x.live.card := Fintype.equivOfCardEq (by rw [hA,Fintype.card_fin])
  let X := Sum.elim D U ∘ i.symm
  have he (p : Input n) (b : ℕ) : readBits X p b ∘ i = readBits (Sum.elim D U) p b := by
    ext v; simp [readBits,X]
  obtain ⟨v,hv',hv''⟩ := local_output (((both_net hd.net ha.net).seq hh).pre i) hf hl
    (fun w => by simpa only [few_perm] using hw (w ∘ i)) X z
    (fun p b => by rw [ez,ey,he]; rfl)
  rw [hv'] at hz
  exact ⟨v,hy.trans hz,hv''⟩

structure Tests : Prop where
  comp : CompressionTest θ₀
  order : OrderingTest φ₀

theorem ongoing (H : Tests) (hc : Z.cut ≤ l)
    (x : Cell n) (hm : 0 < x.live.card) (hv : 4*x.live.card ≤ 2^l)
    (hf : F = 0 ∨ Z.g*F = 2^l) (hl : 2*F ≤ x.live.card)
    (hd : 4*Z.b*x.D.card ≤ 2^l)
    (hs : s+Z.fast+Z.polar ≤ t) (hu : u+Z.full+Z.polar ≤ t)
    (hb : l < Z.wide → u+196*Z.block+Z.polar ≤ t) :
    ∃ z : Packet n, Build (x.atTimes s u) (stamp t z) ∧ Local Z (2^l) F z := by
  have hv' := hv
  rw [Cell.live,Multiset.card_add] at hv'
  have ha : Mode Z l Z.fast x.D.card := Or.inr ⟨rfl,by simpa using Z.small_volume hd⟩
  obtain ⟨f,hf'⟩ := prepare H.comp ha hc (by omega)
  by_cases hw : Z.wide ≤ l
  · obtain ⟨g,hg'⟩ := prepare H.comp (Or.inl rfl : Mode Z l Z.full x.U.card) hw (by omega)
    exact staggered H.order hc x hm hv hf hl rfl (by unfold Param.full Param.fast; omega) hf' hg' hs hu
  obtain ⟨g,hg'⟩ := columns Z (by unfold Param.cut at hc; omega : Z.block ≤ l)
    (by omega : x.U.card ≤ 2*2^l)
  exact staggered H.order hc x hm hv hf hl rfl (by unfold Param.block Param.fast; omega) hf' hg' hs (hb (by omega))

theorem starter (H : Tests) (hc : Z.wide ≤ l)
    (x : Cell n) (hm : 0 < x.live.card) (hv : 4*x.live.card ≤ 2^l)
    (hf : F = 0 ∨ Z.g*F = 2^l) (hl : 2*F ≤ x.live.card)
    (hs : s+Z.full+Z.polar ≤ t) (hu : u+Z.full+Z.polar ≤ t) :
    ∃ z : Packet n, Build (x.atTimes s u) (stamp t z) ∧ Local Z (2^l) F z := by
  let z : Cell n := ⟨0,x.live⟩
  have hz : z.live = x.live := zero_add _
  have hi : z.atTimes (max s u) (max s u) = stamp (max s u) x.live := by
    simp [z,Cell.atTimes]
  have hd : max s u + Z.full + Z.polar ≤ t := by omega
  obtain ⟨v,hv',hy⟩ := ongoing (s := max s u) H (Z.cut_le.trans hc) z (by rwa [hz]) (by rwa [hz]) hf
    (by rwa [hz]) (by simp [z]) (by have := Z.fast_le; omega) hd (by omega)
  rw [hi] at hv'
  exact ⟨v,(Wave.CellWait x (le_max_left s u) (le_max_right s u)).trans hv',hy⟩

end
end AKS701.Relay

/-! ## Relay: Receiver -/

/-! Actual local operations for each of the three size intervals. -/
namespace AKS701.Relay
open Circuit
noncomputable section
set_option maxHeartbeats 1400000
variable {Z : Param} {d t i n F : ℕ}

def Small (Z : Param) (d t i : ℕ) := (lc Z d t i).toNat < Z.cut

/-- The upward arrival is a sum of bounded ordered packets, not necessarily balanced. -/
def Runs (Z : Param) (l : ℕ) (M : Data n) : Prop :=
  ∃ v : Fin Z.b → Packet n, (∑ j, (v j : Data n)) = M ∧
    (∀ j, Ordered (v j)) ∧ (∀ j, (v j).length ≤ 2^(l-Z.x))

theorem Runs.empty (Z : Param) (l n : ℕ) : Runs Z l (0 : Data n) :=
  ⟨fun _ => [],by simp,fun _ => by simp [Ordered],fun _ => by simp⟩

def Grouped (Z : Param) (d t i : ℕ) (M : Data n) : Prop :=
  (lc Z d t i).toNat < Z.foot → Runs Z (lc Z d t i).toNat M

theorem merge_receiver {l s u : ℕ} (x : Cell n) (hd : Sliced 1 x.D)
    (hm : Runs Z l x.U) (hv : x.live.card ≤ 2^l)
    (hs : s+l ≤ t) (hu : u+Z.mergeCost l ≤ t) :
    ∃ y : Packet n, Ordered y ∧ Build (x.atTimes s u) (stamp t y) := by
  obtain ⟨z,hz,ho⟩ := hd.packet
  rw [Cell.live,Multiset.card_add] at hv
  obtain ⟨v,hv',hord,hsize⟩ := hm
  obtain ⟨a,ha,h⟩ := merge_many (merge (u := Z.x) (d := A Z.x) (columnPow Z.x) (l-Z.x)) v hord hsize u
  erw [hv'] at h
  have hw : z.length + a.length ≤ 2^l := by
    have he : x.U.card = a.length := h.size
    rw [← Multiset.coe_card,hz]; omega
  rw [Param.mergeCost,Param.jump,← add_assoc] at hu
  obtain ⟨y,hy,he⟩ := meet ho ha hw hs hu
  rw [hz] at he
  exact ⟨y,hy,((Build.refl _).join h).trans he⟩

theorem receive (H : Tests) (h : Window Z d t) (ha : On Z d t i) (x : Cell n)
    (hv : 4*x.live.card ≤ cap Z d t i) (ht : 0 < x.live.card)
    (hd : Small Z d t i → Sliced 1 x.D) (hr : Grouped Z d t i x.U) (hw : t ≠ 1 → 4*Z.b*x.D.card ≤ cap Z d t i)
    (hf : F = 0 ∨ Z.g*F = cap Z d t i) (hl : 2*F ≤ x.live.card) :
    ∃ y : Packet n, Build (x.atTimes (fromTop Z d t i) (fromBot Z d t i))
      (stamp (send Z d t i) y) ∧ Local Z (cap Z d t i) F y ∧ (Small Z d t i → Ordered y) := by
  obtain ⟨hs,hu,h₁,he,hb⟩ := times h ha
  have hm := ht
  let L := (lc Z d t i).toNat
  have hfit := Z.up_fit
  by_cases hc : Small Z d t i
  · have hvol : x.live.card ≤ 2^L := by change 4*x.live.card ≤ 2^L at hv; omega
    have hh : L+1 ≤ Z.down := (show L+1 ≤ Z.cut from hc).trans Z.sizes.2.2.1
    have hh' : fromBot Z d t i+Z.work L ≤ clock Z d t i := he hc
    have hp : ∃ y : Packet n, Ordered y ∧ Build (x.atTimes (fromTop Z d t i) (fromBot Z d t i))
        (stamp (clock Z d t i) y) := by
      by_cases hcheap : L < Z.foot
      · rw [Param.work,if_pos hcheap] at hh'
        exact merge_receiver x (hd hc) (hr hcheap) hvol (by omega) hh'
      · rw [Param.work,if_neg hcheap] at hh'
        exact Wave.exact_receiver x (hd hc) hvol (by omega) (by omega)
    obtain ⟨y,ho,hbuild⟩ := hp
    have hl' : x.live.card = y.length := by simpa [Cell.live] using hbuild.two_size
    exact ⟨y,hbuild,ordered_local ho hf (hl.trans_eq hl'),fun _ => ho⟩
  have hh : Z.cut ≤ L := le_of_not_gt hc
  suffices ∃ y : Packet n, Build (x.atTimes (fromTop Z d t i) (fromBot Z d t i))
      (stamp (clock Z d t i) y) ∧ Local Z (cap Z d t i) F y by
    obtain ⟨y,hbuild,hlocal⟩ := this
    exact ⟨y,hbuild,hlocal,fun h => (hc h).elim⟩
  by_cases hfirst : t = 1
  · have hlarge : Z.wide ≤ L := by
      subst t
      obtain rfl : i = 1 := by have := start_boundary Z h.large; unfold On at ha; omega
      exact first_large Z h.large
    have := h₁ hfirst
    exact starter H hlarge x hm hv hf hl (by omega) (by omega)
  exact ongoing H hh x hm hv hf hl (hw hfirst) (by unfold Param.down at hs; omega)
    (by omega) (fun hlt => by rw [add_assoc]; exact hb hh hlt)

theorem splitter (H : Tests) (h : Window Z d t) (ha : On Z d t i) (x : Cell n)
    (hv : 4*x.live.card ≤ cap Z d t i) (ht : 0 < x.live.card)
    (hd : Small Z d t i → Sliced 1 x.D) (hr : Grouped Z d t i x.U)
    (hw : t ≠ 1 → 4*Z.b*x.D.card ≤ cap Z d t i) (l : Fin Z.b → ℕ)
    (hs : fringe Z d t i+(∑ j, l j)+fringe Z d t i = x.live.card) :
    ∃ v : Out Z n, Build (x.atTimes (fromTop Z d t i) (fromBot Z d t i))
      (stamp (send Z d t i) v.all) ∧ CutOutput v Z (cap Z d t i) (fringe Z d t i) l (Small Z d t i) := by
  obtain ⟨y,hb,hc,ho⟩ := receive H h ha x hv ht hd hr hw (fringe_spec ha) (by omega)
  have hl : x.live.card = y.length := by simpa [Cell.live] using hb.two_size
  obtain ⟨v,he,hv'⟩ := readout hc ho l (hs.trans hl)
  exact ⟨v,by rw [he]; exact hb,hv'⟩
end
end AKS701.Relay
