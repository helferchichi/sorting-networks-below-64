import AKS701.Pulse.Bound

/-! These chapters recheck the Pulse clock in the Stream namespace.
The modifications are confined to Heights, Rates, and the grouped tests.
In particular the permitted height box and the timing proof are unchanged. -/

/-! ## Stream: Heights -/

/-!
# The clock for two compression potentials

Charge the better of two extra-bit budgets. The minimum retains the old
initializer and improves sufficiently large schedules. All other calendar,
rank, scale and clock arguments use exactly the same heights box.
-/
namespace AKS701.Stream
open Law Real
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 400

def liftBits (h : ℕ) := min ((8*h+8)/9) ((21*h+24)/25+5)
def shortBits (h : ℕ) := 8*h+liftBits h+15

theorem lift_spec (h : ℕ) : 21*h ≤ 25*liftBits h ∧ 25*liftBits h ≤ 21*h+149 := by
  unfold liftBits; omega

theorem short_spec (h : ℕ) :
    221*h+375 ≤ 25*shortBits h ∧ 25*shortBits h ≤ 221*h+524 := by
  have := lift_spec h; unfold shortBits; omega

def Box (h f u p : ℕ) : Prop :=
  90*h ≤ f ∧ f ≤ 93*h+196 ∧
  163*h ≤ u ∧ u ≤ 165*h+207 ∧
  58*h ≤ p ∧ p ≤ 59*h+67

instance (h f u p : ℕ) : Decidable (Box h f u p) := by unfold Box; infer_instance

structure Heights (h : ℕ) where
  fast : ℕ
  full : ℕ
  polar : ℕ
  box : Box h fast full polar
  short_ok : θ₀^fast * √(3*((h:ℝ)+5)) ≤ dy (shortBits h)
  full_ok : θ₀^full ≤ dy (16*h+20)
  order_ok : φ₀^polar ≤ dy (16*h+18)

theorem dy_mul (k m : ℕ) : dy (k*m) = dy k ^ m := by
  unfold dy; rw [pow_mul,div_pow,one_pow]

private theorem old_rate {x : ℝ} {j k b e : ℕ} (hx : 0 ≤ x)
    (h : x^j ≤ dy k) (hb : x^b ≤ dy e) (m : ℕ) :
    x^(j*m+b) ≤ dy (k*m+e) := by
  rw [pow_add,pow_mul,dy_add,dy_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h m) hb (by positivity)
    (pow_nonneg (dy_pos _).le _)

private theorem extra (i : ℕ) :
    ((63:ℝ)/64)^i * √(3*(i+5:ℝ)) ≤ 16 := by
  have h : ((63:ℝ)/64)^(i*2) * (i+5:ℝ) ≤ 32 := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      have hl : ((63:ℝ)/64)^(i*2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [Nat.succ_mul,pow_add,Nat.cast_succ]
      linarith
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,← pow_mul,sq_sqrt (by positivity)]
  linarith

private theorem old_short (h : ℕ) :
    θ₀^(93*h+196) * √(3*((h:ℝ)+5)) ≤ dy (9*h+15) := by
  have hx : 0 ≤ θ₀ := by norm_num [θ₀]
  have hh : θ₀^93 ≤ 63/64 * dy 9 := by norm_num [θ₀,dy]
  have ht : θ₀^196 ≤ dy 19 := by norm_num [θ₀,dy]
  have hr := pow_le_pow_left₀ (by positivity) hh h
  rw [mul_pow,← dy_mul] at hr
  rw [pow_add,pow_mul]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul hr ht (by positivity) (by have := dy_pos (9*h); positivity))
    (sqrt_nonneg _)).trans
  rw [dy_add,show dy 19 = 1/524288 by norm_num [dy],
    show dy 15 = 1/32768 by norm_num [dy]]
  linarith only [mul_le_mul_of_nonneg_left (extra h) (dy_pos (9*h)).le]

/-- The original Pulse choices. All previous schedules and the root
initializer use this constructor, with no change to their prices. -/
def Heights.standard (h : ℕ) : Heights h where
  fast := 93*h+196
  full := 165*h+207
  polar := 59*h+67
  box := by unfold Box; omega
  short_ok := (old_short h).trans (dy_anti (by unfold shortBits liftBits; omega))
  full_ok := old_rate (by norm_num [θ₀]) (by norm_num [θ₀,dy]) (by norm_num [θ₀,dy]) h
  order_ok := old_rate (by norm_num [φ₀]) (by norm_num [φ₀,dy]) (by norm_num [φ₀,dy]) h

end AKS701.Stream

/-! ## Stream: Calendar -/

/-!
# A fourteen-step capacity cycle

The last dyadic term changes just once per fourteen downward edges.
Its remainder will be retained in the guard and rank ledgers.
-/
namespace AKS701.Stream
noncomputable section
set_option maxHeartbeats 1600000

structure Param where
  h : ℕ
  base : 8 ≤ h
  card : Heights h

def standard (h : ℕ) (hh : 8 ≤ h) : Param := ⟨h,hh,Heights.standard h⟩

def Param.z (Z : Param) := 4*Z.h
theorem Param.large (Z : Param) : 32 ≤ Z.z := by have := Z.base; unfold z; omega
def Param.y (Z : Param) := Z.z-2
theorem Param.y_min (Z : Param) : 30 ≤ Z.y := by have := Z.large; unfold y; omega
theorem Param.y_eq (Z : Param) : Z.z = Z.y+2 := by have := Z.large; unfold y; omega
def Param.x (Z : Param) := 2*Z.y
def Param.b (Z : Param) := 2^Z.x
def Param.r (Z : Param) := 2^Z.z
def Param.rad (Z : Param) := 2^Z.y
def Param.g (Z : Param) := 2^(4*Z.z+1)
def finish (d : ℕ) := 3*d-8
def last (d : ℕ) := d-2

def dial (t i : ℕ) : ℤ := (3*(i:ℤ)-t-2)/2
def digit (t i : ℕ) := (dial t i % 14).toNat
def lc (Z : Param) (d t i : ℕ) : ℤ :=
  Z.x*(d:ℤ)+Z.y*((i:ℤ)-t)-2*Z.y+3+dial t i / 14

variable {Z : Param} {d t i j : ℕ}

theorem digit_lt (t i : ℕ) : digit t i < 14 := by unfold digit; omega

theorem Param.x_eq (Z : Param) : (Z.x:ℤ) = 2*(Z.y:ℤ) := by unfold x; push_cast; rfl
theorem Param.x_pos (Z : Param) : 0 < Z.x := by have := Z.y_min; unfold x; omega
theorem Param.b_gt (Z : Param) : 1 < Z.b := one_lt_pow₀ (by decide) Z.x_pos.ne'
theorem Param.b_min (Z : Param) : 512 ≤ Z.b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (by have := Z.y_min; unfold x; omega : 9 ≤ Z.x)
theorem Param.r_pos (Z : Param) : 0 < Z.r := by unfold r; positivity
theorem Param.rad_pos (Z : Param) : 0 < Z.rad := by unfold rad; positivity
theorem Param.g_pos (Z : Param) : 0 < Z.g := by unfold g; positivity
theorem Param.bg (Z : Param) : 512*Z.b*Z.b = Z.g := by
  have := Z.y_eq
  rw [b,g,show 512 = (2:ℕ)^9 by decide,← pow_add,← pow_add]
  congr 1; unfold x; omega
theorem Param.r_eq (Z : Param) : Z.r = 4*Z.rad := by
  rw [Param.r,Z.y_eq,pow_add,Param.rad,mul_comm]; rfl
theorem Param.g_min (Z : Param) : 14336*Z.b ≤ Z.g := by
  rw [← Z.bg,mul_comm 512,mul_assoc]
  have := Z.b_min; nlinarith

theorem step_down (Z : Param) (d t i : ℕ) :
    (lc Z d (t+1) (i+1) = lc Z d t i ∧ digit (t+1) (i+1) = digit t i+1) ∨
    (lc Z d (t+1) (i+1) = lc Z d t i + 1 ∧ digit t i = 13 ∧ digit (t+1) (i+1) = 0) := by
  unfold digit lc
  rw [show (↑(i+1:ℕ):ℤ)-↑(t+1:ℕ) = i-t by omega]
  unfold dial; omega

theorem step_up (Z : Param) (d t i : ℕ) :
    lc Z d (t+1) i + 2*Z.y ≤ lc Z d t (i+1) ∧
    lc Z d t (i+1) ≤ lc Z d (t+1) i + 2*Z.y+1 := by
  unfold lc
  rw [show (Z.y:ℤ)*(↑(i+1:ℕ)-t) = Z.y*((i:ℤ)-↑(t+1:ℕ))+2*Z.y by push_cast; ring]
  unfold dial; omega

theorem step_time (Z : Param) (d t i : ℕ) :
    lc Z d t i = lc Z d (t+1) i + Z.y ∨
    (lc Z d t i = lc Z d (t+1) i + Z.y+1 ∧ digit t i ≤ digit (t+1) i) := by
  unfold digit lc
  rw [show (Z.y:ℤ)*(i-t:ℤ) = Z.y*((i:ℤ)-↑(t+1:ℕ))+Z.y by push_cast; ring]
  unfold dial; omega

theorem step_two (Z : Param) (d t i : ℕ) :
    lc Z d (t+2) i + 2*Z.y ≤ lc Z d t i := by
  change lc Z d (t+1+1) i + 2*Z.y ≤ lc Z d t i
  have := step_time Z d t i
  have := step_time Z d (t+1) i
  omega

theorem step_side (Z : Param) (d t i : ℕ) :
    lc Z d t (i+1) = lc Z d t i + Z.y ∨
    (lc Z d t (i+1) = lc Z d t i + Z.y+1 ∧ digit t (i+1) ≤ digit t i) := by
  unfold digit lc
  rw [show (Z.y:ℤ)*(↑(i+1:ℕ)-t) = Z.y*(i-t:ℤ)+Z.y by push_cast; ring]
  unfold dial; omega

theorem lc_mono (Z : Param) (d t : ℕ) (h : i ≤ j) : lc Z d t i ≤ lc Z d t j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => have := step_side Z d t j; omega

private theorem has_top (Z : Param) (d t : ℕ) :
    ∃ i : ℕ, i%2 = t%2 ∧ 2*(Z.y:ℤ)+9 ≤ lc Z d t i := by
  refine ⟨t+6,by omega,?_⟩
  have hx : 0 ≤ (Z.x:ℤ)*d := by positivity
  have hh : 0 ≤ dial t (t+6) / 14 := by unfold dial; omega
  have := Z.y_min
  rw [lc,show (↑(t+6:ℕ):ℤ)-t = 6 by omega]; omega

def first (Z : Param) (d t : ℕ) := Nat.find (has_top Z d t)
def On (Z : Param) (d t i : ℕ) := first Z d t ≤ i ∧ i ≤ bot t ∧ t%2 = i%2
def Turns (t i : ℕ) := i = bot t ∧ phase t = 2
def Splits (Z : Param) (d t i : ℕ) := On Z d t i ∧ On Z d (t+1) (i+1)

theorem first_spec (Z : Param) (d t : ℕ) :
    (first Z d t)%2 = t%2 ∧ 2*(Z.y:ℤ)+9 ≤ lc Z d t (first Z d t) ∧
    ∀ i, i%2 = t%2 → 2*(Z.y:ℤ)+9 ≤ lc Z d t i → first Z d t ≤ i := by
  obtain ⟨hp,he⟩ := Nat.find_spec (has_top Z d t)
  exact ⟨hp,he,fun i h g => Nat.find_min' (has_top Z d t) ⟨h,g⟩⟩

theorem active_log (h : On Z d t i) : 2*(Z.y:ℤ)+9 ≤ lc Z d t i :=
  (first_spec Z d t).2.1.trans (lc_mono _ _ _ h.1)

theorem bot_eq (Z : Param) (d : ℕ) (ht : 1 ≤ t) :
    lc Z d t (bot t) = Z.x*((d:ℤ)-bot t) + 2*(Z.y:ℤ)*phase t + 3 := by
  have h : 3*(bot t:ℤ) = (t:ℤ)+2+2*phase t := by unfold bot phase; omega
  have hd : dial t (bot t) / 14 = 0 := by unfold dial bot phase; omega
  unfold lc
  rw [hd,Z.x_eq]
  linear_combination (Z.y:ℤ)*h

theorem move_boundary (Z : Param) (d : ℕ) (ht : 1 ≤ t) :
    (first Z d (t+1)+1 = first Z d t ∨ first Z d t+1 = first Z d (t+1)) ∧
    (bot (t+1)+1 = bot t ∨ bot t+1 = bot (t+1)) ∧
    first Z d t ≤ first Z d (t+2) ∧ bot t ≤ bot (t+2) ∧
    (bot (t+1)+1 = bot t ↔ phase t = 2) := by
  obtain ⟨hp,he,hm⟩ := first_spec Z d t
  obtain ⟨hp',he',hm'⟩ := first_spec Z d (t+1)
  obtain ⟨hp'',he'',_⟩ := first_spec Z d (t+2)
  have h₁ := hm' (first Z d t+1) (by omega) (by have := step_down Z d t (first Z d t); omega)
  have h₂ := hm (first Z d (t+1)+1) (by omega) (by have := step_up Z d t (first Z d (t+1)); omega)
  have h₃ := hm (first Z d (t+2)) (by omega) (by have := step_two Z d t (first Z d (t+2)); omega)
  unfold bot phase; omega

theorem guard_floor (h : On Z d t i) (hi : first Z d (t+1) ≤ i) :
    4*(Z.y:ℤ)+9 ≤ lc Z d t i := by
  have hp := (first_spec Z d (t+1)).1
  have hh := (first_spec Z d (t+1)).2.1
  have he := lc_mono Z d t (show first Z d (t+1)+1 ≤ i by unfold On at h; omega)
  have := step_up Z d t (first Z d (t+1))
  omega

theorem guard_ceiling (h : On Z d t i) (hi : 0 < i) (hn : i < first Z d (t+1)) :
    lc Z d t i < 4*(Z.y:ℤ)+10 := by
  by_contra! he
  cases i with
  | zero => omega
  | succ i =>
    have h₁ := step_up Z d t i
    have := (first_spec Z d (t+1)).2.2 i (by unfold On at h; omega) (by omega)
    omega

theorem new_level_empty (ht : 1 ≤ t) (hn : On Z d (t+2) i) (ho : ¬ On Z d t i) :
    bot t + 2 ≤ i := by
  have := (move_boundary Z d ht).2.2.1
  have hp := (bot_spec ht).1
  unfold On at *; omega

structure Window (Z : Param) (d t : ℕ) : Prop where
  large : 64 ≤ d
  start : 1 ≤ t
  stop : t ≤ finish d

structure Step (Z : Param) (d t : ℕ) : Prop extends Window Z d t where
  more : t < finish d

theorem Step.next (h : Step Z d t) : Window Z d (t+1) := ⟨h.large,by omega,h.more⟩
theorem Window.bottom (h : Window Z d t) : bot t < d := by
  have := h.stop; have := h.large; have := h.start
  unfold bot phase finish at *; omega
theorem Window.bound (h : Window Z d t) (ha : On Z d t i) : i < d :=
  ha.2.1.trans_lt h.bottom

theorem Window.top_le (h : Window Z d t) : first Z d t ≤ bot t := by
  apply (first_spec Z d t).2.2 _ (bot_spec h.start).1
  rw [bot_eq _ _ h.start]
  have hx := Z.x_pos
  have hm : 2 ≤ (d:ℤ) - bot t ∨ (1 ≤ (d:ℤ)-bot t ∧ 1 ≤ phase t) := by
    have := h.stop; have := h.large; have := h.start
    unfold bot phase finish at *; omega
  have hz := Z.y_min
  have he := Z.x_eq
  rcases hm with hm | ⟨hm,hp⟩
  · nlinarith [show (0:ℤ) ≤ (Z.y:ℤ)*phase t by positivity]
  · have hp' : (1:ℤ) ≤ phase t := by omega
    nlinarith

theorem start_boundary (Z : Param) (hd : 64 ≤ d) :
    first Z d 1 = 1 ∧ bot 1 = 1 ∧ lc Z d 1 1 = Z.x*((d:ℤ)-1)+3 := by
  have h : Window Z d 1 := ⟨hd,le_rfl,by unfold finish; omega⟩
  have hi := h.top_le
  have hp := (first_spec Z d 1).1
  have hb : bot 1 = 1 := by decide
  refine ⟨by omega,hb,?_⟩
  unfold lc; rw [Z.x_eq,show dial 1 1 / 14 = 0 by decide]; push_cast; ring

theorem stop_boundary (Z : Param) (hd : 64 ≤ d) :
    first Z d (finish d) = last d ∧ bot (finish d) = last d ∧
    lc Z d (finish d) (last d) = 4*(Z.y:ℤ)+3 := by
  have h : Window Z d (finish d) := ⟨hd,by unfold finish; omega,le_rfl⟩
  have hb : bot (finish d) = last d := by unfold bot phase finish last; omega
  have hq : phase (finish d) = 0 := by unfold phase finish; omega
  have he : lc Z d (finish d) (last d) = 4*(Z.y:ℤ)+3 := by
    rw [← hb,bot_eq _ _ h.start,hq,hb,Z.x_eq,last,Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast; ring
  refine ⟨?_,hb,he⟩
  have hi := h.top_le
  have hp := (first_spec Z d (finish d)).1
  have ht := (bot_spec h.start).1
  by_contra hn
  have hs := lc_mono Z d (finish d) (show first Z d (finish d)+1+1 ≤ last d by omega)
  have hs₁ := step_side Z d (finish d) (first Z d (finish d))
  have hs₂ := step_side Z d (finish d) (first Z d (finish d)+1)
  have := (first_spec Z d (finish d)).2.1
  omega

theorem Step.dichotomy (h : Step Z d t) (ha : On Z d t i) :
    Splits Z d t i ∨ Turns t i := by
  have hm := move_boundary Z d h.start
  have hb := (bot_spec h.start).1
  unfold Splits Turns; unfold On at *
  omega
theorem Step.not_turn (h : Step Z d t) (hs : Splits Z d t i) : ¬ Turns t i := by
  have hm := move_boundary Z d h.start
  unfold Splits Turns at *; unfold On at *; omega
theorem Step.turn_up (h : Step Z d t) (ha : On Z d t i) (hu : Turns t i) :
    0 < i ∧ On Z d (t+1) (i-1) ∧ bot (t+1) = i-1 := by
  have hm := move_boundary Z d h.start
  have ht := h.next.top_le
  have hb := h.next.start
  have hh : 0 < bot (t+1) := by unfold bot; omega
  unfold Turns On at *; omega
theorem Step.receives (h : Step Z d t) (ha : On Z d (t+1) (i+1)) :
    Splits Z d t i ∨ i+1 = first Z d (t+1) := by
  have hm := move_boundary Z d h.start
  have hp := (first_spec Z d t).1
  unfold Splits; unfold On at *; omega
theorem Step.from_below (h : Step Z d t) (ha : On Z d (t+1) i) (hi : i < bot (t+1)) :
    Splits Z d t (i+1) := by
  have hm := move_boundary Z d h.start
  have hb := (bot_spec h.next.start).1
  unfold Splits; unfold On at *; omega
theorem Step.to_parent (h : Step Z d t) (ha : On Z d t (i+1)) (hi : first Z d (t+1) ≤ i) :
    On Z d (t+1) i := by
  have hm := move_boundary Z d h.start
  unfold On at *; omega

end
end AKS701.Stream

/-! ## Stream: Scale -/

/-!
Use the remainder in the capacity cycle as an integral weight. On a
downward step the weight grows by exactly one old capacity, even across
a carry. This permits fourteen downward steps per capacity doubling.
-/
namespace AKS701.Stream
open Circuit
noncomputable section
set_option maxHeartbeats 1300000
variable {Z : Param} {d t i j k n : ℕ}

def cap (Z : Param) (d t i : ℕ) := 2^(lc Z d t i).toNat
def span (Z : Param) (d i : ℕ) := Z.b^(d-i)
def Param.mu (Z : Param) : ℝ := 1 / (16*(Z.g:ℝ))
def Param.eps (Z : Param) : ℝ := 1 / (16*(Z.r:ℝ)^2)
def Param.rho (Z : Param) : ℝ := 1/(112*(Z.rad:ℝ))
theorem Param.mu_pos (Z : Param) : 0 < Z.mu := by have := Z.g_pos; unfold mu; positivity
theorem Param.eps_pos (Z : Param) : 0 < Z.eps := by have := Z.r_pos; unfold eps; positivity
theorem Param.real_rad (Z : Param) : (0:ℝ) < Z.rad := by exact_mod_cast Z.rad_pos
theorem Param.rho_pos (Z : Param) : 0 < Z.rho := by have := Z.real_rad; unfold rho; positivity
theorem Param.real_r (Z : Param) : (0:ℝ) < Z.r := by exact_mod_cast Z.r_pos
theorem Param.real_g (Z : Param) : (0:ℝ) < Z.g := by exact_mod_cast Z.g_pos
theorem Param.rho_le (Z : Param) : Z.rho ≤ 1 := by
  have hr : (1:ℝ) ≤ Z.rad := by exact_mod_cast Z.rad_pos
  rw [rho,div_le_iff₀ (by have := Z.real_rad; positivity)]; linarith
theorem Param.contraction (Z : Param) : Z.rho^2+Z.eps ≤ Z.rho/(2*Z.rad) := by
  have := Z.real_rad
  rw [rho,eps,Z.r_eq]; push_cast; field_simp; norm_num

theorem Param.tiny (Z : Param) {c m : ℕ} (hc : c ≤ Z.g) (h : (m:ℝ) ≤ Z.mu*c) : m = 0 := by
  have hm : (m:ℝ) < 1 := by
    apply lt_of_le_of_lt h
    rw [mu,div_mul_eq_mul_div,div_lt_iff₀ (by have := Z.real_g; positivity)]
    linarith [show (c:ℝ) ≤ Z.g by exact_mod_cast hc, Z.real_g]
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast hm : m < 1))

theorem cap_pos (Z : Param) (d t i : ℕ) : 0 < cap Z d t i := by unfold cap; positivity
theorem cap_mono (Z : Param) (d t : ℕ) (h : i ≤ j) : cap Z d t i ≤ cap Z d t j :=
  Nat.pow_le_pow_right (by decide) (Int.toNat_le_toNat (lc_mono Z d t h))

theorem cap_mul (h : 0 ≤ lc Z d t i) {t' i' : ℕ}
    (he : lc Z d t' i' = lc Z d t i + k) : cap Z d t' i' = 2^k*cap Z d t i := by
  unfold cap
  rw [show (lc Z d t' i').toNat = k + (lc Z d t i).toNat by omega,pow_add]


def wt (Z : Param) (d t i : ℕ) := (14+digit t i)*cap Z d t i
def credit (Z : Param) (d t i : ℕ) : ℝ := Z.mu*wt Z d t i/28

theorem wt_bounds (Z : Param) (d t i : ℕ) :
    14*cap Z d t i ≤ wt Z d t i ∧ wt Z d t i ≤ 27*cap Z d t i := by
  have := digit_lt t i
  exact ⟨Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega)⟩

theorem down_cap (h : On Z d t i) :
    cap Z d t i ≤ cap Z d (t+1) (i+1) ∧ cap Z d (t+1) (i+1) ≤ 2*cap Z d t i ∧
    wt Z d (t+1) (i+1) = wt Z d t i+cap Z d t i := by
  rcases step_down Z d t i with ⟨he,hd⟩|⟨he,h₁,h₂⟩
  · have hc : cap Z d (t+1) (i+1) = cap Z d t i := by rw [cap,cap,he]
    rw [wt,wt,hd,hc,← add_assoc,Nat.succ_mul (14+digit t i)]; omega
  · have hc : cap Z d (t+1) (i+1) = 2*cap Z d t i :=
      cap_mul (k := 1) (by have := active_log h; omega) (by rw [he]; simp)
    rw [wt,wt,h₁,h₂,hc]; omega

theorem up_cap (h : On Z d (t+1) i) :
    Z.b*cap Z d (t+1) i ≤ cap Z d t (i+1) ∧ cap Z d t (i+1) ≤ 2*(Z.b*cap Z d (t+1) i) := by
  obtain ⟨h₁,h₂⟩ := step_up Z d t i
  have := active_log h
  rw [cap,cap,Param.b,← pow_add,← pow_succ']
  constructor <;> apply Nat.pow_le_pow_right (by decide) <;> unfold Param.x <;> omega

theorem two_cap (h : On Z d (t+2) i) :
    Z.b*cap Z d (t+2) i ≤ cap Z d t i := by
  have := step_two Z d t i
  have := active_log h
  rw [cap,cap,Param.b,← pow_add]; apply Nat.pow_le_pow_right (by decide)
  unfold Param.x; omega

theorem credit_nn (Z : Param) (d t i : ℕ) : 0 ≤ credit Z d t i := by
  have := Z.mu_pos; unfold credit; positivity

theorem credit_range (Z : Param) (d t i : ℕ) :
    Z.mu*cap Z d t i/2 ≤ credit Z d t i ∧ credit Z d t i ≤ Z.mu*cap Z d t i := by
  obtain ⟨h₁,h₂⟩ := wt_bounds Z d t i
  have hw := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h₁) Z.mu_pos.le
  have hv := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h₂) Z.mu_pos.le
  push_cast at hw hv
  unfold credit
  constructor <;> linarith [mul_nonneg Z.mu_pos.le (Nat.cast_nonneg (α := ℝ) (cap Z d t i))]

theorem credit_down (h : On Z d t i) :
    credit Z d (t+1) (i+1) = credit Z d t i + Z.mu*cap Z d t i/28 := by
  rw [credit,credit,(down_cap h).2.2,Nat.cast_add]; ring

theorem credit_step {t' i' : ℕ} (hn : 0 ≤ lc Z d t i)
    (hs : lc Z d t' i' = lc Z d t i + Z.y ∨
     (lc Z d t' i' = lc Z d t i + Z.y+1 ∧ digit t' i' ≤ digit t i)) :
    credit Z d t' i' ≤ (2*Z.rad:ℝ)*credit Z d t i := by
  have hw : wt Z d t' i' ≤ (2*Z.rad)*wt Z d t i := by
    have := digit_lt t' i'
    rw [wt,wt]
    rcases hs with he|⟨he,hd⟩
    · rw [cap_mul hn he,Param.rad]
      calc
        _ ≤ (2*(14+digit t i))*(2^Z.y*cap Z d t i) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    · have he' : lc Z d t' i' = lc Z d t i + ↑(Z.y+1:ℕ) := by omega
      rw [cap_mul hn he',pow_succ',Param.rad]
      calc
        _ ≤ (14+digit t i)*(2*2^Z.y*cap Z d t i) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
  have hh := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hw) Z.mu_pos.le
  push_cast at hh; unfold credit; linarith

theorem next_credit (h : On Z d (t+1) i) :
    credit Z d t i ≤ (2*Z.rad:ℝ)*credit Z d (t+1) i :=
  credit_step (by have := active_log h; omega) (step_time Z d t i)

theorem odd_credit (h : On Z d (t+2) i) :
    credit Z d t i ≤ (2*Z.rad:ℝ)*credit Z d (t+1) i := by
  have he : 2*(Z.y:ℤ)+9 ≤ lc Z d (t+1+1) i := active_log h
  have := step_time Z d (t+1) i
  exact credit_step (by omega) (step_time Z d t i)

theorem side_credit (h : On Z d t i) :
    credit Z d t (i+1)*Z.rho ≤ Z.mu*cap Z d t i/56 := by
  have hh := credit_step (by have := active_log h; omega : 0 ≤ lc Z d t i) (step_side Z d t i)
  apply (mul_le_mul_of_nonneg_right hh Z.rho_pos.le).trans
  rw [Param.rho]; have := Z.real_rad
  field_simp
  linarith [(credit_range Z d t i).2]

theorem quiet_credit (h : On Z d (t+1) i) :
    credit Z d t i*Z.rho ≤ credit Z d (t+1) i := by
  apply (mul_le_mul_of_nonneg_right (next_credit h) Z.rho_pos.le).trans
  rw [Param.rho]; have := Z.real_rad
  field_simp
  linarith [credit_nn Z d (t+1) i]

theorem span_step (hi : i < d) : span Z d i = Z.b*span Z d (i+1) := by
  unfold span
  rw [show d-i = d-(i+1)+1 by omega,pow_succ,mul_comm]


theorem Step.bottom_ratio (h : Step Z d t) (hb : i = bot t) :
    cap Z d t i = 8*(2^(2*Z.y*phase t)*span Z d i) := by
  subst i
  rw [cap,bot_eq _ _ h.start,span,Param.b,← pow_mul,← pow_add,show 8 = (2:ℕ)^3 by decide,← pow_add]
  congr 1
  have he : 2*(Z.y:ℤ)*phase t + Z.x*((d:ℤ)-bot t) =
      ((↑(2*Z.y*phase t+Z.x*(d-bot t)):ℤ)) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.bottom.le]; push_cast; rfl
  omega

theorem Step.thin (h : Step Z d t) (hs : Splits Z d t i) (hb : i = bot t) :
    cap Z d t i ≤ 8*(Z.b*span Z d i) := by
  have hu := h.not_turn hs
  have hl : phase t ≤ 1 := by unfold Turns phase at *; omega
  rw [h.bottom_ratio hb]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by simpa [Param.x] using Nat.mul_le_mul_left (2*Z.y) hl : 2*Z.y*phase t ≤ Z.x)))

end
end AKS701.Stream

/-! ## Stream: Parameters -/

/-!
Two compression heights and one common ordering height. The same units
are used in the entropy estimates and in the physical calendar.
-/
namespace AKS701.Stream
namespace Param
variable (Z : Param)

def fast := Z.card.fast
def full := Z.card.full
def polar := Z.card.polar
def block := 12*Z.z+60+Z.h/64
def cut := Z.fast+Z.block
def wide := Z.full+Z.block
def down := Z.fast+Z.polar
-- The clock charges twice the bias on an upward edge. Rounding the
-- difference up here pays at most one extra layer, including odd gaps.
def bias := (Z.full+1-Z.fast)/2
def up := Z.down+2*Z.bias
def init := 448*Z.h+275

theorem limits : 90*Z.h ≤ Z.fast ∧ Z.fast ≤ 93*Z.h+196 ∧
    163*Z.h ≤ Z.full ∧ Z.full ≤ 165*Z.h+207 ∧
    58*Z.h ≤ Z.polar ∧ Z.polar ≤ 59*Z.h+67 := Z.card.box

theorem sizes :
    Z.polar ≤ Z.fast ∧ Z.fast ≤ Z.full ∧ Z.cut ≤ Z.down ∧
    Z.full+Z.polar ≤ Z.up ∧ Z.up ≤ Z.full+Z.polar+1 ∧
    Z.block ≤ 49*Z.h+60 := by
  have := Z.base
  have := Z.limits
  unfold cut up down block bias z
  omega

theorem block_pos : 0 < Z.block := by unfold block; omega
theorem down_bounds : 148*Z.h ≤ Z.down ∧ Z.down ≤ 152*Z.h+263 := by
  have := Z.limits; unfold down; omega
theorem up_bounds : 221*Z.h ≤ Z.up ∧ Z.up ≤ 224*Z.h+275 := by
  have := Z.limits; have := Z.sizes; omega
theorem cut_le : Z.cut ≤ Z.wide := Nat.add_le_add_right Z.sizes.2.1 _
theorem fast_le : Z.fast ≤ Z.full := Z.sizes.2.1
theorem up_fit : Z.full+Z.polar ≤ Z.up := Z.sizes.2.2.2.1

theorem start_width {d : ℕ} (hd : 64 ≤ d) : Z.wide < Z.x*(d-1) := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left Z.x (show 63 ≤ d-1 by omega))
  have := Z.base
  have := Z.limits
  unfold wide block x y z
  omega

end Param
end AKS701.Stream

/-! ## Stream: Tariff -/

/-!
Amortized surcharge for upward arrivals. The capped arithmetic
progression matches the actual height of the small exact sorters.
-/
namespace AKS701.Stream
set_option maxHeartbeats 1600000

def ceiling (n d : ℕ) := (n+d-1)/d

theorem ceiling_spec (n : ℕ) {d : ℕ} (hd : 0 < d) :
    n ≤ ceiling n d*d ∧ ceiling n d*d < n+d := by
  have he := Nat.div_add_mod (n+d-1) d
  have hl := Nat.mod_lt (n+d-1) hd
  unfold ceiling; rw [mul_comm _ d]; omega

def ramp (D m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => ramp D m k + min m ((k+1)*D)

theorem ramp_one (D m k : ℕ) : ramp D (m+1) k ≤ ramp D m k + k := by
  induction k with
  | zero => simp [ramp]
  | succ k ih => rw [ramp,ramp]; omega

theorem ramp_jump (D m k : ℕ) :
    ramp D (m+D) k + min m (k*D) = ramp D m k + k*D := by
  induction k with
  | zero => simp [ramp]
  | succ k ih =>
    rw [ramp,ramp,Nat.succ_mul]
    omega

theorem ramp_start {D m : ℕ} (hm : m ≤ D) (k : ℕ) : ramp D m k = k*m := by
  induction k with
  | zero => simp [ramp]
  | succ k ih => rw [ramp,ih,Nat.succ_mul,Nat.succ_mul,min_eq_left (by omega)]

namespace Param
variable (Z : Param)

def jump := Z.x
def steep := ceiling (197*Z.cut-Z.up) Z.jump
def mild := ceiling (196*Z.block+Z.polar-Z.up) Z.jump
def gain := ceiling (Z.steep+14) (Z.jump-1)
def tax := ceiling (Z.steep+Z.gain) 14

theorem jump_pos : 0 < Z.jump := Z.x_pos

theorem steep_time : 197*Z.cut ≤ Z.up + Z.steep*Z.jump := by
  have := (ceiling_spec (197*Z.cut-Z.up) Z.jump_pos).1
  unfold steep; omega
theorem mild_time : 196*Z.block+Z.polar ≤ Z.up + Z.mild*Z.jump := by
  have := (ceiling_spec (196*Z.block+Z.polar-Z.up) Z.jump_pos).1
  unfold mild; omega
theorem steep_range : 17*197 ≤ Z.steep ∧ Z.steep ≤ 5000 := by
  have hp := Z.jump_pos
  have hu := Z.up_bounds
  have hf := Z.limits
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hp
    have hh := Z.steep_time
    have := Z.base
    unfold cut block jump x y z at *
    omega
  · apply Nat.le_of_mul_le_mul_right _ hp
    apply le_trans (ceiling_spec _ hp).2.le
    have := Z.base
    unfold cut block jump x y z
    omega
theorem mild_le : Z.mild ≤ Z.steep := by
  apply le_trans _ Z.steep_range.1
  apply Nat.le_of_mul_le_mul_right _ Z.jump_pos
  apply le_trans (ceiling_spec _ Z.jump_pos).2.le
  have hu := Z.up_bounds
  have hf := Z.limits
  have := Z.base
  unfold block jump x y z
  omega
theorem tax_floor : Z.steep+Z.gain ≤ 14*Z.tax := by
  rw [mul_comm 14]; exact (ceiling_spec _ (by decide : 0 < 14)).1

theorem tax_time : 14*Z.tax ≤ Z.gain*Z.jump := by
  have hh : 0 < Z.jump-1 := by have := Z.y_min; unfold jump x; omega
  have hx : Z.steep+14 ≤ Z.gain*(Z.jump-1) := (ceiling_spec _ hh).1
  have he : Z.gain*(Z.jump-1) + Z.gain = Z.gain*Z.jump := by rw [← Nat.mul_succ, show (Z.jump-1).succ = Z.jump by omega]
  have ht : Z.tax*14 < Z.steep+Z.gain+14 := (ceiling_spec _ (by decide : 0 < 14)).2
  omega

theorem tax_le : Z.tax ≤ 365 := by
  have hz : 60 ≤ Z.jump := by have := Z.y_min; unfold jump x; omega
  have hs := Z.steep_range
  have hg : Z.gain ≤ 100 := by
    have hp : 0 < Z.jump-1 := by omega
    apply Nat.le_of_mul_le_mul_right _ hp
    apply le_trans (ceiling_spec _ hp).2.le
    omega
  have ht : Z.tax*14 < Z.steep+Z.gain+14 := (ceiling_spec _ (by decide : 0 < 14)).2
  omega

theorem ramp_mono (D m n k : ℕ) (h : m ≤ n) : ramp D m k ≤ ramp D n k := by
  induction k with
  | zero => simp [ramp]
  | succ k ih => rw [ramp,ramp]; omega

def exactFee (m : ℕ) := (Z.steep-17*197)*m + 197*ramp Z.jump m 17

theorem exact_step (m : ℕ) : Z.exactFee (m+1) ≤ Z.exactFee m + Z.steep := by
  have := Z.steep_range
  rw [exactFee,exactFee,Nat.mul_succ]
  have h := ramp_one Z.jump m 17
  omega

theorem exact_jump (m : ℕ) :
    Z.exactFee (m+Z.jump) + 197*min m (17*Z.jump) = Z.exactFee m + Z.steep*Z.jump := by
  have he : (Z.steep-17*197)*Z.jump + 17*197*Z.jump = Z.steep*Z.jump := by
    rw [← add_mul,Nat.sub_add_cancel Z.steep_range.1]
  rw [exactFee,exactFee,mul_add]
  have hh := ramp_jump Z.jump m 17
  omega

theorem exact_start {m : ℕ} (hm : m ≤ Z.jump) : Z.exactFee m = Z.steep*m := by
  rw [exactFee,ramp_start hm,← mul_assoc,← add_mul,mul_comm 197 17,Nat.sub_add_cancel Z.steep_range.1]

def pivot := Z.cut+Z.jump-1
def peak := Z.wide+Z.jump-1
def fee (l : ℕ) := Z.exactFee (Z.pivot-l) + Z.mild*((Z.peak-l)-(Z.pivot-l))

theorem pivot_le : Z.pivot ≤ Z.peak := by have := Z.cut_le; unfold pivot peak; omega
theorem fee_stop {l : ℕ} (hl : Z.peak ≤ l) : Z.fee l = 0 := by
  have := Z.pivot_le
  rw [fee,Nat.sub_eq_zero_of_le hl,Nat.sub_eq_zero_of_le (by omega : Z.pivot ≤ l),
    exact_start _ (Nat.zero_le _),mul_zero,zero_tsub,mul_zero,add_zero]

theorem fee_anti {l l' : ℕ} (h : l ≤ l') : Z.fee l' ≤ Z.fee l := by
  have := Z.pivot_le
  unfold fee exactFee
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (ramp_mono _ _ _ _ (by omega)))
  · exact Nat.mul_le_mul_left _ (by omega)

theorem fee_step (l : ℕ) : Z.fee l ≤ Z.fee (l+1) + Z.steep := by
  have he := Z.pivot_le
  by_cases hp : Z.peak ≤ l
  · rw [Z.fee_stop hp]; omega
  rw [fee,fee]
  by_cases hl : l < Z.pivot
  · rw [show Z.peak-l-(Z.pivot-l) = Z.peak-(l+1)-(Z.pivot-(l+1)) by omega,
      show Z.pivot-l = Z.pivot-(l+1)+1 by omega]
    have := Z.exact_step (Z.pivot-(l+1)); omega
  rw [show Z.pivot-l = 0 by omega,show Z.pivot-(l+1) = 0 by omega,tsub_zero,tsub_zero,
    show Z.peak-l = Z.peak-(l+1)+1 by omega,Nat.mul_succ]
  have := Z.mild_le; omega

theorem fee_small {l : ℕ} (hl : l < Z.cut) :
    Z.fee (l+Z.jump) + 197*(l+1) ≤ Z.fee l + Z.up := by
  have hh := Z.pivot_le
  have he : Z.pivot = Z.cut+Z.jump-1 := rfl
  have hm : Z.pivot-l = (Z.pivot-(l+Z.jump))+Z.jump := by omega
  have hn : Z.peak-l-(Z.pivot-l) = Z.peak-(l+Z.jump)-(Z.pivot-(l+Z.jump)) := by omega
  rw [fee,fee,hn,hm]
  have h₁ := Z.exact_jump (Z.pivot-(l+Z.jump))
  have h₂ := Z.steep_time
  omega

theorem fee_mid {l : ℕ} (hc : Z.cut ≤ l) (hl : l < Z.wide) :
    Z.fee (l+Z.jump) + (196*Z.block+Z.polar) ≤ Z.fee l + Z.up := by
  have he : Z.pivot = Z.cut+Z.jump-1 := rfl
  have hw : Z.peak = Z.wide+Z.jump-1 := rfl
  have hm : Z.pivot-l ≤ Z.jump := by omega
  rw [fee,fee,Nat.sub_eq_zero_of_le (by omega : Z.pivot ≤ l+Z.jump),
    exact_start _ (Nat.zero_le _),mul_zero,zero_add,tsub_zero,Z.exact_start hm]
  have hh : Z.mild*(Z.peak-(l+Z.jump)) + Z.mild*Z.jump =
      Z.mild*(Z.pivot-l) + Z.mild*(Z.peak-l-(Z.pivot-l)) := by
    rw [← mul_add,← mul_add]; congr 1; have := Z.pivot_le; omega
  have h₁ := Nat.mul_le_mul_right (Z.pivot-l) Z.mild_le
  have h₂ := Z.mild_time
  omega

theorem fee_up (l : ℕ) : Z.fee (l+Z.jump) ≤ Z.fee l := by
  have hj := Z.jump_pos
  by_cases hl : Z.wide ≤ l
  · rw [Z.fee_stop (by unfold peak; omega : Z.peak ≤ l+Z.jump)]; omega
  by_cases hc : l < Z.cut
  · have hp : Z.pivot = Z.cut+Z.jump-1 := rfl
    have hh := Z.pivot_le
    rw [fee,fee,show Z.peak-l-(Z.pivot-l) = Z.peak-(l+Z.jump)-(Z.pivot-(l+Z.jump)) by omega,
      show Z.pivot-l = (Z.pivot-(l+Z.jump))+Z.jump by omega]
    have h₁ := Z.exact_jump (Z.pivot-(l+Z.jump))
    have h₂ := Nat.mul_le_mul_right Z.jump Z.steep_range.1
    omega
  · have h := Z.fee_mid (by omega : Z.cut ≤ l) (by omega)
    have hw : Z.up ≤ 196*Z.block+Z.polar := by
      have := Z.up_bounds; unfold block z; omega
    omega

end Param
end AKS701.Stream

/-! ## Stream: Clock -/

/-!
Asymmetric delays. Only tax*i is charged for progression through levels,
not tax*t for all rounds. Buffer is zero sufficiently far above the two
thresholds. It pays the fee's decrease on downward steps, and cannot
decrease on upward steps.
-/
namespace AKS701.Stream
set_option maxHeartbeats 1600000
variable {Z : Param} {d t i l : ℕ}
namespace Param
variable (Z : Param)

def buffer (i l : ℕ) := Z.tax*i+Z.gain*Z.peak-Z.gain*l
def toll (i l : ℕ) := Z.buffer i l+Z.fee l

theorem forward (i l : ℕ) : Z.toll i l ≤ Z.toll (i+14) (l+1) := by
  rw [toll,toll,buffer,buffer,mul_add Z.tax,Nat.mul_succ Z.gain]
  have ht := Z.tax_floor
  by_cases hl : Z.peak ≤ l
  · rw [Z.fee_stop hl]; omega
  have hg := Nat.mul_le_mul_left Z.gain (le_of_not_ge hl)
  have hf := Z.fee_step l
  omega

theorem backward {i i' l l' : ℕ} (hi : i' ≤ i+14) (hl : l+Z.jump ≤ l') :
    Z.buffer i' l' ≤ Z.buffer i l := by
  have ht := Z.tax_time
  have hh := Nat.mul_le_mul_left Z.tax hi
  have hg := Nat.mul_le_mul_left Z.gain hl
  rw [mul_add] at hh hg
  unfold buffer; omega

def level (t i : ℕ) := i+14-digit t i

def slope := 2*Z.down+Z.up+Z.tax
def tailLog := 4*Z.y+3
def fixed := Z.init+Z.fee Z.tailLog+Z.gain*(Z.peak-Z.tailLog)+784*Z.z+12*Z.tax-
    (8*Z.down+4*Z.bias)

end Param

def clock (Z : Param) (d t i : ℕ) :=
  Z.init+Z.down*t+Z.bias*(t+2-i)+Z.toll (Param.level t i) (lc Z d t i).toNat
def send := clock
def fromTop (Z : Param) (d t i : ℕ) :=
  if t = 1 then Z.init else if i = 0 then 0 else clock Z d (t-1) (i-1)
def fromBot (Z : Param) (d t i : ℕ) :=
  if t = 1 then 0 else clock Z d (t-1) (i+1)
def budget (Z : Param) (d : ℕ) := Z.slope*d + Z.fixed

theorem down_time (h : Step Z d t) (_hs : Splits Z d t i) :
    fromTop Z d (t+1) (i+1) = send Z d t i := by
  have := h.start
  rw [fromTop,if_neg (by omega),if_neg (by omega)]; rfl

theorem up_time (h : Step Z d t) (i : ℕ) : fromBot Z d (t+1) i = send Z d t (i+1) := by
  have := h.start
  rw [fromBot,if_neg (by omega)]; rfl

theorem first_large (Z : Param) (hd : 64 ≤ d) : Z.wide ≤ (lc Z d 1 1).toNat := by
  rw [(start_boundary Z hd).2.2,show (d:ℤ)-1 = ↑(d-1:ℕ) by omega,← Nat.cast_mul]
  have := Z.start_width hd; omega

theorem clock_down (ha : On Z d (t+1) (i+1)) :
    clock Z d t i + Z.down ≤ clock Z d (t+1) (i+1) := by
  have hn := active_log ha
  rw [clock,clock,Nat.mul_succ,show t+1+2-(i+1) = t+2-i by omega]
  rcases step_down Z d t i with ⟨he,hd⟩|⟨he,h₁,h₂⟩
  · rw [he, show Param.level (t+1) (i+1) = Param.level t i by unfold Param.level; omega]; omega
  · rw [show (lc Z d (t+1) (i+1)).toNat = (lc Z d t i).toNat+1 by omega,
      show Param.level (t+1) (i+1) = Param.level t i+14 by unfold Param.level; omega]
    have := Z.forward (Param.level t i) (lc Z d t i).toNat; omega

theorem clock_up (ha : On Z d (t+1) i) :
    clock Z d t (i+1)+Z.up ≤ clock Z d (t+1) i ∧
    ((lc Z d (t+1) i).toNat < Z.cut →
     clock Z d t (i+1)+197*((lc Z d (t+1) i).toNat+1) ≤ clock Z d (t+1) i) ∧
    (Z.cut ≤ (lc Z d (t+1) i).toNat → (lc Z d (t+1) i).toNat < Z.wide →
     clock Z d t (i+1)+(196*Z.block+Z.polar) ≤ clock Z d (t+1) i) := by
  let l := (lc Z d (t+1) i).toNat
  have hn := active_log ha
  have hi : i ≤ t+1 := by have := ha.2.1; unfold bot phase at *; omega
  have he : l+Z.jump ≤ (lc Z d t (i+1)).toNat := by
    have := (step_up Z d t i).1; unfold l Param.jump Param.x; omega
  have hb : t+1+2-i = t+2-(i+1)+2 := by omega
  have eq : clock Z d (t+1) i = Z.init+Z.down*t+Z.bias*(t+2-(i+1))+Z.up+
      Z.toll (Param.level (t+1) i) l := by
    rw [clock,hb,Param.up,Nat.mul_succ,mul_add Z.bias]
    unfold l; ring
  have hl : Param.level t (i+1) ≤ Param.level (t+1) i+14 := by
    have := digit_lt (t+1) i; unfold Param.level; omega
  have h₂ := Z.backward hl he
  have h₃ := Z.fee_anti he
  rw [eq,clock]
  unfold Param.toll
  refine ⟨by have := Z.fee_up l; omega,?_,?_⟩
  · intro hc
    have h₁ := Z.fee_small (l := l) hc
    unfold l at *; omega
  · intro hc hw
    have h₁ := Z.fee_mid (l := l) hc hw
    unfold l at *; omega

theorem times (h : Window Z d t) (ha : On Z d t i) :
    fromTop Z d t i + Z.down ≤ clock Z d t i ∧
    fromBot Z d t i + Z.up ≤ clock Z d t i ∧
    (t = 1 → fromTop Z d t i + Z.up ≤ clock Z d t i) ∧
    ((lc Z d t i).toNat < Z.cut →
     fromBot Z d t i + 197*((lc Z d t i).toNat+1) ≤ clock Z d t i) ∧
    (Z.cut ≤ (lc Z d t i).toNat → (lc Z d t i).toNat < Z.wide →
     fromBot Z d t i + (196*Z.block+Z.polar) ≤ clock Z d t i) := by
  have ht := h.start
  by_cases h1 : t = 1
  · subst t
    obtain rfl : i = 1 := by have := start_boundary Z h.large; unfold On at ha; omega
    have := first_large Z h.large
    have := Z.cut_le
    simp only [fromTop,fromBot,if_true,clock,mul_one,Param.up,show 1+2-1 = (2:ℕ) by decide]
    omega
  cases t with
  | zero => omega
  | succ t =>
    rw [fromTop,if_neg h1,fromBot,if_neg h1,Nat.add_sub_cancel]
    obtain ⟨hu,he,hb⟩ := clock_up ha
    refine ⟨?_,hu,fun he => (h1 he).elim,he,hb⟩
    cases i with
    | zero =>
      rw [if_pos rfl,clock,Nat.mul_succ]
      omega
    | succ i =>
      rw [if_neg (by omega),Nat.add_sub_cancel]
      exact clock_down ha

theorem turn_budget (h : Step Z d t) (ha : On Z d t i) (_ : Turns t i) :
    fromTop Z d t i ≤ send Z d t i ∧ fromBot Z d t i ≤ send Z d t i := by
  obtain ⟨hs,hu,_⟩ := times h.toWindow ha
  unfold send; omega

theorem finish_time (hd : 64 ≤ d) (ha : On Z d (finish d) i) :
    clock Z d (finish d) i + 196*(4*Z.z) ≤ budget Z d := by
  obtain ⟨hl,hb,he⟩ := stop_boundary Z hd
  obtain rfl : i = last d := by unfold On at ha; omega
  have hp : (lc Z d (finish d) (last d)).toNat = Z.tailLog := by
    rw [he]; unfold Param.tailLog; omega
  have hd₁ : Z.down*finish d+8*Z.down = 3*(Z.down*d) := by
    rw [mul_comm 8,← mul_add,show finish d+8 = 3*d by unfold finish; omega]; ring
  have hd₂ : Z.bias*(finish d+2-last d)+4*Z.bias = 2*(Z.bias*d) := by
    rw [mul_comm 4,← mul_add,show finish d+2-last d+4 = 2*d by unfold finish last; omega]; ring
  have hd₃ : Z.tax*Param.level (finish d) (last d) ≤ Z.tax*d + 12*Z.tax := by
    rw [mul_comm 12,← mul_add]
    exact Nat.mul_le_mul_left _ (by unfold Param.level last; omega)
  have hs : Z.slope*d = 3*(Z.down*d)+2*(Z.bias*d)+Z.tax*d := by
    rw [Param.slope,Param.up]; ring
  rw [clock,hp,Param.toll,Param.buffer,budget,hs,Param.fixed,Nat.mul_sub Z.gain]
  omega

end AKS701.Stream

/-! ## Stream: Rates -/

/-!
Absolute error units.  Eight bulk units make μ/128; eight thin units
make εμ. Heights carries the decay proofs, including the square-root
factor in the fast test. This file converts the tests to packet budgets.
-/
namespace AKS701.Stream
open Law Real
noncomputable section
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 400

namespace Param
variable (Z : Param)

def r0 := dy (2*Z.z)
def bulk := Z.r0^2/32768
def thin := Z.r0^3/4096
def V : ℝ := 2^(liftBits Z.h)

theorem r0_pos : 0 < Z.r0 := dy_pos _
theorem r0_le : Z.r0 ≤ 1 := by
  apply (dy_anti (by omega : 0 ≤ 2*Z.z)).trans
  norm_num [dy]
  exact le_rfl
theorem V_one : 1 ≤ Z.V := one_le_pow₀ (by norm_num)
theorem V_pos : 0 < Z.V := lt_of_lt_of_le zero_lt_one Z.V_one
theorem V_cover (hv : liftBits Z.h = (8*Z.h+8)/9) : 1 ≤ Z.V^9 * Z.r0 := by
  rw [V,← pow_mul,r0]
  calc
    1 = (2:ℝ)^(2*Z.z) * dy (2*Z.z) := (dy_cancel _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by unfold z; omega)) (dy_pos _).le
theorem bulk_pos : 0 < Z.bulk := by have := Z.r0_pos; unfold bulk; positivity
theorem thin_pos : 0 < Z.thin := by have := Z.r0_pos; unfold thin; positivity
theorem thin_le : Z.thin ≤ Z.bulk := by
  have hr : Z.r0 ≤ 1/8 := by
    exact (dy_anti (by have := Z.large; omega : 3 ≤ 2*Z.z)).trans (by norm_num [dy])
  have := mul_le_mul_of_nonneg_left hr (sq_nonneg Z.r0)
  unfold thin bulk
  linarith [sq_nonneg Z.r0]
theorem thin_dy : Z.thin^2 = dy (12*Z.z+24) := by
  unfold thin r0
  rw [div_pow,← pow_mul]
  have hx : ∀ i j : ℕ, dy i^j = dy (i*j) := fun i j => by
    unfold dy; rw [pow_mul,div_pow,one_pow]
  rw [hx,show 2*Z.z*6 = 12*Z.z by omega,dy_add]
  norm_num [dy]
  ring
theorem mu_dy : Z.mu = Z.r0^2/32 := by
  rw [mu,g,r0,dy]; push_cast
  rw [div_pow,← pow_mul,one_pow,pow_succ,show 2*Z.z*2 = 4*Z.z by omega]
  field_simp
  ring
theorem eps_dy : Z.eps = Z.r0/16 := by
  rw [eps,r,r0,dy]; push_cast
  rw [← pow_mul,mul_comm Z.z 2]; field_simp
theorem small_volume {m c : ℕ} (h : 8*Z.b*m ≤ c) :
    (m:ℝ) ≤ 2*Z.r0*c := by
  have hb : (8*(Z.b:ℝ)) * (2*Z.r0) = 1 := by
    rw [b,r0,dy]; push_cast
    rw [← mul_assoc,mul_right_comm (8:ℝ) _ 2,mul_comm (8*2:ℝ),
      show (8*2:ℝ) = 2^4 by norm_num,← pow_add,show Z.x+4 = 2*Z.z by
        have := Z.y_eq; unfold x; omega]
    exact dy_cancel _
  have hp : (0:ℝ) < Z.b := by exact_mod_cast Nat.zero_lt_of_lt Z.b_gt
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8*Z.b by positivity)
  rw [← mul_assoc (8*(Z.b:ℝ)) (2*Z.r0),hb,one_mul]; exact_mod_cast h

theorem rate_full : θ₀^Z.full ≤ Z.bulk/32 := by
  apply Z.card.full_ok.trans
  have he : dy (16*Z.h) = Z.r0^2 := by
    rw [sq,r0,← dy_add]; congr 1; unfold z; omega
  rw [dy_add,he,bulk,show dy 20 = 1/1048576 by norm_num [dy]]
  exact le_of_eq (by ring)

theorem rate_polar : φ₀^Z.polar ≤ Z.bulk/8 := by
  apply Z.card.order_ok.trans
  have he : dy (16*Z.h) = Z.r0^2 := by
    rw [sq,r0,← dy_add]; congr 1; unfold z; omega
  rw [dy_add,he,bulk,show dy 18 = 1/262144 by norm_num [dy]]
  exact le_of_eq (by ring)

theorem rate_fast :
    θ₀^Z.fast * Z.V * √(3*((Z.h:ℝ)+5)) ≤ Z.r0/32768 := by
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right Z.card.short_ok Z.V_pos.le).trans
  rw [show shortBits Z.h = 2*Z.z+15+liftBits Z.h by unfold shortBits z; omega,dy_add,dy_add,V,
    mul_assoc, mul_comm (dy (liftBits Z.h)), dy_cancel, mul_one, r0,
    show dy 15 = 1/32768 by norm_num [dy]]
  exact le_of_eq (by ring)

theorem rate_fast_bulk : θ₀^Z.fast ≤ Z.r0/1048576 := by
  have hx : 0 ≤ θ₀ := by norm_num [θ₀]
  have hh : 1 ≤ √(3*((Z.h:ℝ)+5)) := Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) Z.h])
  have hv : (32:ℝ) ≤ Z.V := by
    have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by have := Z.base; have := lift_spec Z.h; omega : 5 ≤ liftBits Z.h)
    exact (by norm_num : (32:ℝ) ≤ 2^5).trans ht
  have hp := (le_mul_of_one_le_right (mul_nonneg (show 0 ≤ θ₀^Z.fast by positivity) Z.V_pos.le) hh).trans Z.rate_fast
  linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ θ₀^Z.fast by positivity)]

end Param
end
end AKS701.Stream

/-! ## Stream: Guards -/

/-! Directed deficits and exact guard identities, with arbitrary radix. -/
namespace AKS701.Stream
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000

instance (Z : Param) : NeZero Z.b := ⟨(Nat.zero_lt_of_lt Z.b_gt).ne'⟩
def Param.hi (Z : Param) : Fin Z.b := ⟨Z.b-1,by have := Z.b_gt; omega⟩
theorem Param.hi_val (Z : Param) : Z.hi.val+1 = Z.b := by
  have := Z.b_gt; unfold hi; simp; omega
theorem Param.ne_hi (Z : Param) : 0 ≠ Z.hi := by
  intro e; have := Z.hi_val; rw [← e,Fin.val_zero] at this
  have := Z.b_gt; omega

def west {k : ℕ} {α : Type} [AddCommMonoid α] (f : Fin k → α) (j : ℕ) := ∑ i ∈ before k j, f i
def east {k : ℕ} {α : Type} [AddCommMonoid α] (f : Fin k → α) (j : ℕ) := ∑ i ∈ after k j, f i
theorem sums {k : ℕ} {α : Type} [AddCommMonoid α] (f : Fin k → α) (j : ℕ) :
    west f j + east f j = ∑ i, f i := before_after f j

abbrev Node (Z : Param) := List (Fin Z.b)
variable {Z : Param}
variable {d t i j : ℕ} {x : Node Z}

def base (d : ℕ) : Node Z → ℕ
  | [] => 0
  | h::x => base d x + h.val*span Z d (x.length+1)

def edge (d : ℕ) (e : Fin Z.b) : ℕ → Node Z → ℕ
  | _, [] => 0
  | t, h::x => if h = e ∧ first Z d t ≤ x.length then
      edge d e (t-1) x + cap Z d (t-1) x.length / Z.g else 0

def gap (d t : ℕ) (x : Node Z) := edge d 0 t x + edge d Z.hi t x
def fringe (Z : Param) (d t i : ℕ) := if first Z d (t+1) ≤ i then cap Z d t i / Z.g else 0
def lower (d t : ℕ) (x : Node Z) := base d x + edge d 0 t x
def upper (d t : ℕ) (x : Node Z) := base d x + span Z d x.length - edge d Z.hi t x

def border (d t : ℕ) (x : Node Z) (j : ℕ) :=
  base d x + j*span Z d (x.length+1) + (if j = 0 then edge d 0 t (0::x) else 0)
    - (if j = Z.b then edge d Z.hi t (Z.hi::x) else 0)

theorem edge_top (e : Fin Z.b) (h : x.length ≤ first Z d t) : edge d e t x = 0 := by
  cases x with
  | nil => rfl
  | cons j x => rw [edge,if_neg (by simp only [List.length_cons] at h; omega)]

theorem gap_top (h : x.length ≤ first Z d t) : gap d t x = 0 := by
  rw [gap,edge_top _ h,edge_top _ h,zero_add]

theorem fringe_exact (ha : On Z d t i) (h : first Z d (t+1) ≤ i) :
    Z.g*fringe Z d t i = cap Z d t i := by
  have hl := guard_floor ha h
  have := Z.y_eq
  rw [fringe,if_pos h]
  exact Nat.mul_div_cancel' (pow_dvd_pow 2 (by omega : 4*Z.z+1 ≤ (lc Z d t i).toNat))

theorem fringe_le (Z : Param) (d t i : ℕ) : Z.g*fringe Z d t i ≤ cap Z d t i := by
  unfold fringe; split
  · exact Nat.mul_div_le _ _
  · simp

theorem fringe_spec (ha : On Z d t i) :
    fringe Z d t i = 0 ∨ Z.g*fringe Z d t i = cap Z d t i := by
  by_cases h : first Z d (t+1) ≤ i
  · exact Or.inr (fringe_exact ha h)
  · exact Or.inl (if_neg h)

theorem fringe_zero (ha : On Z d t i) (hi : 0 < i) (hf : fringe Z d t i = 0) :
    cap Z d t i ≤ Z.g := by
  have h : i < first Z d (t+1) := by
    by_contra! h
    have he := fringe_exact ha h
    rw [hf,mul_zero] at he
    exact (cap_pos Z d t i).ne he
  have hl := guard_ceiling ha hi h
  have := Z.y_eq
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (lc Z d t i).toNat ≤ 4*Z.z+1)

theorem edge_send (_ha : On Z d t x.length) (e h : Fin Z.b) :
    edge d e (t+1) (h::x) = if h = e then edge d e t x + fringe Z d t x.length else 0 := by
  rw [edge,Nat.add_sub_cancel,fringe]
  by_cases h' : first Z d (t+1) ≤ x.length
  · simp [h']
  have hx : x.length ≤ first Z d t := by
    have hv := (first_spec Z d (t+1)).2.2 (first Z d t+1)
      (by have := (first_spec Z d t).1; omega)
      (by have := step_down Z d t (first Z d t); have := (first_spec Z d t).2.1; omega)
    omega
  simp [h',edge_top _ hx]

theorem Window.previous (h : Window Z d (t+1)) (ht : 1 ≤ t) : Step Z d t :=
  ⟨⟨h.large,ht,Nat.le_of_succ_le h.stop⟩,h.stop⟩

theorem Window.parent (h : Window Z d t) (ha : On Z d t (i+1)) (hi : first Z d t ≤ i) :
    ∃ u, t = u+1 ∧ Step Z d u ∧ Splits Z d u i := by
  have ht : 1 < t := by
    have hs := start_boundary Z h.large
    have := h.start
    by_contra! h'
    obtain rfl : t = 1 := by omega
    unfold On at ha; omega
  cases t with
  | zero => omega
  | succ t =>
    have hh := h.previous (by omega)
    exact ⟨t,rfl,hh,(hh.receives ha).resolve_right (by omega)⟩

theorem Window.gap_wt (h : Window Z d t) (ha : On Z d t x.length) :
    Z.g*gap d t x ≤ wt Z d t x.length := by
  induction x generalizing t with
  | nil => simp [gap,edge]
  | cons j x ih =>
    by_cases hi : first Z d t ≤ x.length
    · obtain ⟨u,rfl,hu,hs⟩ := h.parent (by simpa using ha) hi
      have hb := ih hu.toWindow hs.1
      have hf := fringe_le Z d u x.length
      rw [List.length_cons,(down_cap hs.1).2.2,gap,edge_send hs.1,edge_send hs.1]
      rw [gap,mul_add] at hb
      by_cases h0 : j = 0
      · subst j; rw [if_pos rfl,if_neg Z.ne_hi,add_zero,mul_add]; omega
      · rw [if_neg h0,zero_add]
        split
        · rw [mul_add]; omega
        · simp
    · rw [gap_top (by simp only [List.length_cons]; omega)]; simp

theorem Window.gap_le (h : Window Z d t) (ha : On Z d t x.length) :
    Z.g*gap d t x ≤ 27*cap Z d t x.length :=
  (h.gap_wt ha).trans (wt_bounds _ _ _ _).2

theorem edge_decrease (h : Window Z d t) (h' : Window Z d (t+2)) (ha : On Z d t x.length)
    (hb : On Z d (t+2) x.length) (e : Fin Z.b) (he' : e = 0 ∨ e = Z.hi) :
    edge d e (t+2) x ≤ edge d e t x := by
  cases x with
  | nil => exact le_rfl
  | cons j x =>
    by_cases hj : j = e
    · subst j
      by_cases hi : first Z d t ≤ x.length
      · obtain ⟨u,rfl,hu,hs⟩ := h.parent (by simpa using ha) hi
        have he := fringe_exact hs.1 hi
        have hl := h'.gap_le hb
        have hc := two_cap hb
        have hp : 54 ≤ Z.b := by have := Z.b_min; omega
        rw [List.length_cons] at hc hl
        have hd := (down_cap hs.1).2.1
        have hle : edge d e (u+1+2) (e::x) ≤ gap d (u+1+2) (e::x) := by
          rcases he' with rfl|rfl <;> unfold gap <;> omega
        rw [edge_send hs.1,if_pos rfl]
        apply hle.trans
        apply le_trans _ (Nat.le_add_left _ _)
        apply Nat.le_of_mul_le_mul_left _ Z.g_pos
        rw [he]
        have := Nat.mul_le_mul_right (cap Z d (u+1+2) (x.length+1)) hp
        omega
      · have hm := (move_boundary Z d h.start).2.2.1
        rw [edge_top _ (by simp only [List.length_cons]; omega)]; omega
    · simp [edge,hj]

theorem gap_prefix (ha : On Z d t x.length) (hj : j ≤ Z.b) :
    west (fun k => gap d (t+1) (k::x)) j =
      (if j = 0 then 0 else edge d 0 t x + fringe Z d t x.length) +
      (if j = Z.b then edge d Z.hi t x + fringe Z d t x.length else 0) := by
  have := Z.hi_val
  simp only [west,gap,edge_send ha,sum_add_distrib,sum_ite_eq',before,mem_filter,mem_univ,
    true_and,Fin.val_zero]
  split_ifs <;> omega

theorem gap_sum (ha : On Z d t x.length) :
    (∑ j : Fin Z.b, gap d (t+1) (j::x)) = gap d t x + 2*fringe Z d t x.length := by
  have he := gap_prefix ha (j := Z.b) le_rfl
  simp only [west,before_full,NeZero.ne Z.b,if_false,if_true] at he
  rw [he,gap]; omega

end
end AKS701.Stream

/-! ## Stream: Intake -/

/-!
The concentration tolerance is absolute: thin times the capacity, not
thin times the actual number of wires. Thus even a very short nonempty
arrival can use the floor quotient, with no padding by artificial bits.
-/
namespace AKS701.Stream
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
      have := Z.limits
      omega
    have hb' : 200000*((↑(a+Z.block:ℕ):ℝ)+2) ≤ (2:ℝ)^(36+Z.h/64) := by exact_mod_cast hb
    apply (mul_le_mul_of_nonneg_right hb' (by positivity : (0:ℝ) ≤ 2^a)).trans
    rw [Z.thin_dy,dy,← mul_div_assoc,le_div_iff₀ (by positivity),mul_one,
      ← pow_add,← pow_add,show 36+Z.h/64+a+(12*Z.z+24) = a+Z.block by unfold Param.block; omega]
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
end AKS701.Stream

/-! ## Stream: Readout -/

/-!
# Local interface and arbitrary-radix readout

A Build already enforces
comparison depth, fixed wiring and simultaneous correctness on all rank
permutations. E counts low keys following the correct prefix. The local
hypothesis does not include any outer calendar or routing assumptions.
-/
namespace AKS701.Stream
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000
variable {Z Q : Param} {d t i j k n c F : ℕ}

def Param.twice (Z : Param) : Param := standard (2*Z.h) (by have := Z.base; omega)

theorem Param.twice_z (Z : Param) : Z.twice.z = 2*Z.z := by unfold twice z standard; dsimp; omega
def E (p : Input n) (b : ℕ) (y : Packet n) := low p b (y.drop (low p b y))
def middle (y : Packet n) (F : ℕ) := piece y F (y.length-2*F)

def Rare (Q : Param) (c : ℕ) (M N : Data n) :=
  ∀ (p : Input n) (b : ℕ),
    ((low p b M:ℝ) ≤ Q.mu*c → (low p b N:ℝ) ≤ Q.eps*low p b M) ∧
    ((high p b M:ℝ) ≤ Q.mu*c → (high p b N:ℝ) ≤ Q.eps*high p b M)
structure Local (Q : Param) (c F : ℕ) (y : Packet n) : Prop where
  bulk : ∀ p b, (E p b y : ℝ) ≤ Q.mu*c/64
  ends : 0 < F → Rare Q c (y : Data n) (↑(middle y F) : Data n)

theorem low_cut (p : Input n) (b : ℕ) (y : Packet n) (j : ℕ) :
    low p b (y.drop j) ≤ E p b y + (low p b y - j) := by
  let a := low p b y
  unfold E
  change low p b (y.drop j) ≤ low p b (y.drop a) + (a-j)
  rcases le_total j a with h|h
  · have hd : (↑(y.drop j):Data n) =
        (↑((y.drop j).take (a-j)):Data n) + (↑(y.drop a):Data n) := by
      have e := List.take_append_drop (a-j) (y.drop j)
      rw [List.drop_drop,Nat.add_sub_of_le h] at e
      rw [Multiset.coe_add,e]
    have hl := low_le p b ((y.drop j).take (a-j))
    rw [Multiset.coe_card,List.length_take] at hl
    rw [hd,low_add]; omega
  · have hd : (↑(y.drop a):Data n) =
        (↑((y.drop a).take (j-a)):Data n) + (↑(y.drop j):Data n) := by
      have e := List.take_append_drop (j-a) (y.drop a)
      rw [List.drop_drop,Nat.add_sub_of_le h] at e
      rw [Multiset.coe_add,e]
    rw [hd,low_add]; omega

theorem Local.cuts {y : Packet n} (h : Local Q c F y) (p : Input n) (b j : ℕ)
    (hj : j ≤ y.length) :
    (low p b (y.drop j):ℝ) ≤ Q.mu*c/64 + ((low p b y - j:ℕ):ℝ) ∧
    (high p b (y.take j):ℝ) ≤ Q.mu*c/64 + ((j - low p b y:ℕ):ℝ) := by
  have hl := low_cut p b y j
  have hh := low_high p b (y.take j)
  rw [Multiset.coe_card,List.length_take,min_eq_left hj] at hh
  have hd : low p b (y.take j) + low p b (y.drop j) = low p b y := by
    rw [← low_add, Multiset.coe_add,List.take_append_drop]
  have hu : high p b (y.take j) ≤ E p b y + (j - low p b y) := by omega
  constructor
  · have := Nat.cast_le (α := ℝ) |>.mpr hl
    rw [Nat.cast_add] at this
    exact this.trans (add_le_add (h.bulk p b) le_rfl)
  · have := Nat.cast_le (α := ℝ) |>.mpr hu
    rw [Nat.cast_add] at this
    exact this.trans (add_le_add (h.bulk p b) le_rfl)

theorem ordered_local {y : Packet n} (ho : Ordered y) (hf : F = 0 ∨ Q.g*F = c)
    (hl : 2*F ≤ y.length) : Local Q c F y := by
  have hm := Q.mu_pos
  constructor
  · intro p b; rw [E,ho.drop_low,Nat.sub_self,Nat.cast_zero]; positivity
  intro hF
  have he : (Q.g:ℝ)*F = c := by exact_mod_cast hf.resolve_left hF.ne'
  have hq : Q.mu*c ≤ (F:ℝ) := by
    rw [← he,Param.mu]; have := Q.real_g; field_simp; linarith [Nat.cast_nonneg (α := ℝ) F]
  intro p b
  have hm' : (↑(y.drop F):Data n) = (↑(middle y F):Data n) + (↑(y.drop (y.length-F)):Data n) := by
    have e := List.take_append_drop (y.length-2*F) (y.drop F)
    rw [List.drop_drop,show F+(y.length-2*F) = y.length-F by omega] at e
    rw [Multiset.coe_add,middle,piece,e]
  have hu : (↑(y.take (y.length-F)):Data n) = (↑(y.take F):Data n) + (↑(middle y F):Data n) := by
    rw [middle,piece,Multiset.coe_add,← List.take_add]; congr 2; omega
  have := Q.eps_pos
  constructor
  · intro h
    have hb : low p b y ≤ F := by exact_mod_cast h.trans hq
    have hz := ho.drop_low p b F
    rw [hm',low_add] at hz
    rw [show low p b (middle y F) = 0 by omega,Nat.cast_zero]; positivity
  · intro h
    have hb : high p b y ≤ F := by exact_mod_cast h.trans hq
    have hz := ho.take_high p b (Nat.sub_le y.length F)
    have ht := low_high p b y
    rw [Multiset.coe_card] at ht
    rw [hu,high_add] at hz
    rw [show high p b (middle y F) = 0 by omega,Nat.cast_zero]; positivity

structure Out (Z : Param) (n : ℕ) where
  up : Data n
  dn : Fin Z.b → Data n

def Out.down (v : Out Z n) := ∑ i, v.dn i
def Out.all (v : Out Z n) := v.up + v.down

def Accuracy (v : Out Z n) (F : ℕ) (B : ℝ) : Prop :=
  ∀ (p : Input n) (b j : ℕ), j ≤ Z.b →
    (low p b (east v.dn j):ℝ) ≤ B + ((low p b v.all - (F+(west v.dn j).card):ℕ):ℝ) ∧
    (high p b (west v.dn j):ℝ) ≤ B + (((F+(west v.dn j).card) - low p b v.all:ℕ):ℝ)

structure CutOutput (v : Out Z n) (Q : Param) (c F : ℕ) (l : Fin Z.b → ℕ) (small : Prop) : Prop where
  size : ∀ i, (v.dn i).card = l i
  upSize : v.up.card = 2*F
  ordered : small → ∀ i, Sliced 1 (v.dn i)
  accurate : Accuracy v F (Q.mu*c/64)
  escape : 0 < F → Rare Q c v.all v.down

theorem readout {y : Packet n} {small : Prop} (hb : Local Q c F y)
    (ho : small → Ordered y) (l : Fin Z.b → ℕ) (hs : F+(∑ i, l i)+F = y.length) :
    ∃ v : Out Z n, v.all = ↑y ∧ CutOutput v Q c F l small := by
  let a := y.length-F
  let b (j : ℕ) := F+pos l j
  let head (i : ℕ) := (↑(y.take i) : Data n)
  let rest (i : ℕ) := (↑(y.drop i) : Data n)
  let v : Out Z n := ⟨head F + rest a,fun i => ↑(piece y (b i.val) (l i))⟩
  have join (j) : head j + rest j = ↑y := by rw [Multiset.coe_add,List.take_append_drop]
  have endb : b Z.b = a := by unfold b a; rw [pos_full,← hs,Nat.add_sub_cancel]
  have step (i : Fin Z.b) : b (i.val+1) = b i.val + l i := by unfold b; rw [pos_step,add_assoc]
  have fit (j) : b j ≤ y.length := by have := pos_le l j; unfold b; omega
  have front_eq (j : ℕ) (hj : j ≤ Z.b) : head F + west v.dn j = head (b j) := by
    have h := telescope (fun z => head (b z)) v.dn (fun i => by
      change head (b i.val) + ↑(piece y (b i.val) (l i)) = head (b (i.val+1))
      dsimp only [head]
      rw [step,piece,Multiset.coe_add,← List.take_add]) hj
    simpa only [b,pos_zero,add_zero,west] using h
  have all_eq : head F + v.down = head a := by
    simpa only [west,before_full,endb,Out.down] using front_eq Z.b le_rfl
  have eq : v.all = ↑y := by
    rw [Out.all,show v.up = head F + rest a from rfl,add_right_comm,all_eq,join]
  have rest_eq (j : ℕ) (hj : j ≤ Z.b) : east v.dn j + rest a = rest (b j) := by
    apply add_left_cancel (a := head (b j))
    rw [join,← front_eq j hj,← add_assoc,add_assoc (head F),sums]
    exact (congrArg (· + rest a) all_eq).trans (join _)
  have eqs : v.down = (↑(middle y F):Data n) := by
    apply add_left_cancel (a := head F)
    rw [all_eq]; dsimp only [head]
    rw [middle,piece,Multiset.coe_add,← List.take_add,
      show F+(y.length-2*F) = a by unfold a; omega]
  refine ⟨v,eq,?_,?_,?_,?_,?_⟩
  · intro i
    have h := fit (i.val+1); rw [step] at h
    change (↑(piece y (b i.val) (l i)) : Data n).card = _
    rw [Multiset.coe_card,piece,List.length_take,List.length_drop]; omega
  · change (head F + rest a).card = _
    dsimp only [head,rest]
    rw [Multiset.card_add,Multiset.coe_card,Multiset.coe_card,List.length_take,List.length_drop]
    unfold a; omega
  · intro hl i; exact Sliced.one (piece_order (ho hl) _ _)
  · intro p u j hj
    have hm := congrArg Multiset.card (front_eq j hj)
    dsimp only [head] at hm
    rw [Multiset.card_add,Multiset.coe_card,Multiset.coe_card,List.length_take,List.length_take,
      min_eq_left (show F ≤ y.length by omega),min_eq_left (fit j)] at hm
    rw [hm,eq]
    obtain ⟨h1,h2⟩ := hb.cuts p u _ (fit j)
    change (low p u (rest (b j)):ℝ) ≤ _ at h1
    change (high p u (head (b j)):ℝ) ≤ _ at h2
    rw [← rest_eq j hj,low_add] at h1
    rw [← front_eq j hj,high_add] at h2
    exact ⟨(Nat.cast_le.mpr (Nat.le_add_right _ _)).trans h1,
      (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans h2⟩
  · rw [eq,eqs]; exact hb.ends

end
end AKS701.Stream

/-! ## Stream: Reserve -/

/-! The same fixed reserve argument with the new precision parameter.
It applies to all binary words, even though the two parts of a packet
are wired at different times. -/
namespace AKS701.Stream
open Circuit Finset
open Wave (Positions wrong pop pattern rotate rotate_compl fringeSet inner trim dual equal_errors
  mem_inner reserve trim_mono dual_mono fringe_card protect wrong_move escape_move
  mask wrong_mask full_low full_high section_inner low_section high_section pattern_card)
noncomputable section
set_option maxHeartbeats 1200000
variable {Z : Param} {m n k c F : ℕ} {f : Positions m → Positions m}

structure Approx (Z : Param) (c : ℕ) (f : Positions m → Positions m) : Prop where
  bulk : ∀ s, (wrong (f s):ℝ) ≤ Z.mu*c/128
  sparse : ∀ s, (pop s:ℝ) ≤ 2*(Z.mu*c) → (wrong (f s):ℝ) ≤ Z.eps*(Z.mu*c)


theorem eps_le (Z : Param) : Z.eps ≤ 1/512 := by
  have hr : (8:ℝ) ≤ Z.r := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by have := Z.large; omega : 3 ≤ Z.z) :
      2^3 ≤ Z.r)
  rw [Param.eps]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem Approx.thin (h : Approx Z c f) (hm : Monotone f) (hc : ∀ s, #(f s) = #s)
    (hk : k = ⌊2*(Z.mu*c)⌋₊) :
    ∃ J : Positions m, (#J:ℝ) ≤ 2*(Z.eps*(Z.mu*c)) ∧
      ∀ s : Positions m, (#s:ℝ) ≤ Z.mu*c →
        (#(trim k f s \ J):ℝ) ≤ Z.eps*#s ∧
        (#(trim k (dual f) s \ J):ℝ) ≤ Z.eps*#s := by
  have hb := mul_nonneg Z.mu_pos.le (Nat.cast_nonneg (α := ℝ) c)
  have h1 (s : Positions m) (hs : (#s:ℝ) ≤ 2*(Z.mu*c)) :
      (#(trim k f s):ℝ) ≤ Z.eps*(Z.mu*c) := by
    have hw : #s ≤ k := by rw [hk]; exact Nat.le_floor hs
    apply le_trans _ (h.sparse s ((Nat.cast_le.mpr (min_le_left _ _)).trans hs))
    apply Nat.cast_le.mpr
    apply card_le_card
    apply inter_subset_inter (Subset.refl _)
    intro i hi
    rw [mem_inner] at hi
    simp only [after,mem_filter,mem_univ,true_and,hc]
    omega
  have h2 (s : Positions m) (hs : (#s:ℝ) ≤ 2*(Z.mu*c)) :
      (#(trim k (dual f) s):ℝ) ≤ Z.eps*(Z.mu*c) := by
    have hw : #s ≤ k := by rw [hk]; exact Nat.le_floor hs
    have ht : pop sᶜ ≤ #s := by
      rw [pop,card_compl,Fintype.card_fin]; omega
    apply le_trans _ (h.sparse sᶜ ((Nat.cast_le.mpr ht).trans hs))
    rw [← equal_errors]
    apply Nat.cast_le.mpr
    apply card_le_card
    apply inter_subset_inter (Subset.refl _)
    intro i hi
    rw [mem_inner] at hi
    simp only [before,mem_filter,mem_univ,true_and,hc,card_compl,Fintype.card_fin]
    omega
  obtain ⟨A,ha,ha'⟩ := reserve _ (trim_mono k hm) hb Z.eps_pos.le h1
  obtain ⟨B,hb,hb'⟩ := reserve _ (trim_mono k (dual_mono hm)) hb Z.eps_pos.le h2
  refine ⟨A ∪ B,?_,?_⟩
  · have hh : (#(A ∪ B):ℝ) ≤ (#A:ℝ) + (#B:ℝ) := by exact_mod_cast card_union_le A B
    linarith
  · intro s hs
    exact ⟨(Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff (Subset.refl _) subset_union_left))).trans
      (ha' s hs),(Nat.cast_le.mpr (card_le_card
      (sdiff_subset_sdiff (Subset.refl _) subset_union_right))).trans (hb' s hs)⟩

structure Fixed (Z : Param) (c F : ℕ) (f : Positions m → Positions m) : Prop where
  bulk : ∀ s, (wrong (f s):ℝ) ≤ Z.mu*c/64
  ends : 0 < F → ∀ s : Positions m, (#s:ℝ) ≤ Z.mu*c →
    (#(trim F f s):ℝ) ≤ Z.eps*#s ∧ (#(trim F (dual f) s):ℝ) ≤ Z.eps*#s

theorem Approx.repair (h : Approx Z c f) (hm : Monotone f) (hc : ∀ s, #(f s) = #s)
    (hf : F = 0 ∨ Z.g*F = c) (hfit : 2*F ≤ m) :
    ∃ π : Equiv.Perm (Fin m), Fixed Z c F (fun s => rotate π (f s)) := by
  let B := Z.mu*c
  have hb : 0 ≤ B := mul_nonneg Z.mu_pos.le (Nat.cast_nonneg _)
  have hr := mul_le_mul_of_nonneg_right (eps_le Z) hb
  by_cases h0 : F = 0
  · refine ⟨Equiv.refl _,?_,fun hh => (hh.ne' h0).elim⟩
    intro s
    have e : rotate (Equiv.refl _) (f s) = f s := by ext; simp
    rw [e]; have := h.bulk s; unfold B at *; linarith
  have he : (F:ℝ) = 16*B := by
    have hg : (Z.g:ℝ)*F = c := by exact_mod_cast hf.resolve_left h0
    unfold B
    rw [Param.mu,← hg]; have := Z.real_g; field_simp
  let k := ⌊2*B⌋₊
  have hle : (k:ℝ) ≤ 2*B := Nat.floor_le (by positivity)
  have hfk : k ≤ F := by exact_mod_cast (show (k:ℝ) ≤ F by linarith)
  obtain ⟨J,hj,hj'⟩ := h.thin hm hc (k := k) rfl
  have hi : fringeSet m k ⊆ fringeSet m F := by
    intro i hx
    simp only [fringeSet,mem_union,before,after,mem_filter,mem_univ,true_and] at hx ⊢; omega
  have hf' : #(fringeSet m k ∪ J) ≤ #(fringeSet m F) := by
    apply (card_union_le _ _).trans
    rw [fringe_card (by omega : 2*k ≤ m),fringe_card hfit]
    have he' : 2*(k:ℝ)+(#J:ℝ) ≤ 2*(F:ℝ) := by change (#J:ℝ) ≤ 2*(Z.eps*B) at hj; linarith
    exact_mod_cast he'
  obtain ⟨π,hπ,W,hw,hw'⟩ := protect _ _ _ hi hf'
  refine ⟨π,?_,?_⟩
  · intro s
    have he' : (wrong (rotate π (f s)):ℝ) ≤ (wrong (f s):ℝ) + (#W:ℝ) := by
      exact_mod_cast wrong_move hw' (f s)
    have hw'' : (#W:ℝ) ≤ 2*(#J:ℝ) := by exact_mod_cast hw
    have := h.bulk s
    unfold B at *
    linarith
  · intro _ s hs
    obtain ⟨hl,hu⟩ := hj' s hs
    constructor
    · exact (Nat.cast_le.mpr (escape_move (f s) hπ)).trans hl
    · simp only [trim,dual,rotate_compl]
      exact (Nat.cast_le.mpr (escape_move ((f sᶜ)ᶜ) hπ)).trans hu


theorem Fixed.transfer {S : ComparatorNetwork m} {e : Equiv.Perm (Fin m)}
    (h : Fixed Z c F (pattern S e)) (x y : Fin m → Key n) (hf : 2*F ≤ m)
    (he : ∀ p b, mask p b y = pattern S e (mask p b x)) :
    Local Z c F (List.ofFn y) := by
  constructor
  · intro p b; rw [show E p b (List.ofFn y) = Wave.E p b (List.ofFn y) from rfl,wrong_mask,he]; exact h.bulk _
  intro hF p b
  rw [show middle (List.ofFn y) F = Wave.middle (List.ofFn y) F from rfl,full_low,full_high,section_inner y hf,low_section,high_section,he]
  have hh : #(pattern S e (mask p b x))ᶜ = #(mask p b x)ᶜ := by
    rw [card_compl,card_compl,pattern_card]
  rw [hh,pattern_card]
  constructor
  · intro hs; exact (h.ends hF _ hs).1
  · intro hs
    have ht := (h.ends hF _ hs).2
    simpa only [trim,dual,compl_compl] using ht

end
end AKS701.Stream

/-! ## Stream: Grouped -/

/-!
# Grouped precision with the minimum compression potential

The short tree pays 8h + min(ceil(8h/9),ceil(21h/25)+5) + 15 bits and a square-root
loss. Use the upper endpoints proved in BitPrices.lean. Exchange many
bits at once, rounding once per height. The validation for each concrete
schedule consists entirely of natural-number comparisons.
-/
namespace AKS701.Stream.Grouped
open Law Real
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 68000

theorem compression : θ₀^10215775498537319 ≤ dy 1000000000000000 := by
  apply (AKS701.Grouped.comp_iff _ _).mp
  push_cast
  linarith only [AKS701.Grouped.comp_price.2]

theorem ordering : φ₀^3684240034975649 ≤ dy 1000000000000000 := by
  apply (AKS701.Grouped.ord_iff _ _).mp
  push_cast
  linarith only [AKS701.Grouped.ord_price.2]

theorem exchange {x : ℝ} {j k a r : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hk : 0 < k) (rate : x^j ≤ dy k) (h : j*r ≤ a*k) : x^a ≤ dy r := by
  apply le_of_pow_le_pow_left₀ hk.ne' (dy_pos _).le
  rw [← pow_mul,← dy_mul,mul_comm r k]
  apply (pow_le_pow_of_le_one hx hx' h).trans
  rw [pow_mul,dy_mul]
  exact pow_le_pow_left₀ (by positivity) rate _

/-- v controls the precision used to pay for the square root. The
scale 2^r is an upper bound on (3(h+5))^v, not on 3(h+5) itself. -/
theorem short_test {h f v r : ℕ} (hv : 0 < v)
    (hr : (3*(h+5))^v ≤ 2^r)
    (hf : 10215775498537319*((shortBits h)*(2*v)+r) ≤ f*(2*v)*1000000000000000) :
    θ₀^f * √(3*((h:ℝ)+5)) ≤ dy (shortBits h) := by
  have hd := exchange (by norm_num [θ₀]) (by norm_num [θ₀]) (by decide) compression hf
  have hw : (3*((h:ℝ)+5))^v ≤ (2:ℝ)^r := by exact_mod_cast hr
  apply le_of_pow_le_pow_left₀ (show 2*v ≠ 0 by omega) (dy_pos _).le
  rw [mul_pow,← pow_mul,pow_mul (√(3*((h:ℝ)+5))) 2,
    sq_sqrt (by positivity),← dy_mul]
  apply (mul_le_mul hd hw (by positivity) (dy_pos _).le).trans
  rw [dy_add,mul_assoc,mul_comm (dy r),dy_cancel,mul_one]

def Checks (h f u p v r : ℕ) : Prop :=
  8 ≤ h ∧ Box h f u p ∧ 0 < v ∧ (3*(h+5))^v ≤ 2^r ∧
  10215775498537319*((shortBits h)*(2*v)+r) ≤ f*(2*v)*1000000000000000 ∧
  10215775498537319*(16*h+20) ≤ u*1000000000000000 ∧ 3684240034975649*(16*h+18) ≤ p*1000000000000000

instance (h f u p v r : ℕ) : Decidable (Checks h f u p v r) := by
  unfold Checks; infer_instance

def schedule (h f u p v r : ℕ) (pass : Checks h f u p v r) : Param where
  h := h
  base := pass.1
  card := {
    fast := f
    full := u
    polar := p
    box := pass.2.1
    short_ok := short_test pass.2.2.1 pass.2.2.2.1 pass.2.2.2.2.1
    full_ok := exchange (by norm_num [θ₀]) (by norm_num [θ₀]) (by decide)
      compression pass.2.2.2.2.2.1
    order_ok := exchange (by norm_num [φ₀]) (by norm_num [φ₀]) (by decide)
      ordering pass.2.2.2.2.2.2 }

end AKS701.Stream.Grouped
