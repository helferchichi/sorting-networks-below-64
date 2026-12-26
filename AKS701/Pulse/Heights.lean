import AKS701.LawRates

/-!
# Checked heights for the seven-ninths potential

The short tree now pays ceil(8h/9) instead of h extra bits. It still
pays the square-root loss. The wider clock box is proved sufficient
again in Parameters and Tariff.
-/
namespace AKS701.Pulse
open Law Real
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 400

def liftBits (h : ℕ) := (8*h+8)/9
def shortBits (h : ℕ) := 8*h+liftBits h+15

theorem lift_spec (h : ℕ) : 8*h ≤ 9*liftBits h ∧ 9*liftBits h ≤ 8*h+8 := by
  unfold liftBits; omega

theorem short_spec (h : ℕ) :
    80*h+135 ≤ 9*shortBits h ∧ 9*shortBits h ≤ 80*h+143 := by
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

end AKS701.Pulse
