import AKS701.LawPacket

/-! Turn the two rational contraction factors into error bounds using
short exact power comparisons. Write z = 5*q, with q at least 2000. -/
namespace AKS701.Law
open Real
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 400
variable {q a b : ℕ}

def θ₀ : ℝ := 9344/10000
def φ₀ : ℝ := 8285/10000
def dy (a : ℕ) : ℝ := 1/(2:ℝ)^a
def sig (q : ℕ) := dy (20*q+30)
def tau (q : ℕ) := dy (31*q)
def eta (q : ℕ) := dy (63*q)

theorem dy_pos (a : ℕ) : 0 < dy a := by unfold dy; positivity
theorem dy_cancel (a : ℕ) : (2:ℝ)^a * dy a = 1 := by unfold dy; field_simp
theorem dy_anti (h : a ≤ b) : dy b ≤ dy a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
theorem dy_add (a b : ℕ) : dy (a+b) = dy a * dy b := by
  unfold dy; rw [pow_add]; field_simp

theorem dy_rate {r : ℝ} (hq : 2000 ≤ q) (hr : 0 ≤ r)
    (h : r^a ≤ 63/64*dy 20) : r^(a*q) ≤ sig q := by
  have hx : ((63:ℝ)/64)^q ≤ dy 30 := by
    have hp : ((63:ℝ)/64)^50 ≤ 1/2 := by norm_num
    apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 63/64) (by norm_num)
      (by omega : 50*30 ≤ q)).trans
    rw [pow_mul,dy,← one_pow (M := ℝ) 30,← div_pow]
    exact pow_le_pow_left₀ (by positivity) hp _
  rw [sig,dy_add,pow_mul,mul_comm (dy _)]
  apply (pow_le_pow_left₀ (by positivity) h q).trans
  rw [mul_pow]
  have he : dy 20^q = dy (20*q) := by unfold dy; rw [pow_mul,div_pow,one_pow]
  rw [he]; exact mul_le_mul_of_nonneg_right hx (dy_pos _).le

theorem rate_θ (hq : 2000 ≤ q) : θ₀^(206*q) ≤ sig q := by
  apply dy_rate hq (by norm_num [θ₀])
  norm_num [θ₀,dy]
theorem rate_φ (hq : 2000 ≤ q) : φ₀^(74*q) ≤ sig q := by
  apply dy_rate hq (by norm_num [φ₀])
  norm_num [φ₀,dy]

theorem eta_sqrt (hq : 2000 ≤ q) : 136*√(eta q) ≤ tau q := by
  have ht : (tau q)^2 = dy (62*q) := by
    rw [tau,sq,← dy_add]; congr 1; omega
  have he : eta q = dy q * dy (62*q) := by
    rw [eta,← dy_add]; congr 1; omega
  have hx : 136^2 * dy q ≤ 1 := by
    have h := dy_anti (by omega : 15 ≤ q)
    norm_num [dy] at h ⊢
    linarith
  apply le_of_sq_le_sq _ (show 0 ≤ tau q from (dy_pos _).le)
  rw [mul_pow,sq_sqrt (show 0 ≤ eta q from (dy_pos _).le),ht,he,← mul_assoc]
  exact mul_le_of_le_one_left (dy_pos _).le hx

theorem ample (hq : 2000 ≤ q) : 5*(270*(q:ℝ)+2) ≤ (2:ℝ)^q := by
  have hq' : 32 ≤ q := by omega
  clear hq
  induction q,hq' using Nat.le_induction with
  | base => norm_num
  | succ q h ih =>
    rw [pow_succ,Nat.cast_succ]; have : (32:ℝ) ≤ q := by exact_mod_cast h
    linarith

theorem intake (hq : 2000 ≤ q) {w : ℕ} (hw : 2^(64*q) ≤ w) :
    5*log (↑(2^(206*q)*w:ℕ)+1) ≤ w*eta q := by
  have hw' : (2:ℝ)^(64*q) ≤ w := by exact_mod_cast hw
  have h₀ : 0 < (w:ℝ) := lt_of_lt_of_le (by positivity) hw'
  let t := (w:ℝ) / 2^(64*q)
  have ht : 1 ≤ t := (one_le_div (by positivity)).mpr hw'
  have he : (↑(2^(206*q)*w:ℕ):ℝ) = 2^(270*q)*t := by
    unfold t; push_cast
    rw [show 270*q = 206*q+64*q by omega,pow_add]
    field_simp
  have he' : (w:ℝ)*eta q = 2^q*t := by
    unfold t eta dy; rw [show 64*q = 63*q+q by omega,pow_add]; field_simp
  have hr : 1 ≤ 2^(270*q)*t := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) ht
  rw [he,he']
  apply (mul_le_mul_of_nonneg_left
    (log_le_log (by linarith : 0 < 2^(270*q)*t+1) (by
      rw [pow_succ]; linarith : 2^(270*q)*t+1 ≤ 2^(270*q+1)*t)) (by norm_num : (0:ℝ) ≤ 5)).trans
  have hp : 0 < t := by linarith
  rw [log_mul (by positivity) hp.ne',log_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  push_cast
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hk := mul_le_mul_of_nonneg_right (ample hq) hp.le
  have hh := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 270*q+1)
  nlinarith [log_le_sub_one_of_pos hp,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) q)]

theorem mass_room (hq : 2000 ≤ q) {w : ℕ} (hw : 2^(64*q) ≤ w) :
    (2:ℝ)^(2^(206*q):ℕ)*(↑(2^(206*q)*w:ℕ)+1) ≤
      exp (↑(2^(206*q)*w:ℕ)*(tau q)^2/2) := by
  have hn : 4 ≤ (w:ℝ)*(tau q)^2 := by
    rw [tau,sq,← dy_add,dy,← mul_div_assoc]
    rw [le_div_iff₀ (by positivity),mul_one]
    have hw' : (2:ℝ)^(64*q) ≤ w := by exact_mod_cast hw
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add]
    exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hw'
  let t : ℝ := ↑(2^(206*q)*w:ℕ)
  have ht : t = 2^(206*q)*(w:ℝ) := by unfold t; push_cast; rfl
  have h₀ : 0 ≤ t := by rw [ht]; positivity
  have hr : 4 * 2^(206*q) ≤ t*(tau q)^2 := by
    rw [ht]; linarith [mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ 2^(206*q))]
  have hd : eta q ≤ (tau q)^2 := by rw [tau,sq,← dy_add]; exact dy_anti (by omega)
  have h₁ : (w:ℝ) ≤ t := by rw [ht]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have he : 5*log (t+1) ≤ t*(tau q)^2 :=
    (intake hq hw).trans (mul_le_mul h₁ hd (dy_pos _).le h₀)
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  apply (log_le_iff_le_exp (by positivity)).mp
  change log ((2:ℝ)^(2^(206*q):ℕ)*(t+1)) ≤ t*(tau q)^2/2
  rw [log_mul (by positivity) (by positivity),log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 2^(206*q)),mul_nonneg h₀ (sq_nonneg (tau q))]

end
end AKS701.Law
