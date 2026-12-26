import AKS701.WaveCalendar

/-! Exact capacities, dyadic error budgets and the nonuniform clock. -/
namespace AKS701.Wave
open Circuit
noncomputable section
set_option maxHeartbeats 1000000
variable {Z : Param} {d t i j k n : ℕ}

def cap (Z : Param) (d t i : ℕ) := 2^(lc Z d t i).toNat
def span (Z : Param) (d i : ℕ) := Z.b^(d-i)
def Param.mu (Z : Param) : ℝ := 1 / (16*(Z.g:ℝ))
def Param.eps (Z : Param) : ℝ := 1 / (16*(Z.r:ℝ)^2)
def Param.rho (Z : Param) : ℝ := 1 / (8*(Z.r:ℝ))
theorem Param.mu_pos (Z : Param) : 0 < Z.mu := by have := Z.g_pos; unfold mu; positivity
theorem Param.eps_pos (Z : Param) : 0 < Z.eps := by have := Z.r_pos; unfold eps; positivity
theorem Param.rho_pos (Z : Param) : 0 < Z.rho := by have := Z.r_pos; unfold rho; positivity
theorem Param.real_r (Z : Param) : (0:ℝ) < Z.r := by exact_mod_cast Z.r_pos
theorem Param.real_g (Z : Param) : (0:ℝ) < Z.g := by exact_mod_cast Z.g_pos
theorem Param.rho_le (Z : Param) : Z.rho ≤ 1 := by
  have hr : (1:ℝ) ≤ Z.r := by exact_mod_cast Z.r_pos
  rw [rho,div_le_iff₀ (by have := Z.real_r; positivity)]; linarith
theorem Param.contraction (Z : Param) : Z.rho^2+Z.eps ≤ Z.rho/Z.r := by
  have := Z.real_r
  unfold rho eps
  field_simp; norm_num
theorem Param.side (Z : Param) (c : ℝ) :
    Z.mu*((↑(2*Z.r:ℕ):ℝ)*c)*Z.rho = Z.mu*c/4 := by
  have := Z.real_r
  rw [rho]; push_cast; field_simp; ring
theorem Param.quiet (Z : Param) (c : ℝ) (hc : 0 ≤ c) :
    Z.mu*((Z.r:ℝ)*c)*Z.rho ≤ Z.mu*c := by
  have := Z.real_r
  rw [rho]; field_simp
  nlinarith [mul_nonneg Z.mu_pos.le hc]
theorem Param.tiny (Z : Param) {c m : ℕ} (hc : c < Z.g) (h : (m:ℝ) ≤ Z.mu*c) : m = 0 := by
  have hm : (m:ℝ) < 1 := by
    apply lt_of_le_of_lt h
    rw [mu,div_mul_eq_mul_div,div_lt_iff₀ (by have := Z.real_g; positivity)]
    linarith [show (c:ℝ) < Z.g by exact_mod_cast hc, Z.real_g]
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast hm : m < 1))

theorem cap_pos (Z : Param) (d t i : ℕ) : 0 < cap Z d t i := by unfold cap; positivity
theorem cap_mono (Z : Param) (d t : ℕ) (h : i ≤ j) : cap Z d t i ≤ cap Z d t j :=
  Nat.pow_le_pow_right (by decide) (Int.toNat_le_toNat (lc_mono Z d t h))

theorem cap_mul (h : 0 ≤ lc Z d t i) {t' i' : ℕ}
    (he : lc Z d t' i' = lc Z d t i + k) : cap Z d t' i' = 2^k*cap Z d t i := by
  unfold cap
  rw [show (lc Z d t' i').toNat = k + (lc Z d t i).toNat by omega,pow_add]

theorem down_cap (h : On Z d t i) : cap Z d (t+1) (i+1) = 2*cap Z d t i :=
  cap_mul (k := 1) (by have := active_log h; omega) (by rw [step_down]; simp)

theorem up_cap (h : On Z d (t+1) i) : cap Z d t (i+1) = Z.u*cap Z d (t+1) i :=
  cap_mul (k := 2*Z.z+1) (by have := active_log h; omega) (by rw [step_up]; push_cast; rfl)

theorem next_cap (h : On Z d (t+1) i) : cap Z d t i = Z.r*cap Z d (t+1) i :=
  cap_mul (k := Z.z) (by have := active_log h; omega) (step_time Z d t i)

theorem odd_cap (h : On Z d (t+2) i) : cap Z d t i = Z.r*cap Z d (t+1) i :=
  cap_mul (k := Z.z) (by have h2 : 2*(Z.z:ℤ) ≤ lc Z d (t+1+1) i := active_log h; rw [step_time Z d (t+1)]; omega) (step_time Z d t i)

theorem side_cap (h : On Z d t i) : cap Z d t (i+1) = (2*Z.r)*cap Z d t i := by
  rw [Param.r,← pow_succ']
  exact cap_mul (k := Z.z+1) (by have := active_log h; omega) (by rw [step_side]; push_cast; rfl)

theorem two_cap (h : On Z d (t+2) i) : cap Z d t i = 2^(2*Z.z)*cap Z d (t+2) i :=
  cap_mul (k := 2*Z.z) (by have := active_log h; omega) (by rw [step_two]; push_cast; rfl)

theorem span_step (hi : i < d) : span Z d i = Z.b*span Z d (i+1) := by
  unfold span
  rw [show d-i = d-(i+1)+1 by omega,pow_succ,mul_comm]

theorem Step.bottom_ratio (h : Step Z d t) (hb : i = bot t) :
    cap Z d t i = 2^(2*Z.z*phase t)*span Z d i := by
  subst i
  rw [cap,bot_eq _ _ h.start,span,Param.b,← pow_mul,← pow_add]
  congr 1
  have he : 2*(Z.z:ℤ)*phase t + Z.x*((d:ℤ)-bot t) =
      ((↑(2*Z.z*phase t+Z.x*(d-bot t)):ℤ)) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.bottom.le]; push_cast; rfl
  rw [add_comm,he,Int.toNat_natCast]

theorem Step.thin (h : Step Z d t) (hs : Splits Z d t i) (hb : i = bot t) :
    cap Z d t i ≤ 2^(2*Z.z)*span Z d i := by
  have hu := h.not_turn hs
  have hl : phase t ≤ 1 := by unfold Turns phase at *; omega
  rw [h.bottom_ratio hb]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by simpa using Nat.mul_le_mul_left (2*Z.z) hl : 2*Z.z*phase t ≤ 2*Z.z))

def clock (Z : Param) (d t i : ℕ) := 112*Z.z + (56*Z.z+5501)*t +
  5500*((58*(Z.z:ℤ)+1-lc Z d t i).toNat)
def send := clock
def fromTop (Z : Param) (d t i : ℕ) :=
  if t = 1 then 112*Z.z else if i = 0 then 0 else clock Z d (t-1) (i-1)
def fromBot (Z : Param) (d t i : ℕ) :=
  if t = 1 then 0 else clock Z d (t-1) (i+1)

theorem down_time (h : Step Z d t) (_hs : Splits Z d t i) :
    fromTop Z d (t+1) (i+1) = send Z d t i := by
  have := h.start
  rw [fromTop,if_neg (by omega),if_neg (by omega)]; rfl

theorem up_time (h : Step Z d t) (i : ℕ) : fromBot Z d (t+1) i = send Z d t (i+1) := by
  have := h.start
  rw [fromBot,if_neg (by omega)]; rfl

theorem first_large (Z : Param) (hd : 64 ≤ d) : 56*(Z.z:ℤ) < lc Z d 1 1 := by
  rw [(start_boundary Z hd).2.2,Z.x_eq]
  have hz := Z.large
  nlinarith

theorem times (h : Window Z d t) (ha : On Z d t i) :
    fromTop Z d t i + (56*Z.z+1) ≤ clock Z d t i ∧
    fromBot Z d t i + (56*Z.z+1) ≤ clock Z d t i ∧
    (lc Z d t i ≤ 56*(Z.z:ℤ) →
     fromBot Z d t i + 196*(56*Z.z+1) + (56*Z.z+1) ≤ clock Z d t i) := by
  have ht := h.start
  by_cases h1 : t = 1
  · subst t
    obtain rfl : i = 1 := by have := start_boundary Z h.large; unfold On at ha; omega
    have := first_large Z h.large
    simp only [fromTop,fromBot,if_true,clock,mul_one]
    omega
  cases t with
  | zero => omega
  | succ t =>
    rw [fromTop,if_neg h1,fromBot,if_neg h1,Nat.add_sub_cancel]
    simp only [clock,Nat.mul_succ]
    constructor
    · cases i with
      | zero => rw [if_pos rfl]; omega
      | succ i => rw [if_neg (by omega),Nat.add_sub_cancel,step_down]; omega
    · rw [step_up]
      omega

theorem turn_budget (h : Step Z d t) (ha : On Z d t i) (_ : Turns t i) :
    fromTop Z d t i ≤ send Z d t i ∧ fromBot Z d t i ≤ send Z d t i := by
  obtain ⟨hs,hu,_⟩ := times h.toWindow ha
  unfold send; omega

def budget (Z : Param) (d : ℕ) := (168*Z.z+16503)*d+320000*Z.z

theorem finish_time (hd : 64 ≤ d) (ha : On Z d (finish d) i) :
    clock Z d (finish d) i + 196*(4*Z.z) ≤ budget Z d := by
  have := active_log ha
  have hm := Nat.mul_le_mul_left (56*Z.z+5501) (show finish d ≤ 3*d by unfold finish; omega)
  rw [show (56*Z.z+5501)*(3*d) = (168*Z.z+16503)*d by ring] at hm
  have := Z.large
  unfold clock budget; omega

end
end AKS701.Wave
