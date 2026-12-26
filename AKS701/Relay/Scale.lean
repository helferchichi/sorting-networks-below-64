import AKS701.Relay.Calendar

/-!
Use the remainder in the capacity cycle as an integral weight. On a
downward step the weight grows by exactly one old capacity, even across
a carry. This permits twenty-eight downward steps per capacity doubling.
-/
namespace AKS701.Relay
open Circuit
noncomputable section
set_option maxHeartbeats 1300000
variable {Z : Param} {d t i j k n : ℕ}

def cap (Z : Param) (d t i : ℕ) := 2^(lc Z d t i).toNat
def span (Z : Param) (d i : ℕ) := Z.b^(d-i)
def Param.mu (Z : Param) : ℝ := 1 / (3*(Z.g:ℝ))
def Param.eps (Z : Param) : ℝ := 1 / (16*(Z.r:ℝ)^2)
def Param.rho (Z : Param) : ℝ := 1/(120*(Z.rad:ℝ))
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


def wt (Z : Param) (d t i : ℕ) := (28+digit t i)*cap Z d t i
def credit (Z : Param) (d t i : ℕ) : ℝ := Z.mu*wt Z d t i/56

theorem wt_bounds (Z : Param) (d t i : ℕ) :
    28*cap Z d t i ≤ wt Z d t i ∧ wt Z d t i ≤ 55*cap Z d t i := by
  have := digit_lt t i
  exact ⟨Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega)⟩

theorem down_cap (h : On Z d t i) :
    cap Z d t i ≤ cap Z d (t+1) (i+1) ∧ cap Z d (t+1) (i+1) ≤ 2*cap Z d t i ∧
    wt Z d (t+1) (i+1) = wt Z d t i+cap Z d t i := by
  rcases step_down Z d t i with ⟨he,hd⟩|⟨he,h₁,h₂⟩
  · have hc : cap Z d (t+1) (i+1) = cap Z d t i := by rw [cap,cap,he]
    rw [wt,wt,hd,hc,← add_assoc,Nat.succ_mul (28+digit t i)]; omega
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
    credit Z d (t+1) (i+1) = credit Z d t i + Z.mu*cap Z d t i/56 := by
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
        _ ≤ (2*(28+digit t i))*(2^Z.y*cap Z d t i) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    · have he' : lc Z d t' i' = lc Z d t i + ↑(Z.y+1:ℕ) := by omega
      rw [cap_mul hn he',pow_succ',Param.rad]
      calc
        _ ≤ (28+digit t i)*(2*2^Z.y*cap Z d t i) := Nat.mul_le_mul_right _ (by omega)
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
    credit Z d t (i+1)*Z.rho ≤ Z.mu*cap Z d t i/112 := by
  have hn : 0 ≤ lc Z d t i := by have := active_log h; omega
  have hw : wt Z d t (i+1) ≤ 60*(Z.rad*cap Z d t i) := by
    rw [wt]
    rcases step_side Z d t i with he|⟨he,_,hd⟩
    · rw [cap_mul hn he]
      exact Nat.mul_le_mul_right _ (by have := digit_lt t (i+1); omega)
    · have he' : lc Z d t (i+1) = lc Z d t i + ↑(Z.y+1:ℕ) := by omega
      rw [cap_mul hn he',pow_succ',mul_assoc 2,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
  have hh := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hw) Z.mu_pos.le
  push_cast at hh; unfold credit
  rw [Param.rho]; have := Z.real_rad
  field_simp
  linarith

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
    cap Z d t i = 4*(2^(2*Z.y*phase t)*span Z d i) := by
  subst i
  rw [cap,bot_eq _ _ h.start,span,Param.b,← pow_mul,← pow_add,show 4 = (2:ℕ)^2 by decide,← pow_add]
  congr 1
  have he : 2*(Z.y:ℤ)*phase t + Z.x*((d:ℤ)-bot t) =
      ((↑(2*Z.y*phase t+Z.x*(d-bot t)):ℤ)) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.bottom.le]; push_cast; rfl
  omega

theorem Step.thin (h : Step Z d t) (hs : Splits Z d t i) (hb : i = bot t) :
    cap Z d t i ≤ 4*(Z.b*span Z d i) := by
  have hu := h.not_turn hs
  have hl : phase t ≤ 1 := by unfold Turns phase at *; omega
  rw [h.bottom_ratio hb]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by simpa [Param.x] using Nat.mul_le_mul_left (2*Z.y) hl : 2*Z.y*phase t ≤ Z.x)))

end
end AKS701.Relay
