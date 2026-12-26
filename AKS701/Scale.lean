import AKS701.Local

/-! Integer capacities, packet widths, movement of both boundaries, and
absolute clocks for the physical wires. -/
namespace AKS701.Tree
open Circuit
noncomputable section
variable {d t i j k n : ℕ}

def cap (d t i : ℕ) := 2^(logCap d t i).toNat
def span (d i : ℕ) := 8^(d-i)
def Turns (t i : ℕ) := i = bot t ∧ phase t = 2
def Splits (d t i : ℕ) := Active d t i ∧ Active d (t+1) (i+1)

theorem cap_pos (d t i : ℕ) : 0 < cap d t i := by unfold cap; positivity
theorem cap_mono (d t : ℕ) {i j : ℕ} (h : i ≤ j) : cap d t i ≤ cap d t j := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold logCap; omega

theorem active_log (ha : Active d t i) : 4 ≤ logCap d t i := by
  have h := (top_spec d t).2.1
  unfold Active logCap at *; omega

theorem cap_mul (h : 0 ≤ logCap d t i) {t' i' : ℕ}
    (he : logCap d t' i' = logCap d t i + k) : cap d t' i' = 2^k*cap d t i := by
  unfold cap
  rw [show (logCap d t' i').toNat = k + (logCap d t i).toNat by omega,pow_add]

theorem down_cap (h : Active d t i) : cap d (t+1) (i+1) = 2*cap d t i := by
  exact cap_mul (k := 1) (by have := active_log h; omega) (cap_step d t i).1

theorem up_cap (h : Active d (t+1) i) : cap d t (i+1) = 32*cap d (t+1) i := by
  exact cap_mul (k := 5) (by have := active_log h; omega) (by unfold logCap; omega)

theorem next_cap (h : Active d (t+1) i) : cap d t i = 4*cap d (t+1) i :=
  cap_mul (k := 2) (by have := active_log h; omega) (by unfold logCap; omega)

theorem odd_cap (h : Active d (t+2) i) : cap d t i = 4*cap d (t+1) i :=
  cap_mul (k := 2) (by have := active_log h; unfold logCap at *; omega) (by unfold logCap; omega)

theorem side_cap (h : Active d t i) : cap d t (i+1) = 8*cap d t i :=
  cap_mul (k := 3) (by have := active_log h; omega) (by unfold logCap; omega)

theorem two_cap (h : Active d (t+2) i) : cap d t i = 16*cap d (t+2) i :=
  cap_mul (k := 4) (by have := active_log h; omega) (by unfold logCap; omega)

theorem cap_div (h : 2^k ≤ cap d t i) : 2^k * (cap d t i/2^k) = cap d t i := by
  have he : k ≤ (logCap d t i).toNat := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  exact Nat.mul_div_cancel' (pow_dvd_pow 2 he)

theorem width_spec (d t i : ℕ) (h : 2^23 < cap d t i) :
    2^24*width (cap d t i) = 35*cap d t i ∧ 35 ≤ width (cap d t i) := by
  have hd : 2^24 ≤ cap d t i := by
    have hl : 23 < (logCap d t i).toNat := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
    exact Nat.pow_le_pow_right (by decide) hl
  have he : 2^24*width (cap d t i) = 35*cap d t i := by
    rw [width,if_neg h.not_ge]
    exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right ⟨_,(cap_div hd).symm⟩ _)
  exact ⟨he,by omega⟩

theorem width_pos (d t i : ℕ) : 0 < width (cap d t i) := by
  by_cases h : cap d t i ≤ 2^23
  · rw [width,if_pos h]; decide
  · have := width_spec _ _ _ (lt_of_not_ge h); omega

theorem rewidth {M : Data n} (h : Active d t i) (hs : Sliced (outWidth (cap d t i)) M) :
    Sliced (width (cap d (t+1) (i+1))) M := by
  by_cases hl : cap d t i ≤ 2^23
  · rw [outWidth,if_pos hl] at hs
    exact hs.from_one (width_pos _ _ _)
  have hc := down_cap h
  have he := width_spec _ _ _ (lt_of_not_ge hl)
  have he' := width_spec d (t+1) (i+1) (by omega)
  rwa [show width (cap d (t+1) (i+1)) = outWidth (cap d t i) by rw [outWidth,if_neg hl]; omega]

theorem up_width (h : Active d (t+1) i) (hl : 2^23 < cap d (t+1) i) :
    8*outWidth (cap d t (i+1)) = 512*width (cap d (t+1) i) := by
  have hc := up_cap h
  have he := width_spec _ _ _ hl
  have he' := width_spec d t (i+1) (by omega)
  rw [outWidth,if_neg (by omega)]
  omega

theorem span_step (hi : i < d) : span d i = 8*span d (i+1) := by
  unfold span
  rw [show d-i = d-(i+1)+1 by omega,pow_succ,mul_comm]

theorem span_two (_hi : i ≤ d) : span d i = 2^(3*(d-i)) := by
  rw [pow_mul]; rfl

structure Window (d t : ℕ) : Prop where
  large : 10 ≤ d
  start : 1 ≤ t
  stop : t ≤ finalTime d

structure Step (d t : ℕ) : Prop extends Window d t where
  more : t < finalTime d

theorem Step.next (h : Step d t) : Window d (t+1) := ⟨h.large,by omega,h.more⟩
theorem Window.bottom (h : Window d t) : bot t < d := by
  have := h.stop; have := h.large
  unfold bot phase finalTime at *; omega
theorem Window.bound (h : Window d t) (ha : Active d t i) : i < d :=
  ha.2.1.trans_lt h.bottom
theorem Window.top_le (h : Window d t) : top d t ≤ bot t :=
  (range_spec h.large h.start h.stop).1
theorem Window.level (h : Window d t) (ha : Active d t i) : i ≤ t := by
  have := h.start; have := ha.2.1
  unfold bot phase at *; omega

theorem Step.earlier (h : Step d t) : 1 < t → top d t + 2 ≤ bot t :=
  fun ht => (range_spec h.large h.start h.stop).2.2 ht h.more

theorem Step.dichotomy (h : Step d t) (ha : Active d t i) :
    Splits d t i ∨ Turns t i := by
  have hm := move_boundary d h.start
  have hb := (bot_spec h.start).1
  unfold Splits Active Turns at *
  omega

theorem Step.not_turn (h : Step d t) (hs : Splits d t i) : ¬ Turns t i := by
  have hm := move_boundary d h.start
  unfold Splits Active Turns at *
  omega

theorem Step.turn_up (h : Step d t) (ha : Active d t i) (hu : Turns t i) :
    0 < i ∧ Active d (t+1) (i-1) ∧ bot (t+1) = i-1 := by
  have hm := move_boundary d h.start
  have ht := h.next.top_le
  unfold Turns Active at *
  omega

theorem Step.receives (h : Step d t) (ha : Active d (t+1) (i+1)) :
    Splits d t i ∨ i+1 = top d (t+1) := by
  have hm := move_boundary d h.start
  have hp := (top_spec d t).1
  unfold Active Splits at *
  unfold Active
  omega

theorem Step.from_below (h : Step d t) (ha : Active d (t+1) i) (hi : i < bot (t+1)) :
    Splits d t (i+1) := by
  have hm := move_boundary d h.start
  have hb := (bot_spec h.next.start).1
  unfold Splits Active at *
  omega

theorem Step.to_parent (h : Step d t) (ha : Active d t (i+1)) (hi : top d (t+1) ≤ i) :
    Active d (t+1) i := by
  have hm := move_boundary d h.start
  unfold Active at *
  omega

theorem Step.bottom_ratio (h : Step d t) (hb : i = bot t) :
    cap d t i = 2^(4*phase t)*span d i := by
  subst i
  have hl := ((bot_spec h.start).2 d).1
  have hi := h.bottom
  rw [cap,span_two hi.le,← pow_add]
  congr 1; omega

theorem Step.thin (h : Step d t) (hs : Splits d t i) (hb : i = bot t) :
    cap d t i ≤ 16*span d i := by
  have hu := h.not_turn hs
  have hl : phase t ≤ 1 := by unfold Turns phase at *; omega
  rw [h.bottom_ratio hb]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4*phase t ≤ 4))

theorem Step.all_up (h : Step d t) (hu : Turns t i) : cap d t i = 256*span d i := by
  rw [h.bottom_ratio hu.1,hu.2]; rfl

/-- As active heights fall, pay less for an exact small receiver.
At a stage with 12, 9, 6 or 3 remaining steps before the meeting,
the maximum log-capacity drops to 23, 20, 17 or 14 respectively. -/
def saved (d t : ℕ) :=
  23*(t-(finalTime d-13)) + 69*(t-(finalTime d-10)) +
    23*(t-(finalTime d-7)) + 3*(t-(finalTime d-4))

def rebate (d t : ℕ) :=
  if t ≤ finalTime d-13 then 0 else
    if t ≤ finalTime d-10 then 23 else
      if t ≤ finalTime d-7 then 92 else if t ≤ finalTime d-4 then 115 else 118

def clock (d t i : ℕ) := (1380+451*t-185*i)/2 - saved d t
def send (d t i : ℕ) :=
  if i = bot t ∧ phase t = 2 ∧ t < finalTime d-13 then clock d t i-53 else clock d t i
def fromTop (d t i : ℕ) := if t = 1 then 638 else clock d (t-1) (i-1)
def fromBot (d t i : ℕ) := send d (t-1) (i+1)

theorem saved_step (d t : ℕ) : saved d (t+1) = saved d t + rebate d (t+1) := by
  unfold saved rebate; split_ifs <;> omega

theorem saved_le (d t : ℕ) : saved d t ≤ 120*t := by unfold saved; omega

theorem send_le (d t i : ℕ) : send d t i ≤ clock d t i := by unfold send; split <;> omega
theorem send_eq (h : Step d t) (hs : Splits d t i) : send d t i = clock d t i :=
  if_neg (fun h' => h.not_turn hs ⟨h'.1,h'.2.1⟩)

theorem down_time (h : Step d t) (hs : Splits d t i) :
    fromTop d (t+1) (i+1) = send d t i := by
  have := h.start
  rw [fromTop,if_neg (by omega),send_eq h hs]; rfl
theorem up_time (d t i : ℕ) : fromBot d (t+1) i = send d t (i+1) := by simp [fromBot]

theorem times (h : Window d (t+1)) (ht : 1 ≤ t) (ha : Active d (t+1) i) :
    fromTop d (t+1) i + 133 ≤ clock d (t+1) i + rebate d (t+1) ∧
    fromBot d (t+1) i + 318 ≤ clock d (t+1) i + rebate d (t+1) ∧
    (Turns t (i+1) → t < finalTime d-13 →
      fromBot d (t+1) i + 371 ≤ clock d (t+1) i) := by
  have hi := h.level ha
  have hs := saved_step d t
  have hz := saved_le d t
  rw [up_time,fromTop,if_neg (by omega),Nat.add_sub_cancel]
  refine ⟨?_,?_,?_⟩
  · unfold clock; omega
  · have hu := send_le d t (i+1)
    unfold clock at *; omega
  · intro hu he
    rw [send,if_pos ⟨hu.1,hu.2,he⟩]
    rw [rebate,if_pos (by omega),add_zero] at hs
    unfold clock; omega

theorem turn_budget (h : Step d t) (ha : Active d t i) (hu : Turns t i) :
    fromTop d t i ≤ send d t i ∧ fromBot d t i ≤ send d t i := by
  have ht : 1 < t := by
    have := h.start
    have := hu.2
    unfold phase at *; omega
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨hd,hb,_⟩ := times h.toWindow (by omega) ha
    rw [send]
    split
    · rename_i he
      rw [rebate,if_pos he.2.2.le] at hd hb
      constructor <;> omega
    · have he : rebate d (t+1) ≤ 120 := by unfold rebate; split_ifs <;> omega
      constructor <;> omega

theorem tiny_log (h : Window d t) (ha : Active d t i) :
    (finalTime d-13 < t → cap d t i ≤ 2^23) ∧
    (finalTime d-10 < t → cap d t i ≤ 2^20) ∧
    (finalTime d-7 < t → cap d t i ≤ 2^17) ∧
    (finalTime d-4 < t → cap d t i ≤ 2^14) := by
  have := ha.2.1
  have := h.large
  have := h.start
  unfold bot phase at *
  refine ⟨?_,?_,?_,?_⟩ <;> intro hx <;> apply Nat.pow_le_pow_right (by decide : 0 < 2) <;>
    unfold logCap finalTime at * <;> omega

set_option maxHeartbeats 1000000 in
theorem arrival_times (h : Window d (t+1)) (ht : 1 ≤ t) (ha : Active d (t+1) i) :
    cap d (t+1) i ≤ 2^23 ∧ SmallTime (cap d (t+1) i)
      (fromTop d (t+1) i) (fromBot d (t+1) i) (clock d (t+1) i) ∨
    2^23 < cap d (t+1) i ∧ fromTop d (t+1) i + 133 ≤ clock d (t+1) i ∧
      fromBot d (t+1) i + 318 ≤ clock d (t+1) i ∧
      (Turns t (i+1) → fromBot d (t+1) i + 371 ≤ clock d (t+1) i) := by
  obtain ⟨hd,hu,he⟩ := times h ht ha
  obtain ⟨h23,h20,h17,h14⟩ := tiny_log h ha
  unfold rebate at hd hu
  by_cases h0 : t+1 ≤ finalTime d-13
  · rw [if_pos h0,add_zero] at hd hu
    rcases le_or_gt (cap d (t+1) i) (2^23) with hl|hl
    · exact Or.inl ⟨hl,23,hl,by omega,by rw [show A 23 = 271 by decide]; omega⟩
    · exact Or.inr ⟨hl,hd,hu,fun h' => he h' (by omega)⟩
  rw [if_neg h0] at hd hu
  refine Or.inl ⟨h23 (by omega),?_⟩
  by_cases h1 : t+1 ≤ finalTime d-10
  · rw [if_pos h1] at hd hu
    exact ⟨23,h23 (by omega),by omega,by rw [show A 23 = 271 by decide]; omega⟩
  rw [if_neg h1] at hd hu
  by_cases h2 : t+1 ≤ finalTime d-7
  · rw [if_pos h2] at hd hu
    exact ⟨20,h20 (by omega),by omega,by rw [show A 20 = 205 by decide]; omega⟩
  rw [if_neg h2] at hd hu
  by_cases h3 : t+1 ≤ finalTime d-4
  · rw [if_pos h3] at hd hu
    exact ⟨17,h17 (by omega),by omega,by rw [show A 17 = 149 by decide]; omega⟩
  rw [if_neg h3] at hd hu
  exact ⟨14,h14 (by omega),by omega,by rw [show A 14 = 102 by decide]; omega⟩
end
end AKS701.Tree
