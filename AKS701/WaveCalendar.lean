import AKS701.MixedBound

/-!
# Dyadic calendars for the two-tree transfer

The precision parameter z remains an arbitrary natural number, not a set
of test points. No local splitter hypothesis is needed for the calendar.
-/
namespace AKS701.Wave
noncomputable section
set_option maxHeartbeats 1200000

structure Param where
  z : ℕ
  large : 10000 ≤ z

def Param.x (Z : Param) := 2*Z.z-1
def Param.b (Z : Param) := 2^Z.x
def Param.r (Z : Param) := 2^Z.z
def Param.u (Z : Param) := 2^(2*Z.z+1)
def Param.g (Z : Param) := 2^(4*Z.z+1)
def finish (d : ℕ) := 3*d-8
def last (d : ℕ) := d-2
def lc (Z : Param) (d t i : ℕ) : ℤ :=
  Z.x*(d:ℤ)+(Z.z+1)*i-Z.z*t-2*Z.z

variable {Z : Param} {d t i j : ℕ}

theorem Param.x_eq (Z : Param) : (Z.x:ℤ) = 2*(Z.z:ℤ)-1 := by
  have := Z.large; unfold x; omega

theorem Param.x_pos (Z : Param) : 0 < Z.x := by have := Z.large; unfold x; omega
theorem Param.b_gt (Z : Param) : 1 < Z.b :=
  one_lt_pow₀ (by decide) Z.x_pos.ne'
theorem Param.r_pos (Z : Param) : 0 < Z.r := by unfold r; positivity
theorem Param.u_pos (Z : Param) : 0 < Z.u := by unfold u; positivity
theorem Param.g_pos (Z : Param) : 0 < Z.g := by unfold g; positivity
theorem Param.bg (Z : Param) : 2 * Z.b * Z.u = Z.g := by
  have := Z.large
  unfold b u g x
  rw [← pow_succ',← pow_add]; congr 1; omega
theorem Param.gu (Z : Param) : 2*Z.b ≤ Z.g := by
  rw [← Z.bg]; exact Nat.le_mul_of_pos_right _ Z.u_pos
theorem Param.gr (Z : Param) : 2 ≤ Z.g := by
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 4*Z.z+1)

theorem step_down (Z : Param) (d t i : ℕ) : lc Z d (t+1) (i+1) = lc Z d t i + 1 := by
  unfold lc; push_cast; ring
theorem step_up (Z : Param) (d t i : ℕ) :
    lc Z d t (i+1) = lc Z d (t+1) i + (2*(Z.z:ℤ)+1) := by
  unfold lc; push_cast; ring
theorem step_time (Z : Param) (d t i : ℕ) :
    lc Z d t i = lc Z d (t+1) i + Z.z := by
  unfold lc; push_cast; ring
theorem step_two (Z : Param) (d t i : ℕ) :
    lc Z d t i = lc Z d (t+2) i + 2*Z.z := by
  unfold lc; push_cast; ring
theorem step_side (Z : Param) (d t i : ℕ) :
    lc Z d t (i+1) = lc Z d t i + ((Z.z:ℤ)+1) := by
  unfold lc; push_cast; ring
theorem lc_mono (Z : Param) (d t : ℕ) (h : i ≤ j) : lc Z d t i ≤ lc Z d t j := by
  unfold lc; gcongr

private theorem has_top (Z : Param) (d t : ℕ) :
    ∃ i : ℕ, i%2 = t%2 ∧ 2*(Z.z:ℤ) ≤ lc Z d t i := by
  refine ⟨t+4,by omega,?_⟩
  unfold lc; push_cast
  nlinarith [show (0:ℤ) ≤ (Z.x:ℤ)*d by positivity]

def first (Z : Param) (d t : ℕ) := Nat.find (has_top Z d t)
def On (Z : Param) (d t i : ℕ) := first Z d t ≤ i ∧ i ≤ bot t ∧ t%2 = i%2
def Turns (t i : ℕ) := i = bot t ∧ phase t = 2
def Splits (Z : Param) (d t i : ℕ) := On Z d t i ∧ On Z d (t+1) (i+1)

theorem first_spec (Z : Param) (d t : ℕ) :
    (first Z d t)%2 = t%2 ∧ 2*(Z.z:ℤ) ≤ lc Z d t (first Z d t) ∧
    ∀ i, i%2 = t%2 → 2*(Z.z:ℤ) ≤ lc Z d t i → first Z d t ≤ i := by
  obtain ⟨hp,he⟩ := Nat.find_spec (has_top Z d t)
  exact ⟨hp,he,fun i h g => Nat.find_min' (has_top Z d t) ⟨h,g⟩⟩

theorem active_log (h : On Z d t i) : 2*(Z.z:ℤ) ≤ lc Z d t i :=
  (first_spec Z d t).2.1.trans (lc_mono _ _ _ h.1)

theorem bot_eq (Z : Param) (d : ℕ) (ht : 1 ≤ t) :
    lc Z d t (bot t) = Z.x*((d:ℤ)-bot t) + 2*(Z.z:ℤ)*phase t := by
  have h : 3*(bot t:ℤ) = (t:ℤ)+2+2*phase t := by unfold bot phase; omega
  unfold lc
  rw [Z.x_eq]
  linear_combination (Z.z:ℤ)*h

theorem move_boundary (Z : Param) (d : ℕ) (ht : 1 ≤ t) :
    (first Z d (t+1)+1 = first Z d t ∨ first Z d t+1 = first Z d (t+1)) ∧
    (bot (t+1)+1 = bot t ∨ bot t+1 = bot (t+1)) ∧
    first Z d t ≤ first Z d (t+2) ∧ bot t ≤ bot (t+2) ∧
    (bot (t+1)+1 = bot t ↔ phase t = 2) := by
  obtain ⟨hp,he,hm⟩ := first_spec Z d t
  obtain ⟨hp',he',hm'⟩ := first_spec Z d (t+1)
  obtain ⟨hp'',he'',_⟩ := first_spec Z d (t+2)
  have h₁ := hm' (first Z d t+1) (by omega) (by rw [step_down]; omega)
  have h₂ := hm (first Z d (t+1)+1) (by omega) (by rw [step_up]; omega)
  have h₃ := hm (first Z d (t+2)) (by omega) (by rw [step_two Z d t]; omega)
  unfold bot phase; omega

theorem guard_floor (h : On Z d t i) (hi : first Z d (t+1) ≤ i) :
    4*(Z.z:ℤ)+1 ≤ lc Z d t i := by
  have hp := (first_spec Z d (t+1)).1
  have hh := (first_spec Z d (t+1)).2.1
  have he := lc_mono Z d t (show first Z d (t+1)+1 ≤ i by unfold On at h; omega)
  rw [step_up] at he
  omega

theorem guard_ceiling (h : On Z d t i) (hi : 0 < i) (hn : i < first Z d (t+1)) :
    lc Z d t i < 4*(Z.z:ℤ)+1 := by
  by_contra! he
  cases i with
  | zero => omega
  | succ i =>
    rw [step_up] at he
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
  have hz := Z.large
  have he := Z.x_eq
  rcases hm with hm | ⟨hm,hp⟩
  · nlinarith [show (0:ℤ) ≤ (Z.z:ℤ)*phase t by positivity]
  · have hp' : (1:ℤ) ≤ phase t := by omega
    nlinarith

theorem start_boundary (Z : Param) (hd : 64 ≤ d) :
    first Z d 1 = 1 ∧ bot 1 = 1 ∧ lc Z d 1 1 = Z.x*((d:ℤ)-1) := by
  have h : Window Z d 1 := ⟨hd,le_rfl,by unfold finish; omega⟩
  have hi := h.top_le
  have hp := (first_spec Z d 1).1
  have hb : bot 1 = 1 := by decide
  refine ⟨by omega,hb,?_⟩
  unfold lc; rw [Z.x_eq]; push_cast; ring

theorem stop_boundary (Z : Param) (hd : 64 ≤ d) :
    first Z d (finish d) = last d ∧ bot (finish d) = last d ∧
    lc Z d (finish d) (last d) = 4*(Z.z:ℤ)-2 := by
  have h : Window Z d (finish d) := ⟨hd,by unfold finish; omega,le_rfl⟩
  have hb : bot (finish d) = last d := by unfold bot phase finish last; omega
  have hq : phase (finish d) = 0 := by unfold phase finish; omega
  have he : lc Z d (finish d) (last d) = 4*(Z.z:ℤ)-2 := by
    rw [← hb,bot_eq _ _ h.start,hq,hb,Z.x_eq,last,Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast; ring
  refine ⟨?_,hb,he⟩
  have hi := h.top_le
  have hp := (first_spec Z d (finish d)).1
  have ht := (bot_spec h.start).1
  by_contra hn
  have hs := lc_mono Z d (finish d) (show first Z d (finish d)+1+1 ≤ last d by omega)
  rw [step_side,step_side] at hs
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
end AKS701.Wave
