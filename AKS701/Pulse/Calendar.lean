import AKS701.MixedBound
import AKS701.Pulse.Heights

/-!
# A fourteen-step capacity cycle

The last dyadic term changes just once per fourteen downward edges.
Its remainder will be retained in the guard and rank ledgers.
-/
namespace AKS701.Pulse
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
end AKS701.Pulse
