import AKS701.Relay.Tariff

/-!
Asymmetric delays. Only tax*i is charged for progression through levels,
not tax*t for all rounds. Buffer is zero sufficiently far above the two
thresholds. It pays the fee's decrease on downward steps, and cannot
decrease on upward steps.
-/
namespace AKS701.Relay
set_option maxHeartbeats 1600000
variable {Z : Param} {d t i l : ℕ}
namespace Param
variable (Z : Param)

def buffer (i l : ℕ) := Z.tax*i+Z.gain*Z.peak-Z.gain*l
def toll (i l : ℕ) := Z.buffer i l+Z.fee l

theorem forward (i l : ℕ) : Z.toll i l ≤ Z.toll (i+28) (l+1) := by
  rw [toll,toll,buffer,buffer,mul_add Z.tax,Nat.mul_succ Z.gain]
  have ht := Z.tax_floor
  by_cases hl : Z.peak ≤ l
  · rw [Z.fee_stop hl]; omega
  have hg := Nat.mul_le_mul_left Z.gain (le_of_not_ge hl)
  have hf := Z.fee_step l
  omega

theorem backward {i i' l l' : ℕ} (hi : i' ≤ i+28) (hl : l+Z.jump ≤ l') :
    Z.buffer i' l' ≤ Z.buffer i l := by
  have ht := Z.tax_time
  have hh := Nat.mul_le_mul_left Z.tax hi
  have hg := Nat.mul_le_mul_left Z.gain hl
  rw [mul_add] at hh hg
  unfold buffer; omega

def level (t i : ℕ) := i+28-digit t i

def slope := 2*Z.down+Z.up+Z.tax
def tailLog := 4*Z.y+2
def fixed := Z.init+Z.fee Z.tailLog+Z.gain*(Z.peak-Z.tailLog)+784*Z.z+26*Z.tax-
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
      show Param.level (t+1) (i+1) = Param.level t i+28 by unfold Param.level; omega]
    have := Z.forward (Param.level t i) (lc Z d t i).toNat; omega

theorem clock_up (ha : On Z d (t+1) i) :
    clock Z d t (i+1)+Z.up ≤ clock Z d (t+1) i ∧
    ((lc Z d (t+1) i).toNat < Z.cut →
     clock Z d t (i+1)+Z.work (lc Z d (t+1) i).toNat ≤ clock Z d (t+1) i) ∧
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
  have hl : Param.level t (i+1) ≤ Param.level (t+1) i+28 := by
    have := digit_lt (t+1) i; unfold Param.level; omega
  have h₂ := Z.backward hl he
  have h₃ := Z.fee_anti he
  rw [eq,clock]
  unfold Param.toll
  refine ⟨by have := Z.fee_up l; omega,?_,?_⟩
  · intro hc
    have h₁ := Z.fee_small (l := l) (by unfold l Param.jump Param.x; omega) hc
    unfold l at *; omega
  · intro hc hw
    have h₁ := Z.fee_mid (l := l) hc hw
    unfold l at *; omega

theorem times (h : Window Z d t) (ha : On Z d t i) :
    fromTop Z d t i + Z.down ≤ clock Z d t i ∧
    fromBot Z d t i + Z.up ≤ clock Z d t i ∧
    (t = 1 → fromTop Z d t i + Z.up ≤ clock Z d t i) ∧
    ((lc Z d t i).toNat < Z.cut →
     fromBot Z d t i + Z.work (lc Z d t i).toNat ≤ clock Z d t i) ∧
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
  have hd₃ : Z.tax*Param.level (finish d) (last d) ≤ Z.tax*d + 26*Z.tax := by
    rw [mul_comm 26,← mul_add]
    exact Nat.mul_le_mul_left _ (by unfold Param.level last; omega)
  have hs : Z.slope*d = 3*(Z.down*d)+2*(Z.bias*d)+Z.tax*d := by
    rw [Param.slope,Param.up]; ring
  rw [clock,hp,Param.toll,Param.buffer,budget,hs,Param.fixed,Nat.mul_sub Z.gain]
  omega

end AKS701.Relay
