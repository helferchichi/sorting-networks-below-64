import AKS701.Pulse.Parameters

/-!
Amortized surcharge for upward arrivals. The capped arithmetic
progression matches the actual height of the small exact sorters.
-/
namespace AKS701.Pulse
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
end AKS701.Pulse
