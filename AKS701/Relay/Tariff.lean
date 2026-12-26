import AKS701.Relay.Parameters

/-!
Amortized surcharge for upward arrivals. A cap-dependent arithmetic progression
prices the depth of merging, with a separate charge for the changeover.
-/
namespace AKS701.Relay
set_option maxHeartbeats 2500000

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
def foot := Z.cut - Z.jump - 1
def pivot := Z.cut + Z.jump - 1
def peak := Z.wide + Z.jump - 1
def mergeCost (l : ℕ) := A Z.jump + Z.jump*(l-Z.jump) + l
def work (l : ℕ) := if l < Z.foot then Z.mergeCost l else 197*(l+1)
def rate := max (16*(Z.jump+1)) (ceiling (Z.mergeCost Z.foot-Z.up) Z.jump)
def mild := ceiling (196*Z.block+Z.polar-Z.up) Z.jump
def steep := max Z.rate (max Z.mild (ceiling (197*Z.cut-Z.up) Z.jump))
def gain := ceiling (Z.steep+28) (Z.jump-1)
def tax := ceiling (Z.steep+Z.gain) 28

theorem jump_pos : 0 < Z.jump := Z.x_pos
theorem foot_eq : Z.foot + 2*Z.jump = Z.pivot ∧ Z.jump ≤ Z.foot := by
  have := Z.base; have := Z.x_pos
  unfold foot pivot cut fast block jump x y z
  omega

theorem pivot_le : Z.pivot ≤ Z.peak := by have := Z.cut_le; unfold pivot peak; omega

theorem steep_time : 197*Z.cut ≤ Z.up + Z.steep*Z.jump := by
  have := (ceiling_spec (197*Z.cut-Z.up) Z.jump_pos).1
  have he : ceiling (197*Z.cut-Z.up) Z.jump ≤ Z.steep := by unfold steep; omega
  have := Nat.mul_le_mul_right Z.jump he; omega
theorem mild_time : 196*Z.block+Z.polar ≤ Z.up + Z.mild*Z.jump := by
  have := (ceiling_spec (196*Z.block+Z.polar-Z.up) Z.jump_pos).1
  unfold mild; omega
theorem rate_time : Z.mergeCost Z.foot ≤ Z.up + Z.rate*Z.jump := by
  have := (ceiling_spec (Z.mergeCost Z.foot-Z.up) Z.jump_pos).1
  have he : ceiling (Z.mergeCost Z.foot-Z.up) Z.jump ≤ Z.rate := le_max_right _ _
  have := Nat.mul_le_mul_right Z.jump he; omega

theorem mild_le : Z.mild ≤ Z.steep := by unfold steep; omega
theorem rate_le : Z.rate ≤ Z.steep := le_max_left _ _
theorem rate_min : 16*(Z.jump+1) ≤ Z.rate := le_max_left _ _

theorem tax_floor : Z.steep+Z.gain ≤ 28*Z.tax := by
  rw [mul_comm 28]; exact (ceiling_spec _ (by decide : 0 < 28)).1

theorem tax_time : 28*Z.tax ≤ Z.gain*Z.jump := by
  have hh : 0 < Z.jump-1 := by have := Z.y_min; unfold jump x; omega
  have hx : Z.steep+28 ≤ Z.gain*(Z.jump-1) := (ceiling_spec _ hh).1
  have he : Z.gain*(Z.jump-1) + Z.gain = Z.gain*Z.jump := by rw [← Nat.mul_succ, show (Z.jump-1).succ = Z.jump by omega]
  have ht : Z.tax*28 < Z.steep+Z.gain+28 := (ceiling_spec _ (by decide : 0 < 28)).2
  omega

theorem ramp_mono (D m n k : ℕ) (h : m ≤ n) : ramp D m k ≤ ramp D n k := by
  induction k with
  | zero => simp [ramp]
  | succ k ih => rw [ramp,ramp]; omega

def charge (m : ℕ) := (Z.rate-16*(Z.jump+1))*m + (Z.jump+1)*ramp Z.jump m 15

theorem charge_mono {m n : ℕ} (h : m ≤ n) : Z.charge m ≤ Z.charge n :=
  Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ (ramp_mono _ _ _ _ h))
theorem charge_step (m : ℕ) : Z.charge (m+1) ≤ Z.charge m + Z.steep := by
  rw [charge,charge,Nat.mul_succ]
  have h := Nat.mul_le_mul_left (Z.jump+1) (ramp_one Z.jump m 15)
  rw [mul_add] at h
  have := Z.rate_min
  have := Z.rate_le; omega

theorem charge_jump (m : ℕ) :
    Z.rate*Z.jump + Z.charge m ≤ Z.charge (m+Z.jump) + (Z.jump+1)*(m+Z.jump) := by
  have hh := ramp_jump Z.jump m 15
  have hx : Z.rate*Z.jump = (Z.rate-16*(Z.jump+1))*Z.jump + (Z.jump+1)*(16*Z.jump) := by
    rw [show (Z.jump+1)*(16*Z.jump) = 16*(Z.jump+1)*Z.jump by ring,← add_mul,Nat.sub_add_cancel Z.rate_min]
  rw [charge,charge,hx,mul_add _ m Z.jump]
  have hu : 16*Z.jump + ramp Z.jump m 15 ≤ ramp Z.jump (m+Z.jump) 15 + (m+Z.jump) := by omega
  have := Nat.mul_le_mul_left (Z.jump+1) hu
  rw [mul_add, mul_add (Z.jump+1) (ramp _ _ _)] at this
  omega

theorem charge_start {m : ℕ} (hm : m ≤ Z.jump) :
    Z.rate*Z.jump ≤ Z.charge m + Z.steep*(Z.jump-m) + (Z.jump+1)*m := by
  rw [charge,ramp_start hm,show (Z.jump+1)*(15*m) = 15*(Z.jump+1)*m by ring]
  have hr : Z.rate*m = (Z.rate-16*(Z.jump+1))*m + 15*(Z.jump+1)*m + (Z.jump+1)*m := by
    rw [← add_mul,← add_mul,show Z.rate-16*(Z.jump+1)+15*(Z.jump+1)+(Z.jump+1) = Z.rate by
      have := Z.rate_min; omega]
  have he := Nat.mul_le_mul_right (Z.jump-m) Z.rate_le
  rw [Nat.mul_sub Z.rate,Nat.mul_sub Z.steep] at he
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left Z.rate hm; omega

def fee (l : ℕ) := Z.charge (Z.foot-l) +
    Z.steep*((Z.pivot-l)-(Z.foot-l)) + Z.mild*((Z.peak-l)-(Z.pivot-l))

theorem charge_zero : Z.charge 0 = 0 := by
  rw [charge,ramp_start (Nat.zero_le _)]; simp

theorem fee_stop {l : ℕ} (hl : Z.peak ≤ l) : Z.fee l = 0 := by
  have := Z.pivot_le; have := Z.foot_eq
  rw [fee,Nat.sub_eq_zero_of_le hl,Nat.sub_eq_zero_of_le (by omega : Z.pivot ≤ l),
    Nat.sub_eq_zero_of_le (by omega : Z.foot ≤ l),Z.charge_zero]; simp

theorem fee_anti {l l' : ℕ} (h : l ≤ l') : Z.fee l' ≤ Z.fee l := by
  have := Z.pivot_le; have := Z.foot_eq
  exact Nat.add_le_add (Nat.add_le_add (Z.charge_mono (by omega))
    (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega))

theorem fee_step (l : ℕ) : Z.fee l ≤ Z.fee (l+1) + Z.steep := by
  have := Z.pivot_le; have := Z.foot_eq
  by_cases hp : Z.peak ≤ l
  · rw [Z.fee_stop hp]; omega
  rw [fee,fee]
  by_cases hl : l < Z.foot
  · rw [show Z.peak-l-(Z.pivot-l) = Z.peak-(l+1)-(Z.pivot-(l+1)) by omega,
      show Z.pivot-l-(Z.foot-l) = Z.pivot-(l+1)-(Z.foot-(l+1)) by omega,
      show Z.foot-l = Z.foot-(l+1)+1 by omega]
    have := Z.charge_step (Z.foot-(l+1)); omega
  rw [show Z.foot-l = 0 by omega,show Z.foot-(l+1) = 0 by omega,tsub_zero,tsub_zero]
  by_cases hj : l < Z.pivot
  · rw [show Z.peak-l-(Z.pivot-l) = Z.peak-(l+1)-(Z.pivot-(l+1)) by omega,
      show Z.pivot-l = Z.pivot-(l+1)+1 by omega,Nat.mul_succ]
    omega
  rw [show Z.pivot-l = 0 by omega,show Z.pivot-(l+1) = 0 by omega,tsub_zero,tsub_zero,
    show Z.peak-l = Z.peak-(l+1)+1 by omega,Nat.mul_succ]
  have := Z.mild_le; omega

theorem fee_up (l : ℕ) : Z.fee (l+Z.jump) ≤ Z.fee l := Z.fee_anti (by omega)

theorem fee_mid {l : ℕ} (hc : Z.cut ≤ l) (hl : l < Z.wide) :
    Z.fee (l+Z.jump) + (196*Z.block+Z.polar) ≤ Z.fee l + Z.up := by
  have he : Z.pivot = Z.cut+Z.jump-1 := rfl
  have hw : Z.peak = Z.wide+Z.jump-1 := rfl
  have := Z.foot_eq
  rw [fee,fee,Nat.sub_eq_zero_of_le (by omega : Z.pivot ≤ l+Z.jump),
    Nat.sub_eq_zero_of_le (by omega : Z.foot ≤ l), Nat.sub_eq_zero_of_le (by omega : Z.foot ≤ l+Z.jump),
    tsub_zero,tsub_zero,tsub_zero,mul_zero]
  have hh : Z.mild*(Z.peak-(l+Z.jump)) + Z.mild*Z.jump =
      Z.mild*(Z.pivot-l) + Z.mild*(Z.peak-l-(Z.pivot-l)) := by
    rw [← mul_add,← mul_add]; congr 1; have := Z.pivot_le; omega
  have h₁ := Nat.mul_le_mul_right (Z.pivot-l) Z.mild_le
  have h₂ := Z.mild_time
  omega

theorem fee_small {l : ℕ} (hx : Z.jump ≤ l) (hl : l < Z.cut) :
    Z.fee (l+Z.jump) + Z.work l ≤ Z.fee l + Z.up := by
  have he : Z.pivot = Z.cut+Z.jump-1 := rfl
  have := Z.foot_eq; have := Z.pivot_le
  rw [work,fee,fee,show Z.peak-l-(Z.pivot-l) = Z.peak-(l+Z.jump)-(Z.pivot-(l+Z.jump)) by omega]
  split
  next hs =>
    have hh : Z.mergeCost l + (Z.jump+1)*(Z.foot-l) = Z.mergeCost Z.foot := by
      rw [mergeCost,mergeCost,Nat.succ_mul]
      have hh : Z.jump*(l-Z.jump) + Z.jump*(Z.foot-l) = Z.jump*(Z.foot-Z.jump) := by
        rw [← mul_add]; congr 1; omega
      omega
    have hr := Z.rate_time
    by_cases h : l+Z.jump ≤ Z.foot
    · rw [show Z.pivot-l-(Z.foot-l) = Z.pivot-(l+Z.jump)-(Z.foot-(l+Z.jump)) by omega]
      have hh' := Z.charge_jump (Z.foot-(l+Z.jump))
      rw [show Z.foot-(l+Z.jump)+Z.jump = Z.foot-l by omega] at hh'
      omega
    · have hh' := Z.charge_start (by omega : Z.foot-l ≤ Z.jump)
      have hu : Z.steep*(Z.pivot-(l+Z.jump)-(Z.foot-(l+Z.jump))) +
          Z.steep*(Z.jump-(Z.foot-l)) = Z.steep*(Z.pivot-l-(Z.foot-l)) := by
        rw [← mul_add]; congr 1; omega
      rw [show Z.foot-(l+Z.jump) = 0 by omega] at hu ⊢
      rw [Z.charge_zero]
      omega
  next hs =>
    have hh : Z.steep*(Z.pivot-l-(Z.foot-l)) =
        Z.steep*(Z.pivot-(l+Z.jump)-(Z.foot-(l+Z.jump))) + Z.steep*Z.jump := by
      rw [← mul_add]; congr 1; omega
    rw [show Z.foot-l = 0 by omega,show Z.foot-(l+Z.jump) = 0 by omega] at hh ⊢
    have := Z.steep_time; omega

end Param
end AKS701.Relay
