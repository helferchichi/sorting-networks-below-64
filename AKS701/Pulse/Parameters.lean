import AKS701.Pulse.Scale

/-!
Two compression heights and one common ordering height. The same units
are used in the entropy estimates and in the physical calendar.
-/
namespace AKS701.Pulse
namespace Param
variable (Z : Param)

def fast := Z.card.fast
def full := Z.card.full
def polar := Z.card.polar
def block := 12*Z.z+60+Z.h/64
def cut := Z.fast+Z.block
def wide := Z.full+Z.block
def down := Z.fast+Z.polar
-- The clock charges twice the bias on an upward edge. Rounding the
-- difference up here pays at most one extra layer, including odd gaps.
def bias := (Z.full+1-Z.fast)/2
def up := Z.down+2*Z.bias
def init := 448*Z.h+275

theorem limits : 90*Z.h ≤ Z.fast ∧ Z.fast ≤ 93*Z.h+196 ∧
    163*Z.h ≤ Z.full ∧ Z.full ≤ 165*Z.h+207 ∧
    58*Z.h ≤ Z.polar ∧ Z.polar ≤ 59*Z.h+67 := Z.card.box

theorem sizes :
    Z.polar ≤ Z.fast ∧ Z.fast ≤ Z.full ∧ Z.cut ≤ Z.down ∧
    Z.full+Z.polar ≤ Z.up ∧ Z.up ≤ Z.full+Z.polar+1 ∧
    Z.block ≤ 49*Z.h+60 := by
  have := Z.base
  have := Z.limits
  unfold cut up down block bias z
  omega

theorem block_pos : 0 < Z.block := by unfold block; omega
theorem down_bounds : 148*Z.h ≤ Z.down ∧ Z.down ≤ 152*Z.h+263 := by
  have := Z.limits; unfold down; omega
theorem up_bounds : 221*Z.h ≤ Z.up ∧ Z.up ≤ 224*Z.h+275 := by
  have := Z.limits; have := Z.sizes; omega
theorem cut_le : Z.cut ≤ Z.wide := Nat.add_le_add_right Z.sizes.2.1 _
theorem fast_le : Z.fast ≤ Z.full := Z.sizes.2.1
theorem up_fit : Z.full+Z.polar ≤ Z.up := Z.sizes.2.2.2.1

theorem start_width {d : ℕ} (hd : 64 ≤ d) : Z.wide < Z.x*(d-1) := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left Z.x (show 63 ≤ d-1 by omega))
  have := Z.base
  have := Z.limits
  unfold wide block x y z
  omega

end Param
end AKS701.Pulse
