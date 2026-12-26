import AKS701.Relay.Scale

/-!
Two compression heights and one common ordering height. The same units
are used in the entropy estimates and in the physical calendar.
-/
namespace AKS701.Relay
namespace Param
variable (Z : Param)

def fast := 93*Z.h+186
def full := 165*Z.h+206
def polar := 59*Z.h+71
def block := 48*Z.h+82+Z.h/64
def cut := Z.fast+Z.block
def wide := Z.full+Z.block
def down := Z.fast+Z.polar
def bias := 36*Z.h+10
def up := Z.down+2*Z.bias
def init := 448*Z.h+277

theorem sizes :
    Z.polar ≤ Z.fast ∧ Z.fast ≤ Z.full ∧ Z.cut ≤ Z.down ∧
    Z.up = 224*Z.h+277 ∧ Z.full+Z.polar = Z.up ∧
    Z.block ≤ 49*Z.h+82 := by
  have := Z.base
  unfold cut up down block bias fast full polar
  omega

theorem block_pos : 0 < Z.block := by unfold block; omega
theorem down_eq : Z.down = 152*Z.h+257 := by unfold down fast polar; omega
theorem up_eq : Z.up = 224*Z.h+277 := Z.sizes.2.2.2.1
theorem cut_le : Z.cut ≤ Z.wide := Nat.add_le_add_right Z.sizes.2.1 _
theorem fast_le : Z.fast ≤ Z.full := Z.sizes.2.1
theorem up_fit : Z.full+Z.polar ≤ Z.up := by have := Z.sizes.2.2.2.2.1; omega

theorem start_width {d : ℕ} (hd : 64 ≤ d) : Z.wide < Z.x*(d-1) := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left Z.x (show 63 ≤ d-1 by omega))
  have := Z.base
  unfold wide full block x y z
  omega

end Param
end AKS701.Relay
