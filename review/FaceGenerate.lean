import AKS701.FaceAudit
import TwoGenerate

/-!
The exact algorithm in TwoGenerate is unchanged. Its equality to the
canonical minimum transfers every new clause to the printed layers.
-/
namespace AKS701.Separated.Exhaustive
open AKS701.Second.Exhaustive (wires optimal)

universe u

theorem computed_table (n : ℕ) (hn : 1 ≤ n) : Table n ((wires n).length:ℝ) := by
  rw [wires,List.length_map,optimal]
  exact all_rows n hn

/-- Literal layers, computed from the width alone, satisfying the whole table. -/
theorem computed_wiring (n : ℕ) (hn : 1 ≤ n) :
    Table n ((wires n).length:ℝ) ∧
    (∀ layer ∈ wires n, (∀ p ∈ layer, p.1 < p.2) ∧
      layer.Pairwise fun p q =>
        p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    ∀ (α : Type u) [LinearOrder α] (v : Fin n → α),
      let y := (wires n).flatten.foldl (fun x p k =>
        if k = p.1 then min (x p.1) (x p.2)
        else if k = p.2 then max (x p.1) (x p.2)
        else x k) v
      (∀ i j, i ≤ j → y i ≤ y j) ∧
        ∃ π : Equiv.Perm (Fin n), ∀ i, y i = v (π i) := by
  exact ⟨computed_table n hn,(Second.Exhaustive.computed_wiring.{u} n hn).2⟩

#check computed_table
#check computed_wiring
#print axioms computed_table
#print axioms computed_wiring
end AKS701.Separated.Exhaustive
