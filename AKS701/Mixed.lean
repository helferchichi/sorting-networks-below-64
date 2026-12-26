module
public import AKS701.TwentyTwo

@[expose] public section
/-!
# Merge a non-dyadic number of sorted lists

Based on the odd-even merger in AKS701.Merge. The two residue
counts differ by at most the true number of incoming lists. Only
the zipper is rounded up to a power of two. No phantom lists
are sorted in the bottom instance.
-/
namespace AKS701
open Finset

variable {k m u d : ℕ}

def doubleAny (hk : k ≤ 2^u) (M : Merger k m (k*m) d) :
    Merger k (m*2) ((k*m)*2) (d+u) := by
  let C := copies (lane (k*m)) M.1
  refine ⟨C.append (zipper (k*m) u),
    (ComparatorNetwork.depth_append_le _ _).trans (Nat.add_le_add
      ((copies_depth (lane_sep _) _).trans M.2.1) (zipper_depth _)), ?_⟩
  intro ℓ x h
  let a := fun i => (ℓ i + 1)/2
  let b := fun i => ℓ i/2
  have hc (z : Fin 2) :
      AtCut (C.exec x ∘ lane (k*m) z) (∑ i, (ℓ i + 1 - z.val)/2) := by
    rw [show C = copies (lane (k*m)) M.1 from rfl, copies_exec (lane_sep _)]
    exact M.2.2 _ _ (split_runs h z)
  have he : TwoCuts (m := k*m) (C.exec x) (∑ i, a i) (∑ i, b i) := by
    constructor
    · simpa [a] using hc 0
    · simpa [b] using hc 1
  have ha : ∑ i, a i ≤ k*m := by
    calc
      _ ≤ ∑ _ : Fin k, m := sum_le_sum fun i _ => by
        have := h.1 i
        dsimp [a]
        omega
      _ = _ := by simp
  have hb : ∑ i, b i ≤ ∑ i, a i :=
    sum_le_sum fun i _ => by dsimp [a, b]; omega
  have hg : ∑ i, a i ≤ (∑ i, b i) + 2^u := by
    calc
      _ ≤ ∑ i, (b i + 1) := sum_le_sum fun i _ => by dsimp [a, b]; omega
      _ = (∑ i, b i) + k := by simp [sum_add_distrib]
      _ ≤ _ := Nat.add_le_add_left hk _
  have ht : ∑ i, ℓ i = (∑ i, a i) + ∑ i, b i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by dsimp [a, b]; omega
  rw [append_exec, ht]
  exact zipper_spec u _ ha hb hg he

def mergeAny (hk : k ≤ 2^u) (S : Sorter k d) : (v : ℕ) → Merger k (2^v) (k*2^v) (d+u*v)
  | 0 => by simpa only [pow_zero, mul_one, mul_zero, add_zero] using oneMerger S
  | v+1 => by
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_succ u v, ← Nat.add_assoc]
    exact doubleAny hk (mergeAny hk S v)


/-- The full-scale downward rectangle needs only 22 blocks of 1024. -/
def mixedColumn : Sorter 22528 115 :=
  sortByMerge (columnPow 10)
    (mergeAny (u := 5) (by decide : 22 ≤ 2^5) base22 10)

theorem mixed_fits {c q v : ℕ} (hw : 2^24*q=35*c) (hv : 32*v ≤ 3*c) :
    v ≤ 22528 * (2*q) := by omega

end AKS701
