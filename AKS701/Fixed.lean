import AKS701.Bulk

/-!
# Fixed row permutations for all prefix vectors

There is one choice per shape (and predetermined reverse truncation), not a
separate choice after observing the marked positions. The destination of
each entry of source column i is given by the list `word L xs i`.
-/
namespace AKS701.Shuffle
open Real
noncomputable section

variable {q n : ℕ}

theorem fixed_root (hq : 0 < q) :
    ∃ xs : List (Row q), xs.length = 2^24 ∧ Wide (plain q) 2920 xs := by
  have hq' : (0:ℝ) < q := by positivity
  obtain ⟨xs,hx,he⟩ := sample.exists_lt
    ((root_bulk hq).trans_lt (exp_lt_one_iff.mpr (by linarith)))
  exact ⟨xs,hx,of_bad he⟩

def Works (L : Layout q (2*q) 2) (skip : ℕ) (xs : List (Row (2*q))) : Prop :=
  Wide L 604 xs ∧ Sparse L xs ∧ Sparse L.flip (xs.reverse.drop skip)

theorem fixed (L : Layout q (2*q) 2) (hq : 70 ≤ q) (hn : n ≤ 2^17) (skip : ℕ) :
    ∃ xs : List (Row (2*q)), xs.length = n+n ∧ Works L skip xs := by
  have h : sample (n+n) (fun xs =>
      bad (Sparse L xs) + bad (Sparse L.flip (xs.reverse.drop skip)) + bad (Wide L 604 xs)) < 1 := by
    rw [sample.add,sample.add,sample.reverse_drop _ skip (fun xs => bad (Sparse L.flip xs))]
    apply lt_of_le_of_lt
      (add_le_add (add_le_add (fringe_fail L hq _) (fringe_fail L.flip hq _))
        (ordinary_bulk L hq hn))
    linarith [Numeric.union]
  obtain ⟨xs,hx,he⟩ := sample.exists_lt h
  have h₁ := bad_nonneg (Sparse L xs)
  have h₂ := bad_nonneg (Sparse L.flip (xs.reverse.drop skip))
  have h₃ := bad_nonneg (Wide L 604 xs)
  exact ⟨xs,hx,of_bad (by linarith),of_bad (by linarith),of_bad (by linarith)⟩

theorem fixed_paired (hq : 70 ≤ q) (skip : ℕ) :
    ∃ xs : List (Row (2*q)), xs.length = 2^18 ∧ Works (paired q) skip xs :=
  fixed (n := 2^17) (paired q) hq le_rfl skip

theorem fixed_thin (hq : 70 ≤ q) (skip : ℕ) :
    ∃ xs : List (Row (2*q)), xs.length = 2^14 ∧ Works (paired q) skip xs :=
  fixed (n := 2^13) (paired q) hq (by decide) skip

end
end AKS701.Shuffle
