module
public import AKS701.Sixteen
public import AKS701.Merge

@[expose] public section
/-! The improved full-sort budget and physical sorters for arbitrary sizes. -/
namespace AKS701

def A (b : ℕ) := bitonicDepthBudget b - b/4

theorem A_eq (b : ℕ) : A b = b*(b+1)/2 - b/4 := by rw [A, bitonicDepthBudget_eq]

theorem A_le_bitonic (b : ℕ) : A b ≤ bitonicDepthBudget b := Nat.sub_le _ _

theorem A_mono : Monotone A := by
  apply monotone_nat_of_le_succ
  intro b
  simp only [A, bitonicDepthBudget]
  omega

theorem A_four (b : ℕ) : A (b+4) = A b + (9 + 4*b) := by
  have h : b ≤ bitonicDepthBudget b := by
    cases b <;> simp only [bitonicDepthBudget] <;> omega
  simp only [A, bitonicDepthBudget]
  omega

def short (b : ℕ) (hb : b < 4) : Sorter (2^b) (A b) :=
  ⟨Bitonic.bitonicSort b, by
    rw [A, Nat.div_eq_of_lt hb, Nat.sub_zero]
    exact Bitonic.bitonicSort_depth_le_budget _, Bitonic.bitonicSort_sorts b⟩

def base16 : Sorter (2^4) 9 :=
  ⟨sixteen, sixteen_depth.le, sixteen_sorts⟩

/-- The sorter and its depth and correctness proofs are built together.
There is no choice of an oracle sorter for any of the recursive calls. -/
def columnPow : (b : ℕ) → Sorter (2^b) (A b)
  | 0 => short 0 (by decide)
  | 1 => short 1 (by decide)
  | 2 => short 2 (by decide)
  | 3 => short 3 (by decide)
  | b+4 => by
    rw [A_four, show 2^(b+4) = 2^4*2^b by rw [add_comm, pow_add]]
    exact sortByMerge (columnPow b) (merge base16 b)

def column (n : ℕ) : ComparatorNetwork n :=
  (columnPow (Nat.clog 2 n)).1.restrictWires n (Nat.le_pow_clog (by decide) n)

theorem column_sorts (n : ℕ) : (column n).Sorts :=
  restrictWires_sorts _ _ _ ((columnPow (Nat.clog 2 n)).2.2 Bool)

theorem column_depth_le_budget (n : ℕ) : (column n).depth ≤ A (Nat.clog 2 n) :=
  (restrictWires_depth_le _ _ _).trans (columnPow _).2.1

theorem column_bound {n b : ℕ} (h : n ≤ 2^b) : (column n).depth ≤ A b :=
  (column_depth_le_budget n).trans (A_mono (Nat.clog_le_of_le_pow h))

/-- 1,024 sorted packets of 512 positions, including any padding. -/
def packetMerge : Merger 1024 512 (1024*512) 143 :=
  merge (u := 10) (d := A 10) (columnPow 10) 9

theorem packetMerge_depth : packetMerge.1.depth ≤ 143 := packetMerge.2.1

theorem packetMerge_sorts (x : Fin (1024*512) → Bool)
    (h : ∀ i, Monotone (x ∘ block 1024 512 i)) : Monotone (packetMerge.1.exec x) := by
  obtain ⟨ℓ,hl⟩ := runs_of_sorted x h
  exact (packetMerge.2.2 ℓ x hl).monotone

theorem budgets : A 9 = 43 ∧ A 10 = 53 ∧ A 14 = 102 ∧ A 18 = 167 ∧
    A 19 = 186 ∧ A 24 = 294 ∧ A 25 = 319 ∧ A 26 = 345 ∧ A 27 = 372 := by
  decide +kernel

end AKS701
