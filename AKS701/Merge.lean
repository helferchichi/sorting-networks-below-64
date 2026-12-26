module
public import AKS701.Zip
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
/-!
# Multiway merge by odd-even subdivision

For the algorithm see Lee and Batcher, https://doi.org/10.1109/71.342136.
This module proves the binary-comparator result directly in the canonical model.
-/
namespace AKS701
open Finset

variable {k m n u d : ℕ}

def zeros (x : Fin n → Bool) : ℕ := ∑ i, if x i = false then 1 else 0

theorem zeros_exec (A : ComparatorNetwork n) (x : Fin n → Bool) :
    zeros (A.exec x) = zeros x := by
  unfold ComparatorNetwork.exec
  induction A.comparators generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, ih]
    rcases le_or_gt (x c.i) (x c.j) with h|h
    · rw [c.apply_eq_of_le x h]
    · unfold zeros
      simp only [c.apply_eq_swap x h]
      exact Equiv.sum_comp (Equiv.swap c.i c.j) (fun i => if x i = false then 1 else 0)

theorem exact_cut (x : Fin n → Bool) (h : Monotone x) : AtCut x (zeros x) := by
  obtain ⟨a,ha⟩ := Bitonic.mono_thr x h
  let t := min n a
  have hc (i : Fin n) : x i = false ↔ i.val < t := by
    rw [← Bool.not_eq_true, ha]
    unfold t
    omega
  have hz : zeros x = t := by
    unfold zeros
    rw [Finset.sum_boole, Nat.cast_id]
    have e : #{i | x i = false} = (univ : Finset (Fin t)).card := by
      apply card_bij (fun i hi => (⟨i.val, (hc i).mp (mem_filter.mp hi).2⟩ : Fin t))
      · exact fun _ _ => mem_univ _
      · exact fun _ _ _ _ he => Fin.ext (congrArg (@Fin.val t) he)
      · intro i _
        let j : Fin n := ⟨i.val, i.isLt.trans_le (min_le_left _ _)⟩
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, (hc j).mpr i.isLt⟩, rfl⟩
    simpa using e
  rw [hz]
  intro i
  rw [ha]
  unfold t
  omega

/-- The input consists of k consecutive blocks of size m. Each block i has
precisely ℓ i initial zeros. The independent n makes transport along
associativity of multiplication unnecessary in the recursive proof. -/
def Runs (m : ℕ) (ℓ : Fin k → ℕ) (x : Fin n → Bool) : Prop :=
  (∀ i, ℓ i ≤ m) ∧
  ∀ (i : Fin k) (j : Fin n) (r : ℕ), r < m → j.val = i.val*m+r → (x j = true ↔ ℓ i ≤ r)

def Merger (k m n d : ℕ) :=
  {A : ComparatorNetwork n // A.depth ≤ d ∧
    ∀ (ℓ : Fin k → ℕ) (x : Fin n → Bool), Runs m ℓ x → AtCut (A.exec x) (∑ i, ℓ i)}

def Sorter (n d : ℕ) :=
  {A : ComparatorNetwork n // A.depth ≤ d ∧ ComparatorNetwork.Sorts.{0} A}

def oneMerger (S : Sorter k d) : Merger k 1 k d := by
  refine ⟨S.1, S.2.1, fun ℓ x h => ?_⟩
  have he : zeros x = ∑ i, ℓ i := by
    apply sum_congr rfl
    intro i _
    have ht := h.2 i i 0 (by decide) (by simp)
    have hl := h.1 i
    cases e : x i <;> simp [e] at ht ⊢ <;> omega
  rw [← he, ← zeros_exec S.1 x]
  exact exact_cut _ (S.2.2 Bool x)

theorem split_runs {ℓ : Fin k → ℕ} {x : Fin ((k*m)*2) → Bool}
    (h : Runs (m*2) ℓ x) (z : Fin 2) :
    Runs m (fun i => (ℓ i + 1 - z.val)/2) (x ∘ lane (k*m) z) := by
  constructor
  · intro i
    have := h.1 i
    dsimp only
    omega
  · intro i j r hr hj
    rw [Function.comp_apply, h.2 i _ (r*2+z.val) (by omega) (by rw [lane_val, hj]; ring)]
    dsimp only
    omega

/-- Both recursive instances are disjoint; the toll is u, not 2u. -/
def doubleMerger (M : Merger (2^u) m (2^u*m) d) :
    Merger (2^u) (m*2) ((2^u*m)*2) (d+u) := by
  let k := 2^u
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
      _ = _ := by simp [sum_add_distrib]
  have ht : ∑ i, ℓ i = (∑ i, a i) + ∑ i, b i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by dsimp [a, b]; omega
  rw [append_exec, ht]
  exact zipper_spec u _ ha hb hg he

def merge (S : Sorter (2^u) d) : (v : ℕ) → Merger (2^u) (2^v) (2^u*2^v) (d+u*v)
  | 0 => by simpa only [pow_zero, mul_one, mul_zero, add_zero] using oneMerger S
  | v+1 => by
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_succ u v, ← Nat.add_assoc]
    exact doubleMerger (merge S v)

theorem runs_of_sorted (x : Fin (k*m) → Bool)
    (hs : ∀ i, Monotone (x ∘ block k m i)) : ∃ ℓ : Fin k → ℕ, Runs m ℓ x := by
  refine ⟨fun i => zeros (x ∘ block k m i), ?_, ?_⟩
  · intro i
    dsimp only [zeros]
    rw [Finset.sum_boole, Nat.cast_id]
    simpa using (card_le_univ (univ.filter (fun j => (x ∘ block k m i) j = false)))
  · intro i j r hr he
    have hj : j = block k m i ⟨r,hr⟩ := Fin.ext he
    rw [hj]
    exact exact_cut _ (hs i) ⟨r,hr⟩

/-- First sort k lists in parallel, then merge them. -/
def sortByMerge {c : ℕ} (S : Sorter m c) (M : Merger k m (k*m) d) :
    Sorter (k*m) (c+d) := by
  let C := copies (block k m) S.1
  refine ⟨C.append M.1,
    (ComparatorNetwork.depth_append_le _ _).trans
      (Nat.add_le_add ((copies_depth (block_sep k m) _).trans S.2.1) M.2.1), ?_⟩
  apply zero_one_principle
  intro x
  rw [append_exec]
  have hc (i : Fin k) : Monotone (C.exec x ∘ block k m i) := by
    unfold C
    rw [copies_exec (block_sep k m)]
    exact S.2.2 Bool _
  obtain ⟨ℓ, h⟩ := runs_of_sorted _ hc
  exact (M.2.2 ℓ _ h).monotone

end AKS701
