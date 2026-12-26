import AKS701.Finish
import AKS701.Layers

/-!
# Sorting networks of depth at most (701/3) log₂ n

These theorems are unconditional. In particular, the power construction
is the tree itself for all d ≥ 10, with no auxiliary existence hypothesis.
See `layers_701` for a statement using disjoint layers instead of a minimum
or a depth function.
-/
namespace AKS701
open SortingDepth Filter
universe u

theorem power_701 (d : ℕ) (hd : 10 ≤ d) :
    ∃ S : ComparatorNetwork (8^d), ComparatorNetwork.Sorts.{u} S ∧ S.depth + 2192 ≤ 701*d := by
  obtain ⟨G,hs,hD⟩ := Tree.power d hd
  exact ⟨G,zero_one_principle _ (hs Bool),hD⟩

theorem remaining_proved : Remaining := fun d hd => Tree.power d (by omega)

theorem offset_701 (n : ℕ) (hn : 2^27 < n) :
    ∃ S : ComparatorNetwork n, ComparatorNetwork.Sorts.{u} S ∧
      (S.depth:ℝ) ≤ 701/3 * Real.logb 2 n - 1491 := by
  obtain ⟨G,hs,hD⟩ := offset_of_remaining remaining_proved hn
  exact ⟨G,zero_one_principle _ (hs Bool),hD⟩

theorem network_701 (n : ℕ) (hn : 0 < n) :
    ∃ S : ComparatorNetwork n, ComparatorNetwork.Sorts.{u} S ∧
      (S.depth:ℝ) ≤ 701/3 * Real.logb 2 n := by
  by_cases h : 2^27 < n
  · obtain ⟨G,hs,hD⟩ := offset_701.{u} n h
    exact ⟨G,hs,by linarith⟩
  · obtain ⟨G,hs,hD⟩ := finite_network hn (by omega)
    exact ⟨G,zero_one_principle _ (hs Bool),hD⟩

theorem minimum_701 (n : ℕ) (hn : 0 < n) :
    (minimum n : ℝ) ≤ 701/3 * Real.logb 2 n :=
  Achieved.minimum (network_701.{0} n hn)

theorem minimum_offset_701 (n : ℕ) (hn : 2^27 < n) :
    (minimum n : ℝ) ≤ 701/3 * Real.logb 2 n - 1491 :=
  Achieved.minimum (offset_701.{0} n hn)

noncomputable def certificate_701 : UpperBoundCertificate (701/3) (-1491) :=
  candidateCertificate remaining_proved

theorem limsup_701 :
    limsup (fun n : ℕ => (minimum n : ℝ) / Real.logb 2 n) atTop ≤ 701/3 :=
  certificate_701.limsup_bound

/-- Formulation in terms of literal lists of layers. One list works for
every input and ordered key type in the given universe. The comparator
type enforces i < j. Execution sends min to i and max to j. -/
theorem layers_701 (n : ℕ) (hn : 0 < n) :
    ∃ K : List (List (Comparator n)),
      (∀ l ∈ K, l.Pairwise fun a b =>
        a.i ≠ b.i ∧ a.i ≠ b.j ∧ a.j ≠ b.i ∧ a.j ≠ b.j) ∧
      (∀ (α : Type u) [LinearOrder α] (v : Fin n → α),
        Monotone (K.flatten.foldl (fun x c => c.apply x) v)) ∧
      (K.length : ℝ) ≤ 701/3 * Real.logb 2 n := by
  obtain ⟨G,hs,hD⟩ := network_701.{0} n hn
  obtain ⟨K,hk,hp,he⟩ := Layers.disjoint_sorter.{u} hs
  refine ⟨K,?_,he,by rwa [hk]⟩
  intro l hl
  simpa only [IsParallelLayer,Comparator.overlaps,not_or,ne_eq] using hp l hl

theorem layers_power_701 (d : ℕ) (hd : 10 ≤ d) :
    ∃ K : List (List (Comparator (8^d))), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧ K.length + 2192 ≤ 701*d := by
  obtain ⟨G,hs,hD⟩ := Tree.power d hd
  obtain ⟨K,hk,hp,he⟩ := Layers.disjoint_sorter.{u} hs
  exact ⟨K,hp,he,by rwa [hk]⟩

theorem layers_offset_701 (n : ℕ) (hn : 2^27 < n) :
    ∃ K : List (List (Comparator n)), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧
      (K.length : ℝ) ≤ 701/3 * Real.logb 2 n - 1491 := by
  obtain ⟨G,hs,hD⟩ := offset_701.{0} n hn
  obtain ⟨K,hk,hp,he⟩ := Layers.disjoint_sorter.{u} hs
  exact ⟨K,hp,he,by rwa [hk]⟩

end AKS701
