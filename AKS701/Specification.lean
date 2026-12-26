import AKS701.Main

/-!
# The bound stated using just pairs of wire indices

The theorem statement below is deliberately independent of every local
definition: even comparator execution is written out. The output is both
nondecreasing and a permutation of the input, including for repeated keys.
-/
namespace AKS701
universe u
variable {n : ℕ}

private def wirePair (c : Comparator n) := (c.i, c.j)

private theorem permutes (cs : List (Comparator n)) {α : Type u} [LinearOrder α]
    (v : Fin n → α) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, cs.foldl (fun x c => c.apply x) v i = v (π i) := by
  induction cs generalizing v with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | cons c cs ih =>
    rw [List.foldl_cons]
    obtain ⟨π, hπ⟩ := ih (c.apply v)
    rcases le_or_gt (v c.i) (v c.j) with h | h
    · exact ⟨π, fun i => (hπ i).trans (congrFun (c.apply_eq_of_le v h) _)⟩
    · exact ⟨π.trans (Equiv.swap c.i c.j), fun i => (hπ i).trans (c.apply_eq_swap v h _)⟩

/-- A single schedule for all inputs. Within a layer, the ordered pairs
are pairwise wire-disjoint. Only the permutation witnessing preservation
of the input multiset is allowed to depend on the input. -/
theorem verified_701 (n : ℕ) (hn : 0 < n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (701 : ℝ) / 3 * Real.logb 2 n ∧
      (∀ layer ∈ L, (∀ p ∈ layer, p.1 < p.2) ∧
        layer.Pairwise fun p q =>
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∀ (α : Type u) [LinearOrder α] (v : Fin n → α),
        let y := L.flatten.foldl (fun x p k =>
          if k = p.1 then min (x p.1) (x p.2)
          else if k = p.2 then max (x p.1) (x p.2)
          else x k) v
        (∀ i j, i ≤ j → y i ≤ y j) ∧
          ∃ π : Equiv.Perm (Fin n), ∀ i, y i = v (π i) := by
  obtain ⟨K, hp, hs, hd⟩ := layers_701.{u} n hn
  refine ⟨K.map (List.map wirePair), by simpa using hd, ?_, ?_⟩
  · intro layer hl
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hl
    constructor
    · intro p h
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
      exact c.h
    · rw [List.pairwise_map]
      exact hp row hr
  · intro α _ v
    rw [← List.map_flatten, List.foldl_map]
    exact ⟨fun _ _ hij => hs α v hij, permutes K.flatten v⟩

/-- Convert a depth witness to a list of pairs. The permutation can depend
on the input, but the entire list of disjoint layers is chosen first. -/
theorem Achieved.wires {r : ℝ} (h : Achieved n r) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ r ∧
      (∀ layer ∈ L, (∀ p ∈ layer, p.1 < p.2) ∧
        layer.Pairwise fun p q =>
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∀ (α : Type u) [LinearOrder α] (v : Fin n → α),
        let y := L.flatten.foldl (fun x p k =>
          if k = p.1 then min (x p.1) (x p.2)
          else if k = p.2 then max (x p.1) (x p.2)
          else x k) v
        (∀ i j, i ≤ j → y i ≤ y j) ∧
          ∃ π : Equiv.Perm (Fin n), ∀ i, y i = v (π i) := by
  obtain ⟨G,hG,hD⟩ := h
  obtain ⟨K,hk,hp,hs⟩ := Layers.disjoint_sorter.{u} hG
  have hd : (K.length:ℝ) ≤ r := by rwa [hk]
  refine ⟨K.map (List.map wirePair), by simpa using hd, ?_, ?_⟩
  · intro layer hl
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hl
    constructor
    · intro p h
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
      exact c.h
    · rw [List.pairwise_map]
      simpa only [IsParallelLayer,Comparator.overlaps,not_or,ne_eq] using hp row hr
  · intro α _ v
    rw [← List.map_flatten, List.foldl_map]
    exact ⟨fun _ _ hij => hs α v hij, permutes K.flatten v⟩

end AKS701
