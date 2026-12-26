import AKS701.Circuit

/-!
# Physical interpretation

The labels on live wires need not be in the physical order. For each
comparison the smaller wire index receives the minimum and the larger the
maximum. The invariant is a multiset equality, so no wire or layer is
needed for a permutation of labels. Compilation is uniform in the input.
-/
namespace AKS701.Circuit
open Finset
noncomputable section
variable {n t u : ℕ}

def signal (G : ComparatorNetwork n) (i : Fin n) : Key n :=
  fun p => G.exec (fun j => p j) i

def label (G : ComparatorNetwork n) (b : Fin n → ℕ) (i : Fin n) :=
  single (signal G i) (b i)

def Present (A : Bag n) : Prop :=
  ∃ (G : ComparatorNetwork n) (b : Fin n → ℕ),
    (∀ i, wireTime G i ≤ b i) ∧ ∑ i, label G b i = A

def inputs (n : ℕ) : Data n := ∑ i : Fin n, ({fun p : Input n => p i} : Data n)

theorem initial (n : ℕ) : Present (stamp 0 (inputs n)) := by
  refine ⟨⟨[]⟩,fun _ => 0,fun i => le_rfl,?_⟩
  rw [inputs,stamp_sum]
  exact sum_congr rfl (fun i _ => (stamp_one (fun p : Input n => p i)).symm)

theorem split_two {M : Type} [AddCommMonoid M] (f : Fin n → M) {i j : Fin n}
    (hne : i ≠ j) :
    ∑ k, f k = f i + f j + ∑ k ∈ (univ.erase i).erase j, f k := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  rw [← add_sum_erase univ f (mem_univ i), ← add_sum_erase _ f hj,add_assoc]

theorem extract {A : Bag n} {G : ComparatorNetwork n} {b : Fin n → ℕ} {a : Key n}
    {s : Finset (Fin n)} (h : ∑ i ∈ s, label G b i = single a t + A) :
    ∃ i ∈ s, signal G i = a ∧ b i = t ∧ ∑ k ∈ s.erase i, label G b k = A := by
  have hm : (a,t) ∈ ∑ i ∈ s, label G b i := by rw [h]; simp [single]
  obtain ⟨i,hi,he⟩ := Multiset.mem_sum.mp hm
  simp only [label,single,Multiset.mem_singleton,Prod.mk.injEq] at he
  refine ⟨i,hi,he.1.symm,he.2.symm,?_⟩
  rw [← add_sum_erase _ _ hi,show label G b i = single a t by rw [label,he.1,he.2]] at h
  exact add_left_cancel h

theorem Present.delay {A : Bag n} {a : Key n} (h : Present (single a t + A))
    (hle : t ≤ u) : Present (single a u + A) := by
  obtain ⟨G,b,hb,he⟩ := h
  obtain ⟨i,hi,hs,ht,hr⟩ := extract he
  refine ⟨G,Function.update b i u,?_,?_⟩
  · intro k
    by_cases hx : k = i
    · subst k; simpa using (hb i).trans (ht.trans_le hle)
    · simpa [hx] using hb k
  rw [← add_sum_erase _ _ hi, ← hr]
  apply congrArg₂ (·+·)
  · simp [label,hs]
  · apply sum_congr rfl
    intro k hk
    simp [label,(mem_erase.mp hk).1]

def extend (G : ComparatorNetwork n) (c : Comparator n) : ComparatorNetwork n :=
  ⟨G.comparators ++ [c]⟩

theorem extend_signal (G : ComparatorNetwork n) (c : Comparator n) (i : Fin n) :
    signal (extend G c) i =
      if i = c.i then signal G c.i ⊓ signal G c.j
      else if i = c.j then signal G c.i ⊔ signal G c.j
      else signal G i := by
  funext p
  simp only [signal,extend,ComparatorNetwork.exec,List.foldl_append,List.foldl_cons,
    List.foldl_nil,Comparator.apply]
  split_ifs <;> rfl

theorem extend_time (G : ComparatorNetwork n) (c : Comparator n) (i : Fin n) :
    wireTime (extend G c) i =
      if i = c.i ∨ i = c.j then max (wireTime G c.i) (wireTime G c.j)+1
      else wireTime G i := by
  simp only [wireTime,extend,List.foldl_append,List.foldl_cons,List.foldl_nil,depthStep,
    Function.update_apply]
  split_ifs <;> first | rfl | tauto

theorem present_ordered (G : ComparatorNetwork n) (b : Fin n → ℕ)
    (hb : ∀ i, wireTime G i ≤ b i) {i j : Fin n} (hij : i < j)
    (hi : b i = t) (hj : b j = t) :
    Present (single (signal G i ⊓ signal G j) (t+1) +
      single (signal G i ⊔ signal G j) (t+1) +
        ∑ k ∈ (univ.erase i).erase j, label G b k) := by
  let c : Comparator n := ⟨i,j,hij⟩
  let d k := if k = i ∨ k = j then t+1 else b k
  refine ⟨extend G c,d,?_,?_⟩
  · intro k
    rw [extend_time]
    have := hb i
    have := hb j
    have := hb k
    dsimp only [c,d]
    split <;> omega
  rw [split_two _ hij.ne]
  apply congrArg₂ (·+·)
  · simp [label,d,extend_signal,c,hij.ne,hij.ne']
  · apply sum_congr rfl
    intro k hk
    simp only [mem_erase] at hk
    simp [label,d,extend_signal,c,hk.1,hk.2.1]

theorem Present.compare {A : Bag n} {x y : Key n} (h : Present (single x t + single y t + A)) :
    Present (single (x ⊓ y) (t+1) + single (x ⊔ y) (t+1) + A) := by
  obtain ⟨G,b,hb,he⟩ := h
  rw [add_assoc] at he
  obtain ⟨i,_,rfl,hi,hr⟩ := extract he
  obtain ⟨j,hj,rfl,ht,rfl⟩ := extract hr
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with hji|hij
  · rw [inf_comm,sup_comm,Finset.erase_right_comm]
    exact present_ordered G b hb hji ht hi
  · exact present_ordered G b hb hij hi ht

theorem Build.compile {A B : Bag n} (h : Build A B) :
    ∀ C, Present (A+C) → Present (B+C) := by
  induction h with
  | refl => exact fun _ h => h
  | delay a hle => exact fun _ h => h.delay hle
  | compare x y t => exact fun _ h => h.compare
  | @join M M' N N' _ _ ih ik =>
    intro C h
    rw [add_assoc] at h
    have h' := ih _ h
    rw [add_left_comm] at h'
    have h'' := ik _ h'
    rwa [add_left_comm,← add_assoc] at h''
  | thenDo _ _ ih ik => exact fun C h => ik C (ih C h)

theorem Build.present {A B : Bag n} (h : Build A B) (ha : Present A) : Present B :=
  by simpa using h.compile 0 (by simpa using ha)

/-- At the end, a key constant across permutations is already the correct
rank on its physical wire: all standard comparators fix the identity input. -/
theorem realize {A : Data n} (h : Build (stamp 0 (inputs n)) (stamp t A))
    (fixed : ∀ a ∈ A, ∀ p, a p = a 1) :
    ∃ G : ComparatorNetwork n, ComparatorNetwork.Sorts.{0} G ∧ G.depth ≤ t := by
  obtain ⟨G,b,hb,he⟩ := h.present (initial n)
  have hx (i : Fin n) : signal G i ∈ A ∧ b i = t := by
    have hm : (signal G i,b i) ∈ stamp t A := by
      rw [← he]
      exact Multiset.mem_sum.mpr ⟨i,mem_univ _,by simp [label,single]⟩
    obtain ⟨a,ha,h⟩ := Multiset.mem_map.mp hm
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact ⟨h₁ ▸ ha,h₂.symm⟩
  refine ⟨G,sorts_of_ranks _ ?_,depth_of_wireTime G (fun i => (hb i).trans_eq (hx i).2)⟩
  intro p
  have h₀ : G.exec (fun i => p i) = id := by
    funext i
    change signal G i p = _
    rw [fixed _ (hx i).1]
    exact congrFun (G.exec_eq_of_monotone (monotone_id : Monotone (id : Fin n → Fin n))) i
  rw [h₀]
  exact monotone_id

end
end AKS701.Circuit
