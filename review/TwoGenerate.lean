import AKS701.TwoAudit

/-!
# A total, deliberately slow generator of literal comparator layers

This is a separate bridge from existence to computability. It is not
an efficient way to find the successful shuffles of the packet construction.
It takes only the width, enumerates disjoint layers, and tests Boolean
inputs in order of depth. The proofs, including the termination proof,
are erased from the executable. No floating point or logarithms are used.

Do not run the examples at large widths. Even the representation of all
the candidates at a single depth can be prohibitively expensive.
-/
namespace AKS701.Second.Exhaustive
open SortingDepth Layers
universe u
set_option maxHeartbeats 2200000
variable {n d k : ℕ}

def gates (n : ℕ) : List (Comparator n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j =>
      if h : i < j then some ⟨i,j,h⟩ else none

theorem gate_mem (c : Comparator n) : c ∈ gates n := by
  obtain ⟨i,j,h⟩ := c
  exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_filterMap.mpr ⟨j,by simp,by simp [h]⟩⟩

private instance decideLayer (s : List (Comparator n)) : Decidable (IsParallelLayer s) := by
  unfold IsParallelLayer Comparator.overlaps
  infer_instance

/-- Lists of at most k pairwise disjoint comparators. The order in a
layer is not canonical, which makes this enumeration less efficient. -/
def stages (n : ℕ) : ℕ → List (List (Comparator n))
  | 0 => [[]]
  | k+1 =>
    let prior := stages n k
    [] :: (((gates n).flatMap fun c => prior.map (c :: ·)).filter
      fun s => decide (IsParallelLayer s))

theorem stage_iff (s : List (Comparator n)) (k : ℕ) :
    s ∈ stages n k ↔ s.length ≤ k ∧ IsParallelLayer s := by
  induction k generalizing s with
  | zero =>
    cases s <;> simp [stages,IsParallelLayer]
  | succ k ih =>
    cases s with
    | nil => simp [stages,IsParallelLayer]
    | cons c s =>
      constructor
      · intro h
        rw [stages,List.mem_cons] at h
        obtain ⟨hg,hp⟩ := List.mem_filter.mp (h.resolve_left (by simp))
        obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp hg
        obtain ⟨t,ht,he⟩ := List.mem_map.mp hm
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        exact ⟨Nat.succ_le_succ ((ih _).mp ht).1,of_decide_eq_true hp⟩
      · rintro ⟨hl,hp⟩
        have hs := (List.pairwise_cons.mp hp).2
        have h := (ih s).mpr ⟨Nat.le_of_succ_le_succ hl,hs⟩
        exact List.mem_cons.mpr (.inr (List.mem_filter.mpr
          ⟨List.mem_flatMap.mpr ⟨c,gate_mem c,List.mem_map.mpr ⟨s,h,rfl⟩⟩,
            decide_eq_true hp⟩))

theorem stage_complete (s : List (Comparator n)) :
    s ∈ stages n n ↔ IsParallelLayer s := by
  rw [stage_iff]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hn : (s.map Comparator.i).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun hov he => hov (Or.inl he)) h
  simpa using hn.length_le_card

def candidates (n : ℕ) : ℕ → List (Rows n)
  | 0 => [[]]
  | d+1 =>
    let tail := candidates n d
    (stages n n).flatMap fun s => tail.map (s :: ·)

theorem candidate_iff (K : Rows n) (d : ℕ) :
    K ∈ candidates n d ↔ K.length = d ∧ ∀ s ∈ K, IsParallelLayer s := by
  induction d generalizing K with
  | zero => cases K <;> simp [candidates]
  | succ d ih =>
    cases K with
    | nil => simp [candidates]
    | cons s K =>
      constructor
      · intro h
        rw [candidates] at h
        obtain ⟨a,ha,h'⟩ := List.mem_flatMap.mp h
        obtain ⟨t,ht,he⟩ := List.mem_map.mp h'
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        obtain ⟨hd,hp⟩ := (ih t).mp ht
        exact ⟨congrArg Nat.succ hd,List.forall_mem_cons.mpr ⟨(stage_complete a).mp ha,hp⟩⟩
      · rintro ⟨hl,hp⟩
        obtain ⟨ha,hk⟩ := List.forall_mem_cons.mp hp
        rw [candidates]
        exact List.mem_flatMap.mpr ⟨s,(stage_complete s).mpr ha,
          List.mem_map.mpr ⟨K,(ih K).mpr ⟨Nat.succ.inj hl,hk⟩,rfl⟩⟩

def test (K : Rows n) : Bool :=
  decide (∀ (v : Fin n → Bool) (i j : Fin n), i ≤ j →
    (ComparatorNetwork.mk K.flatten).exec v i ≤ (ComparatorNetwork.mk K.flatten).exec v j)

theorem test_sound {K : Rows n} (h : test K = true) :
    ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ := by
  apply zero_one_principle
  exact fun v _ _ hij => of_decide_eq_true h v _ _ hij

def solutions (n d : ℕ) := (candidates n d).filter test
def found (n d : ℕ) : Prop := (solutions n d).isEmpty = false
instance (n d : ℕ) : Decidable (found n d) := by unfold found; infer_instance

theorem found_of_sorter {G : ComparatorNetwork n} (h : ComparatorNetwork.Sorts.{0} G) :
    found n G.depth := by
  obtain ⟨K,hk,hp,hs⟩ := Layers.disjoint_sorter.{0} h
  have hm : K ∈ solutions n G.depth :=
    List.mem_filter.mpr ⟨(candidate_iff K _).mpr ⟨hk,hp⟩,
      decide_eq_true (fun v _ _ hij => hs Bool v hij)⟩
  unfold found
  cases ht : solutions n G.depth with
  | nil => simp [ht] at hm
  | cons => rfl

/-- Termination uses only the existence of a finite sorter, not a depth
bound from this project. The found predicate is executable. -/
theorem terminates (n : ℕ) : ∃ d, found n d :=
  ⟨_,found_of_sorter (bitonicNetwork_sorts n)⟩

def depth (n : ℕ) := Nat.find (terminates n)
def generate (n : ℕ) : Rows n := (solutions n (depth n)).headD []

theorem generated (n : ℕ) :
    (generate n).length = depth n ∧ (∀ l ∈ generate n, IsParallelLayer l) ∧
    ComparatorNetwork.Sorts.{u} ⟨(generate n).flatten⟩ := by
  have hf : found n (depth n) := Nat.find_spec (terminates n)
  have h : generate n ∈ solutions n (depth n) := by
    unfold generate
    unfold found at hf
    cases he : solutions n (depth n) with
    | nil => simp [he] at hf
    | cons => exact List.mem_cons_self
  obtain ⟨hc,ht⟩ := List.mem_filter.mp h
  obtain ⟨he,hp⟩ := (candidate_iff _ _).mp hc
  exact ⟨he,hp,test_sound ht⟩

/-- This comparison with the classical minimum takes place only in the proof. -/
theorem optimal (n : ℕ) : (generate n).length = minimum n := by
  classical
  obtain ⟨he,hp,hs⟩ := generated.{0} n
  apply le_antisymm
  · obtain ⟨G,hG,hD⟩ := Nat.find_spec (exists_sorting_depth n)
    have hd : G.depth = minimum n := hD
    rw [he,← hd]
    exact Nat.find_min' (terminates n) (found_of_sorter hG)
  · exact (minimum_le _ hs).trans (depth_le_of_decomposition _ _ ⟨hp,rfl⟩)

def wires (n : ℕ) : List (List (Fin n × Fin n)) :=
  (generate n).map (List.map fun c => (c.i,c.j))

theorem computed_table (n : ℕ) (hn : 1 ≤ n) : Table n ((wires n).length:ℝ) := by
  rw [wires,List.length_map,optimal]
  exact all_rows n hn

private theorem permutes (cs : List (Comparator n)) {α : Type u} [LinearOrder α]
    (v : Fin n → α) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, cs.foldl (fun x c => c.apply x) v i = v (π i) := by
  induction cs generalizing v with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | cons c cs ih =>
    rw [List.foldl_cons]
    obtain ⟨π,hπ⟩ := ih (c.apply v)
    rcases le_or_gt (v c.i) (v c.j) with h|h
    · exact ⟨π,fun i => (hπ i).trans (congrFun (c.apply_eq_of_le v h) _)⟩
    · exact ⟨π.trans (Equiv.swap c.i c.j),fun i => (hπ i).trans (c.apply_eq_swap v h _)⟩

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
  obtain ⟨_,hp,hs⟩ := generated.{u} n
  refine ⟨computed_table n hn,?_,?_⟩
  · intro layer hl
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hl
    constructor
    · intro p h
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      exact c.h
    · rw [List.pairwise_map]
      simpa only [IsParallelLayer,Comparator.overlaps,not_or,ne_eq] using hp row hr
  · intro α _ v
    rw [wires,← List.map_flatten,List.foldl_map]
    exact ⟨fun _ _ hij => hs α v hij,permutes (generate n).flatten v⟩

#check generated
#check optimal
#check computed_table
#check computed_wiring
#print axioms generated
#print axioms optimal
#print axioms computed_table
#print axioms computed_wiring

-- Computation, not a shortcut used to prove the theorems.
#eval wires 1
#eval wires 2
#eval wires 3
#eval wires 4

end AKS701.Second.Exhaustive
