import AKS701.Emulate

/-! Compilation of local sorts and padded multiway merges on arbitrary
available packets. Compare-exchanges on known padding are eliminated by
the preceding simulation theorem. -/
namespace AKS701.Circuit
open Finset
noncomputable section
variable {m n k t u d b : ℕ}

theorem flatten_fn {α β : Type} (x : Fin m → α) (g : α → List β) :
    ((List.ofFn x).flatMap g : Multiset β) = ∑ i, (g (x i) : Multiset β) := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ,List.flatMap_cons,← Multiset.coe_add,Fin.sum_univ_succ,ih]

theorem depad_order {x : List (Slot n)} (hx : x.Pairwise (· ≤ ·)) :
    Ordered (x.flatMap visible) := by
  rw [Ordered,List.pairwise_flatMap]
  constructor
  · intro a _
    induction a using WithTop.recTopCoe <;> simp
  · apply hx.imp
    intro a b hab x hx y hy
    induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe <;>
      simp_all

theorem ordered_output (S : ComparatorNetwork m) (x : Fin m → Slot n) (t : ℕ)
    (hd : S.depth ≤ d) (hs : ∀ p b, Monotone (S.exec (test p b ∘ x))) :
    ∃ y : Packet n, Ordered y ∧ Build (stamp t (contents x)) (stamp (t+d) y) := by
  obtain ⟨y,hy,he⟩ := emulate S x t hd
  refine ⟨(List.ofFn y).flatMap visible, depad_order ?_,?_⟩
  · rw [List.pairwise_ofFn]
    intro i j hij
    apply test_order
    intro p b
    have h := hs p b
    rw [← he] at h
    exact h hij.le
  · rw [flatten_fn]
    exact hy

theorem pack_list (x : List (Slot n)) (hm : x.length = m) :
    ∃ v : Fin m → Slot n, List.ofFn v = x := by
  subst m
  exact ⟨x.get,List.ofFn_get x⟩

def prepare (x : Packet n) (m : ℕ) : List (Slot n) :=
  x.map (fun a : Key n => (↑a : Slot n)) ++ List.replicate (m-x.length) ⊤

theorem prepare_eq (x : Packet n) (h : x.length ≤ m) :
    ∃ v : Fin m → Slot n, contents v = ↑x ∧ (Ordered x → Monotone v) := by
  obtain ⟨v,hv⟩ := pack_list (prepare x m) (m := m) (by simp [prepare]; omega)
  refine ⟨v,?_,?_⟩
  · have h₁ (l : Packet n) : (l.map (fun a : Key n => (↑a : Slot n))).flatMap visible = l := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.map_cons,List.flatMap_cons,visible_key,ih]; rfl
    have h₂ (k : ℕ) : (List.replicate k (⊤ : Slot n)).flatMap visible = [] := by
      induction k <;> simp [List.replicate_succ, *]
    change (∑ i, (visible (v i) : Data n)) = _
    rw [← flatten_fn,hv,prepare,List.flatMap_append,h₁,h₂,List.append_nil]
  · intro ho
    have hl : (List.ofFn v).Pairwise (· ≤ ·) := by
      rw [hv,prepare,List.pairwise_append]
      refine ⟨?_,?_,?_⟩
      · rw [List.pairwise_map]
        exact (show x.Pairwise (· ≤ ·) from ho).imp (fun h => WithTop.coe_le_coe.mpr h)
      · simp
      · intro a _ b hb
        simp only [List.mem_replicate] at hb
        rw [hb.2]
        exact le_top
    intro i j hij
    rcases hij.eq_or_lt with rfl|hij
    · exact le_rfl
    exact List.pairwise_ofFn.mp hl hij

theorem sort (M : Data n) (h : M.card ≤ 2^b) (t : ℕ) :
    ∃ y : Packet n, Ordered y ∧ Build (stamp t M) (stamp (t+A b) y) := by
  obtain ⟨v,hv,_⟩ := prepare_eq M.toList (m := 2^b) (by simpa using h)
  rw [Multiset.coe_toList] at hv
  rw [← hv]
  exact ordered_output (columnPow b).1 v t (columnPow b).2.1
    (fun _ _ => (columnPow b).2.2 Bool _)

def grid (x : Fin k → Fin m → Slot n) (i : Fin (k*m)) :=
  x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem grid_at (x : Fin k → Fin m → Slot n) (i : Fin k) :
    grid x ∘ block k m i = x i := by
  funext j
  have e : block k m i j = finProdFinEquiv (i,j) :=
    Fin.ext (by simp [block_val,finProdFinEquiv,add_comm,mul_comm])
  simp only [Function.comp_apply,e,grid,Equiv.symm_apply_apply]

theorem grid_contents (x : Fin k → Fin m → Slot n) :
    contents (grid x) = ∑ i, contents (x i) := by
  unfold contents
  rw [← Equiv.sum_comp finProdFinEquiv (fun i => live (grid x i)),Fintype.sum_prod_type]
  simp only [grid,Equiv.symm_apply_apply]

theorem merge_many (M : Merger k m (k*m) d) (x : Fin k → Packet n)
    (ho : ∀ i, Ordered (x i)) (hl : ∀ i, (x i).length ≤ m) (t : ℕ) :
    ∃ y : Packet n, Ordered y ∧
      Build (stamp t (∑ i, (x i : Data n))) (stamp (t+d) y) := by
  choose v hv hm using fun i => prepare_eq (x i) (hl i)
  have he : contents (grid v) = ∑ i, (x i : Data n) := by
    rw [grid_contents]; simp_rw [hv]
  rw [← he]
  apply ordered_output M.1 (grid v) t M.2.1
  intro p b
  have ht (i : Fin k) : Monotone ((test p b ∘ grid v) ∘ block k m i) := by
    rw [Function.comp_assoc,grid_at]
    exact (test_mono p b).comp (hm i (ho i))
  obtain ⟨ℓ,hℓ⟩ := runs_of_sorted _ ht
  exact (M.2.2 ℓ _ hℓ).monotone

theorem merge_1024 (x : Fin 1024 → Packet n)
    (ho : ∀ i, Ordered (x i)) (hl : ∀ i, (x i).length ≤ 512) (t : ℕ) :
    ∃ y : Packet n, Ordered y ∧
      Build (stamp t (∑ i, (x i : Data n))) (stamp (t+143) y) :=
  merge_many packetMerge x ho hl t

end
end AKS701.Circuit
