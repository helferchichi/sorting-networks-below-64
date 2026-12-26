module
public import AKS.Bitonic.Shrink
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Parallel replicas, with arbitrary order-preserving placements. -/
namespace AKS701
open ComparatorNetwork

variable {k m n : ℕ} {α : Type*} [LinearOrder α]

def Separated (e : Fin k → Fin m ↪o Fin n) : Prop :=
  ∀ i j, i ≠ j → ∀ a b, e i a ≠ e j b

def copies (e : Fin k → Fin m ↪o Fin n) (A : ComparatorNetwork m) :
    ComparatorNetwork n :=
  ⟨(List.finRange k).flatMap fun i => (A.scatterEmbed n (e i)).comparators⟩

theorem copies_depth {e : Fin k → Fin m ↪o Fin n} (he : Separated e)
    (A : ComparatorNetwork m) : (copies e A).depth ≤ A.depth := by
  apply depth_flatMap_disjoint _ (fun i => (A.scatterEmbed n (e i)).comparators)
  · exact fun i _ => depth_scatterEmbed_le _ _ _
  · apply (List.nodup_finRange k).imp
    intro i j hij a ha b hb
    simp only [scatterEmbed, List.mem_map] at ha hb
    obtain ⟨c, _, rfl⟩ := ha
    obtain ⟨d, _, rfl⟩ := hb
    exact ⟨⟨he i j hij _ _, he i j hij _ _⟩, he i j hij _ _, he i j hij _ _⟩

theorem copies_exec {e : Fin k → Fin m ↪o Fin n} (he : Separated e)
    (A : ComparatorNetwork m) (x : Fin n → α) (i : Fin k) :
    (copies e A).exec x ∘ e i = A.exec (x ∘ e i) := by
  let f := fun j => A.scatterEmbed n (e j)
  have ho (j : Fin k) (h : i ≠ j) (b : Fin m) : e i b ∉ Set.range (e j) :=
    fun ⟨a, ha⟩ => he i j h b a ha.symm
  have off (l : List (Fin k)) (hl : i ∉ l) (w : Fin n → α) :
      l.foldl (fun y j => (f j).exec y) w ∘ e i = w ∘ e i := by
    funext b
    exact foldl_exec_outside l f w _ fun j hj =>
      A.scatterEmbed_comparators_outside _ _ _ (ho j (fun hh => hl (hh ▸ hj)) b)
  unfold copies
  rw [exec_flatMap _ f]
  obtain ⟨l, r, eq⟩ := List.append_of_mem (List.mem_finRange i)
  have hn := List.nodup_finRange k
  rw [eq] at hn ⊢
  obtain ⟨_,hr,hl⟩ := List.nodup_append.mp hn
  have hl' : i ∉ l := fun hh => hl i hh i (by simp) rfl
  have hr' : i ∉ r := (List.nodup_cons.mp hr).1
  rw [List.foldl_append, List.foldl_cons, off r hr']
  funext b
  rw [Function.comp_apply, show f i = A.scatterEmbed n (e i) from rfl,
    scatterEmbed_exec_inside, off l hl']

def block (k m : ℕ) (i : Fin k) : Fin m ↪o Fin (k*m) :=
  shiftEmb (i.val * m) (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt)

@[simp] theorem block_val (i : Fin k) (j : Fin m) :
    (block k m i j).val = i.val * m + j.val := rfl

theorem block_sep (k m : ℕ) : Separated (block k m) := by
  have lt (i j : Fin k) (h : i < j) (a b : Fin m) : block k m i a < block k m j b := by
    have hh : (i.val + 1)*m ≤ j.val*m := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at hh
    rw [Fin.lt_def, block_val, block_val]
    omega
  intro i j hij a b
  rcases lt_or_gt_of_ne hij with h|h
  · exact (lt _ _ h a b).ne
  · exact (lt _ _ h b a).ne'

/-- Even or odd wires in a vector of length twice m. -/
def lane (m : ℕ) (i : Fin 2) : Fin m ↪o Fin (m*2) :=
  OrderEmbedding.ofStrictMono (fun j => ⟨j.val * 2 + i.val, by omega⟩)
    (fun a b h => by simp only [Fin.lt_def] at *; omega)

@[simp] theorem lane_val (i : Fin 2) (j : Fin m) :
    (lane m i j).val = j.val * 2 + i.val := rfl

theorem lane_sep (m : ℕ) : Separated (lane m) := by
  intro i j hij a b
  simp only [ne_eq, Fin.ext_iff, lane_val] at *
  omega

theorem append_exec {A B : ComparatorNetwork m} {x : Fin m → α} :
    (A.append B).exec x = B.exec (A.exec x) := exec_append _ _ _

end AKS701
