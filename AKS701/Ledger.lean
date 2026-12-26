import AKS701.Guards

/-! Finite subtree ledgers, including the time stamp on every live wire.
The support bound is explicit; paths of arbitrary length are allowed. -/
namespace AKS701.Tree
open Circuit Finset
noncomputable section
variable {d n t r : ℕ} {x : Node}

abbrev State (n : ℕ) := Node → Cell n
abbrev Outputs (n : ℕ) := Node → Out n
def incoming (o : Outputs n) : Node → Data n
  | [] => 0
  | i::x => (o x).dn i
def move (o : Outputs n) (x : Node) : Cell n :=
  ⟨incoming o x,∑ i : Digit, (o (i::x)).up⟩
def localBag (d t : ℕ) (f : State n) (x : Node) :=
  (f x).atTimes (fromTop d t x.length) (fromBot d t x.length)

def treeSum {α : Type} [AddCommMonoid α] (g : Node → α) : ℕ → Node → α
  | 0, _ => 0
  | r+1, x => g x + ∑ i : Digit, treeSum g r (i::x)
def subtree {α : Type} [AddCommMonoid α] (d : ℕ) (g : Node → α) (x : Node) :=
  treeSum g (d+1-x.length) x
def bank (d t : ℕ) (f : State n) := subtree d (localBag d t f)
def heap (d : ℕ) (f : State n) := subtree d (fun x => (f x).live)
def tail (d : ℕ) (f : State n) : ℕ → Node → Data n
  | 0, x => heap d f x
  | r+1, x => ∑ i : Digit, tail d f r (i::x)

variable {f : State n} {o : Outputs n}

theorem subtree_eq {α : Type} [AddCommMonoid α] (g : Node → α) (h : x.length ≤ d) :
    subtree d g x = g x + ∑ i : Digit, subtree d g (i::x) := by
  unfold subtree
  rw [show d+1-x.length = d-x.length+1 by omega,treeSum]
  simp only [List.length_cons,Nat.add_sub_add_right]

theorem subtree_zero {α : Type} [AddCommMonoid α] (g : Node → α) (h : d < x.length) :
    subtree d g x = 0 := by
  rw [subtree,show d+1-x.length = 0 by omega,treeSum]

theorem erase_bank (d t : ℕ) (f : State n) (x : Node) : erase (bank d t f x) = heap d f x := by
  unfold bank heap subtree
  generalize d+1-x.length = k
  induction k generalizing x with
  | zero => simp [treeSum,Circuit.erase]
  | succ k ih =>
    rw [treeSum,treeSum,erase_add,erase_sum]
    simp only [localBag,Cell.erase_times,ih]

def Support (d t : ℕ) (f : State n) : Prop := ∀ x, ¬Active d t x.length → f x = Cell.nil n

theorem Support.empty (hs : Support d t f) (h : bot t < x.length) :
    heap d f x = 0 ∧ bank d t f x = 0 := by
  unfold heap bank subtree
  generalize d+1-x.length = k
  induction k generalizing x with
  | zero => simp [treeSum]
  | succ k ih =>
    have he := hs x (fun ha => h.not_ge ha.2.1)
    have hc (j : Digit) := ih (x := j::x) (by simp; omega)
    rw [treeSum,treeSum]
    simp only [localBag,he,Cell.nil_live,Cell.nil_times,zero_add]
    exact ⟨sum_eq_zero (fun j _ => (hc j).1),sum_eq_zero (fun j _ => (hc j).2)⟩

theorem heap_eq (h : Window d t) (hs : Support d t f) (x : Node) :
    heap d f x = (f x).live + ∑ i : Digit, heap d f (i::x) := by
  by_cases hi : x.length ≤ d
  · exact subtree_eq _ hi
  have hb : bot t < x.length := h.bottom.trans (by omega)
  rw [(hs.empty hb).1,hs x (fun ha => hb.not_ge ha.2.1),Cell.nil_live,zero_add]
  exact (sum_eq_zero fun i _ => (hs.empty (x := i::x) (by simp; omega)).1).symm

theorem heap_size (h : Window d t) (hs : Support d t f) (x : Node) :
    (heap d f x).card = (f x).live.card + ∑ i : Digit, (heap d f (i::x)).card := by
  rw [heap_eq h hs,Multiset.card_add,Multiset.card_sum]

theorem heap_le (h : Window d t) (hs : Support d t f) (x : Node) :
    heap d f x ≤ heap d f [] := by
  induction x with
  | nil => exact le_rfl
  | cons i x ih =>
    apply le_trans _ ih
    rw [heap_eq h hs x]
    exact (single_le_sum (f := fun j => heap d f (j::x)) (fun _ _ => Multiset.zero_le _)
      (mem_univ i)).trans (le_add_self)

theorem tail_le (h : Window d t) (hs : Support d t f) (x : Node) (r : ℕ) :
    tail d f r x ≤ heap d f x := by
  induction r generalizing x with
  | zero => exact le_rfl
  | succ r ih =>
    rw [tail,heap_eq h hs x]
    exact (sum_le_sum (fun i _ => ih (i::x))).trans le_add_self

theorem Support.empty_tail (hs : Support d t f) (h : bot t < x.length) (r : ℕ) :
    tail d f r x = 0 := by
  induction r generalizing x with
  | zero => exact (hs.empty h).1
  | succ r ih => rw [tail]; exact sum_eq_zero fun i _ => ih (by simp; omega)

def blockSize (d t : ℕ) (f : State n) (x : Node) (i : Digit) :=
  span d (x.length+1) - ((heap d f (i::x)).card + gap d (t+1) (i::x))

/-- The non-bottom inequality records the true old subtree occupancy
needed to reserve the next end guards. -/
structure Stock (d t : ℕ) (f : State n) : Prop where
  support : Support d t f
  cover : ∀ x, Active d t x.length →
    (heap d f x).card + gap d t x = span d x.length
  packed : ∀ x, Active d t x.length → x.length < bot t →
    32*(f x).live.card ≤ 35*cap d t x.length ∧
    ∀ i : Digit, 8*(heap d f (i::x)).card + cap d t x.length ≤ 8*span d (x.length+1) ∧
      16*span d (x.length+1) ≤ 16*(heap d f (i::x)).card + 3*cap d t x.length
  ready : ∀ x, Active d t x.length → Ready (f x) (cap d t x.length)
    (fromTop d t x.length) (fromBot d t x.length) (clock d t x.length)

structure Emission (d t : ℕ) (f : State n) (x : Node) (v : Out n) : Prop where
  build : Build (localBag d t f x) (stamp (send d t x.length) v.all)
  split : Splits d t x.length →
    CutOutput v (outWidth (cap d t x.length)) (fringe d t x.length)
      (blockSize d t f x) (Cut.bulk (cap d t x.length)) (limit (cap d t x.length) (fringe d t x.length))
      (Cut.μ * cap d t x.length)
  shut : ¬ Splits d t x.length → ∀ i, v.dn i = 0

def Play (d t : ℕ) (f : State n) (o : Outputs n) := ∀ x, Emission d t f x (o x)

theorem Stock.room (st : Stock d t f) (h : Step d t) (hs : Splits d t x.length) (i : Digit) :
    (heap d f (i::x)).card + gap d (t+1) (i::x) ≤ span d (x.length+1) := by
  have hg := h.next.gap_le (x := i::x) hs.2
  rw [List.length_cons,down_cap hs.1] at hg
  rcases hs.1.2.1.eq_or_lt with hb|hb
  · have he := h.thin hs hb
    rw [span_step (h.toWindow.bound hs.1)] at he
    rw [(st.support.empty (x := i::x) (by simp; omega)).1,Multiset.card_zero]
    omega
  · have := ((st.packed x hs.1 hb).2 i).1
    omega

theorem Stock.fill (st : Stock d t f) (h : Step d t) (hs : Splits d t x.length) (i : Digit) :
    (heap d f (i::x)).card + blockSize d t f x i + gap d (t+1) (i::x) = span d (x.length+1) := by
  have := st.room h hs i
  unfold blockSize
  omega

theorem Stock.allocate (st : Stock d t f) (h : Step d t) (hs : Splits d t x.length) :
    fringe d t x.length + (∑ i, blockSize d t f x i) + fringe d t x.length = (f x).live.card := by
  have he := sum_congr (s₁ := univ) rfl fun i _ => st.fill h hs i
  rw [sum_add_distrib,sum_add_distrib,gap_sum hs.1,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,← span_step (h.toWindow.bound hs.1)] at he
  have hh := st.cover x hs.1
  rw [heap_size h.toWindow st.support] at hh
  omega

theorem Stock.density (st : Stock d t f) (h : Step d t) (ha : Active d t x.length) :
    32*(f x).live.card ≤ 35*cap d t x.length := by
  rcases ha.2.1.eq_or_lt with hb|hb
  · have he := st.cover x ha
    rw [heap_size h.toWindow st.support] at he
    have hl : span d x.length ≤ cap d t x.length := by
      rw [h.bottom_ratio hb]; exact Nat.le_mul_of_pos_left _ (by positivity)
    omega
  · exact (st.packed x ha hb).1
end
end AKS701.Tree
