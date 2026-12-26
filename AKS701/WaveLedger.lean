import AKS701.WaveReceiver

/-! Finite subtree support and exact volume at every active node.
The occupancy inequalities use the full previous sibling subtrees,
including the thin bottom phase. -/
namespace AKS701.Wave
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Param}
variable {d n t r : ℕ} {x : Node Z}

abbrev State (Z : Param) (n : ℕ) := Node Z → Cell n
abbrev Outputs (Z : Param) (n : ℕ) := Node Z → Out Z n
def incoming (o : Outputs Z n) : Node Z → Data n
  | [] => 0
  | i::x => (o x).dn i
def move (o : Outputs Z n) (x : Node Z) : Cell n :=
  ⟨incoming o x,∑ i : Fin Z.b, (o (i::x)).up⟩
def localBag (d t : ℕ) (f : State Z n) (x : Node Z) :=
  (f x).atTimes (fromTop Z d t x.length) (fromBot Z d t x.length)

def treeSum {α : Type} [AddCommMonoid α] (g : Node Z → α) : ℕ → Node Z → α
  | 0, _ => 0
  | r+1, x => g x + ∑ i : Fin Z.b, treeSum g r (i::x)
def subtree {α : Type} [AddCommMonoid α] (d : ℕ) (g : Node Z → α) (x : Node Z) :=
  treeSum g (d+1-x.length) x
def bank (d t : ℕ) (f : State Z n) := subtree d (localBag d t f)
def heap (d : ℕ) (f : State Z n) := subtree d (fun x => (f x).live)
def tail (d : ℕ) (f : State Z n) : ℕ → Node Z → Data n
  | 0, x => heap d f x
  | r+1, x => ∑ i : Fin Z.b, tail d f r (i::x)

variable {f : State Z n} {o : Outputs Z n}

theorem subtree_eq {α : Type} [AddCommMonoid α] (g : Node Z → α) (h : x.length ≤ d) :
    subtree d g x = g x + ∑ i : Fin Z.b, subtree d g (i::x) := by
  unfold subtree
  rw [show d+1-x.length = d-x.length+1 by omega,treeSum]
  simp only [List.length_cons,Nat.add_sub_add_right]

theorem subtree_zero {α : Type} [AddCommMonoid α] (g : Node Z → α) (h : d < x.length) :
    subtree d g x = 0 := by
  rw [subtree,show d+1-x.length = 0 by omega,treeSum]

theorem erase_bank (d t : ℕ) (f : State Z n) (x : Node Z) : erase (bank d t f x) = heap d f x := by
  unfold bank heap subtree
  generalize d+1-x.length = k
  induction k generalizing x with
  | zero => simp [treeSum,Circuit.erase]
  | succ k ih =>
    rw [treeSum,treeSum,erase_add,erase_sum]
    simp only [localBag,Cell.erase_times,ih]

def Support (d t : ℕ) (f : State Z n) : Prop := ∀ x, ¬On Z d t x.length → f x = Cell.nil n

theorem Support.empty (hs : Support d t f) (h : bot t < x.length) :
    heap d f x = 0 ∧ bank d t f x = 0 := by
  unfold heap bank subtree
  generalize d+1-x.length = k
  induction k generalizing x with
  | zero => simp [treeSum]
  | succ k ih =>
    have he := hs x (fun ha => h.not_ge ha.2.1)
    have hc (j : Fin Z.b) := ih (x := j::x) (by simp; omega)
    rw [treeSum,treeSum]
    simp only [localBag,he,Cell.nil_live,Cell.nil_times,zero_add]
    exact ⟨sum_eq_zero (fun j _ => (hc j).1),sum_eq_zero (fun j _ => (hc j).2)⟩

theorem heap_eq (h : Window Z d t) (hs : Support d t f) (x : Node Z) :
    heap d f x = (f x).live + ∑ i : Fin Z.b, heap d f (i::x) := by
  by_cases hi : x.length ≤ d
  · exact subtree_eq _ hi
  have hb : bot t < x.length := h.bottom.trans (by omega)
  rw [(hs.empty hb).1,hs x (fun ha => hb.not_ge ha.2.1),Cell.nil_live,zero_add]
  exact (sum_eq_zero fun i _ => (hs.empty (x := i::x) (by simp; omega)).1).symm

theorem heap_size (h : Window Z d t) (hs : Support d t f) (x : Node Z) :
    (heap d f x).card = (f x).live.card + ∑ i : Fin Z.b, (heap d f (i::x)).card := by
  rw [heap_eq h hs,Multiset.card_add,Multiset.card_sum]

theorem heap_le (h : Window Z d t) (hs : Support d t f) (x : Node Z) :
    heap d f x ≤ heap d f [] := by
  induction x with
  | nil => exact le_rfl
  | cons i x ih =>
    apply le_trans _ ih
    rw [heap_eq h hs x]
    exact (single_le_sum (f := fun j => heap d f (j::x)) (fun _ _ => Multiset.zero_le _)
      (mem_univ i)).trans (le_add_self)

theorem tail_le (h : Window Z d t) (hs : Support d t f) (x : Node Z) (r : ℕ) :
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

def blockSize (d t : ℕ) (f : State Z n) (x : Node Z) (i : Fin Z.b) :=
  span Z d (x.length+1) - ((heap d f (i::x)).card + gap d (t+1) (i::x))

structure Stock (d t : ℕ) (f : State Z n) : Prop where
  support : Support d t f
  cover : ∀ x, On Z d t x.length →
    (heap d f x).card + gap d t x = span Z d x.length
  packed : ∀ x, On Z d t x.length → x.length < bot t →
    cap Z d t x.length ≤ 2*(f x).live.card ∧ (f x).live.card ≤ 2*cap Z d t x.length ∧
    ∀ i : Fin Z.b, Z.b*(heap d f (i::x)).card + cap Z d t x.length ≤ Z.b*span Z d (x.length+1)
  ready : ∀ x, On Z d t x.length → Small Z d t x.length → Sliced 1 (f x).D

structure Emission (d t : ℕ) (f : State Z n) (x : Node Z) (v : Out Z n) : Prop where
  build : Build (localBag d t f x) (stamp (send Z d t x.length) v.all)
  split : Splits Z d t x.length →
    CutOutput v Z (cap Z d t x.length) (fringe Z d t x.length)
      (blockSize d t f x) (Small Z d t x.length)
  shut : ¬ Splits Z d t x.length → ∀ i, v.dn i = 0

def Play (d t : ℕ) (f : State Z n) (o : Outputs Z n) := ∀ x, Emission d t f x (o x)

theorem Param.u_eq (Z : Param) : Z.u = 2*2^(2*Z.z) := by rw [u,pow_succ']
theorem Param.u_two (Z : Param) : 2 ≤ Z.u := by
  rw [u_eq]; exact Nat.le_mul_of_pos_right _ (by positivity)
theorem Param.gu' (Z : Param) : Z.u ≤ Z.g := by
  have := Z.b_gt
  rw [← Z.bg]; exact Nat.le_mul_of_pos_left _ (by omega)
theorem Param.units (Z : Param) (s : ℕ) :
    2*(2^(2*Z.z)*(Z.b*s)) ≤ Z.g*s := by
  rw [← Z.bg, Z.u_eq]
  have h : 2*(2^(2*Z.z)*(Z.b*s)) = (2*Z.b*2^(2*Z.z))*s := by ring
  rw [h]; gcongr; omega

theorem Stock.room (st : Stock d t f) (h : Step Z d t) (hs : Splits Z d t x.length) (i : Fin Z.b) :
    (heap d f (i::x)).card + gap d (t+1) (i::x) ≤ span Z d (x.length+1) := by
  have hg := h.next.gap_le (x := i::x) hs.2
  rw [List.length_cons,down_cap hs.1] at hg
  rcases hs.1.2.1.eq_or_lt with hb|hb
  · have he := h.thin hs hb
    rw [span_step (h.toWindow.bound hs.1)] at he
    rw [(st.support.empty (x := i::x) (by simp; omega)).1,Multiset.card_zero,zero_add]
    apply Nat.le_of_mul_le_mul_left _ Z.g_pos
    exact hg.trans ((Nat.mul_le_mul_left 2 he).trans (Z.units _))
  · have he := (st.packed x hs.1 hb).2.2 i
    apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt Z.b_gt)
    have hh := (Nat.mul_le_mul_right _ Z.gu).trans hg
    rw [mul_assoc] at hh
    rw [mul_add]
    omega

theorem Stock.fill (st : Stock d t f) (h : Step Z d t) (hs : Splits Z d t x.length) (i : Fin Z.b) :
    (heap d f (i::x)).card + blockSize d t f x i + gap d (t+1) (i::x) = span Z d (x.length+1) := by
  have := st.room h hs i
  unfold blockSize
  omega

theorem Stock.allocate (st : Stock d t f) (h : Step Z d t) (hs : Splits Z d t x.length) :
    fringe Z d t x.length + (∑ i, blockSize d t f x i) + fringe Z d t x.length = (f x).live.card := by
  have he := sum_congr (s₁ := univ) rfl fun i _ => st.fill h hs i
  rw [sum_add_distrib,sum_add_distrib,gap_sum hs.1,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,← span_step (Z := Z) (h.toWindow.bound hs.1)] at he
  have hh := st.cover x hs.1
  rw [heap_size h.toWindow st.support] at hh
  omega

theorem Stock.density (st : Stock d t f) (h : Step Z d t) (hs : Splits Z d t x.length) :
    (f x).live.card ≤ 2*cap Z d t x.length ∧ cap Z d t x.length ≤ Z.u*(f x).live.card := by
  rcases hs.1.2.1.eq_or_lt with hb|hb
  · have he := st.cover x hs.1
    rw [heap_size h.toWindow st.support,sum_eq_zero (fun i _ =>
      by rw [(st.support.empty (x := i::x) (by simp; omega)).1, Multiset.card_zero]),add_zero] at he
    have hl : span Z d x.length ≤ cap Z d t x.length := by
      rw [h.bottom_ratio hb]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have hw := h.thin hs hb
    have hg := h.toWindow.gap_le (x := x) hs.1
    have hu := (Nat.mul_le_mul_right _ Z.gu').trans (hg.trans hw)
    rw [Z.u_eq,mul_comm 2 (2^(2*Z.z)),mul_assoc (2^(2*Z.z)) 2] at hu
    have hh := Nat.le_of_mul_le_mul_left hu (show 0 < 2^(2*Z.z) by positivity)
    refine ⟨by omega,hw.trans ?_⟩
    rw [Z.u_eq,mul_comm 2 (2^(2*Z.z)),mul_assoc (2^(2*Z.z)) 2]
    exact Nat.mul_le_mul_left _ (by omega)
  · obtain ⟨ht,hv,_⟩ := st.packed x hs.1 hb
    exact ⟨hv,ht.trans (Nat.mul_le_mul_right _ Z.u_two)⟩

end
end AKS701.Wave
