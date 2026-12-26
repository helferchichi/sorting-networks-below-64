import AKS701.Band.Receiver

/-! ## Band: Ledger -/

/-! Finite subtree support and exact volume at every active node.
The occupancy inequalities use the full previous sibling subtrees,
including the thin bottom phase. -/
namespace AKS701.Relay.Band
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Param}
variable {d n t r : ℕ} {x : Node Z}
variable [P : Plan Z d]
set_option linter.unusedSectionVars false

abbrev State (Z : Param) (n : ℕ) := Node Z → Cell n
abbrev Outputs (Z : Param) (n : ℕ) := Node Z → Out Z n
def incoming (o : Outputs Z n) : Node Z → Data n
  | [] => 0
  | i::x => (o x).dn i
def move (o : Outputs Z n) (x : Node Z) : Cell n :=
  ⟨incoming o x,∑ i : Fin Z.b, (o (i::x)).up⟩
def localBag (d t : ℕ) [Plan Z d] (f : State Z n) (x : Node Z) :=
  (f x).atTimes (fromTop Z d t x.length) (fromBot Z d t x.length)

def treeSum {α : Type} [AddCommMonoid α] (g : Node Z → α) : ℕ → Node Z → α
  | 0, _ => 0
  | r+1, x => g x + ∑ i : Fin Z.b, treeSum g r (i::x)
def subtree {α : Type} [AddCommMonoid α] (d : ℕ) (g : Node Z → α) (x : Node Z) :=
  treeSum g (d+1-x.length) x
def bank (d t : ℕ) [Plan Z d] (f : State Z n) := subtree d (localBag d t f)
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

theorem erase_bank (d t : ℕ) [Plan Z d] (f : State Z n) (x : Node Z) : erase (bank d t f x) = heap d f x := by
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

structure Stock (d t : ℕ) [Plan Z d] (f : State Z n) : Prop where
  support : Support d t f
  cover : ∀ x, On Z d t x.length →
    (heap d f x).card + gap d t x = span Z d x.length
  packed : ∀ x, On Z d t x.length → x.length < bot t →
    cap Z d t x.length ≤ 512*(f x).live.card ∧ 4*(f x).live.card ≤ cap Z d t x.length ∧
    ∀ i : Fin Z.b, 256*Z.b*(heap d f (i::x)).card + cap Z d t x.length ≤ 256*Z.b*span Z d (x.length+1) ∧
      4*Z.b*span Z d (x.length+1) ≤ 4*Z.b*(heap d f (i::x)).card + cap Z d t x.length
  slim : ∀ x, On Z d t x.length → t ≠ 1 → 4*Z.b*(f x).D.card ≤ cap Z d t x.length
  ready : ∀ x, On Z d t x.length → Small Z d t x.length → Sliced 1 (f x).D
  grouped : ∀ x, On Z d t x.length → Grouped Z d t x.length (f x).U
  fresh : ∀ x, On Z d t x.length → Turns t x.length → (f x).U = 0

structure Emission (d t : ℕ) [Plan Z d] (f : State Z n) (x : Node Z) (v : Out Z n) : Prop where
  build : Build (localBag d t f x) (stamp (send Z d t x.length) v.all)
  split : Splits Z d t x.length →
    CutOutput v Z (cap Z d t x.length) (fringe Z d t x.length)
      (blockSize d t f x) (Small Z d t x.length)
  shut : ¬ Splits Z d t x.length → ∀ i, v.dn i = 0
  bypass : Turns t x.length → v.up = (f x).live

def Play (d t : ℕ) [Plan Z d] (f : State Z n) (o : Outputs Z n) := ∀ x, Emission d t f x (o x)

theorem Stock.room (st : Stock d t f) (h : Step Z d t) (hs : Splits Z d t x.length) (i : Fin Z.b) :
    (heap d f (i::x)).card + gap d (t+1) (i::x) ≤ span Z d (x.length+1) := by
  have hg := h.next.gap_le (x := i::x) hs.2
  rw [List.length_cons] at hg
  have hd := (down_cap hs.1).2.1
  rcases hs.1.2.1.eq_or_lt with hb|hb
  · have he := h.thin hs hb
    rw [span_step (h.toWindow.bound hs.1)] at he
    rw [(st.support.empty (x := i::x) (by simp; omega)).1,Multiset.card_zero,zero_add]
    apply Nat.le_of_mul_le_mul_left _ Z.g_pos
    conv_rhs => rw [← Z.bg]; simp only [mul_assoc]
    omega
  · have he := ((st.packed x hs.1 hb).2.2 i).1
    have hh := (Nat.mul_le_mul_right _ Z.g_min).trans hg
    rw [mul_assoc] at hh
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 256*Z.b by have := Z.b_gt; positivity)
    rw [mul_add,mul_assoc 256 Z.b (gap _ _ _)]
    omega

theorem Stock.fill (st : Stock d t f) (h : Step Z d t) (hs : Splits Z d t x.length) (i : Fin Z.b) :
    (heap d f (i::x)).card + blockSize d t f x i + gap d (t+1) (i::x) = span Z d (x.length+1) := by
  have := st.room h hs i
  unfold blockSize
  omega

/-- The bound controls each downward output, not only the aggregate. -/
theorem Stock.short (st : Stock d t f) (h : Step Z d t) (hs : Splits Z d t x.length)
    (i : Fin Z.b) : 4*Z.b*blockSize d t f x i ≤ cap Z d (t+1) (x.length+1) := by
  apply le_trans _ (down_cap hs.1).1
  rcases hs.1.2.1.eq_or_lt with hb|hb
  · have hl : 4*span Z d x.length ≤ cap Z d t x.length := by
      rw [h.bottom_ratio hb]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
    rw [span_step (h.toWindow.bound hs.1),← mul_assoc] at hl
    exact (Nat.mul_le_mul_left _ (Nat.sub_le (span Z d (x.length+1)) _)).trans hl
  · have he := ((st.packed x hs.1 hb).2.2 i).2
    have hh := congrArg (fun s => 4*Z.b*s) (st.fill h hs i)
    simp only [mul_add] at hh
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
    4*(f x).live.card ≤ cap Z d t x.length ∧ 0 < (f x).live.card := by
  rcases hs.1.2.1.eq_or_lt with hb|hb
  · have he := st.cover x hs.1
    rw [heap_size h.toWindow st.support,sum_eq_zero (fun i _ =>
      by rw [(st.support.empty (x := i::x) (by simp; omega)).1, Multiset.card_zero]),add_zero] at he
    have hl : 4*span Z d x.length ≤ cap Z d t x.length := by
      rw [h.bottom_ratio hb]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
    have hw := h.thin hs hb
    have hg := h.toWindow.gap_le (x := x) hs.1
    have hu := (Nat.mul_le_mul_right _ Z.g_min).trans hg
    rw [mul_assoc] at hu
    have hv := congrArg (fun s => Z.b*s) he
    simp only [mul_add] at hv
    have hp := cap_pos Z d t x.length
    refine ⟨by omega,?_⟩
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hv
    omega
  · obtain ⟨ht,hv,_⟩ := st.packed x hs.1 hb
    have := cap_pos Z d t x.length
    exact ⟨hv,by omega⟩

end
end AKS701.Relay.Band

/-! ## Band: Movement -/

/-! Simultaneously choose all local circuits, then join them. At each
subtree boundary there is exactly one entering and one leaving packet. -/
namespace AKS701.Relay.Band
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Param}
variable {d n t : ℕ} {x : Node Z} {f : State Z n} {o : Outputs Z n}
variable [P : Plan Z d]
set_option linter.unusedSectionVars false

theorem Stock.emit (H : Tests) (st : Stock d t f) (h : Step Z d t) (x : Node Z) :
    ∃ v : Out Z n, Emission d t f x v := by
  by_cases ha : On Z d t x.length
  · have hr := st.ready x ha
    rcases h.dichotomy ha with hs|hu
    · obtain ⟨hw,ht⟩ := st.density h hs
      obtain ⟨v,hb,hv⟩ := splitter H h.toWindow ha (f x) hw ht hr (st.grouped x ha) (st.slim x ha) _ (st.allocate h hs)
      exact ⟨v,hb,fun _ => hv,fun hn => (hn hs).elim,fun ht => (h.not_turn hs ht).elim⟩
    · refine ⟨⟨(f x).live,fun _ => 0⟩,?_,fun hs => (h.not_turn hs hu).elim,fun _ _ => rfl,fun _ => rfl⟩
      simp only [Out.all,Out.down,sum_const_zero,add_zero,Cell.live,localBag,Cell.atTimes,stamp_add]
      obtain ⟨hs,hb⟩ := turn_budget h ha hu
      exact (Build.later _ hs).join (Build.later _ hb)
  · refine ⟨⟨0,fun _ => 0⟩,?_,fun hs => (ha hs.1).elim,fun _ _ => rfl,fun _ => by simp [st.support x ha]⟩
    simp [localBag,st.support x ha,Out.all,Out.down,Build.refl]

theorem Stock.play (H : Tests) (st : Stock d t f) (h : Step Z d t) : ∃ o, Play d t f o :=
  Classical.axiomOfChoice (st.emit H h)

theorem Play.size (p : Play d t f o) (x : Node Z) : (o x).all.card = (f x).live.card := by
  simpa [localBag] using (p x).build.erase_card.symm

theorem Play.up_le (p : Play d t f o) (x : Node Z) : (o x).up.card ≤ (f x).live.card := by
  rw [← p.size x,Out.all,Multiset.card_add]; omega

theorem Play.up_off (p : Play d t f o) (st : Stock d t f) (ha : ¬On Z d t x.length) :
    (o x).up = 0 := by
  have hh := p.up_le x
  rw [st.support x ha,Cell.nil_live,Multiset.card_zero] at hh
  exact Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)

theorem Play.up_empty (p : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (hi : x.length ≤ first Z d (t+1)) : (o x).up = 0 := by
  by_cases ha : On Z d t x.length
  · have hm := (first_spec Z d (t+1)).1
    have hk : x.length < first Z d (t+1) := by unfold On at ha; omega
    rcases h.dichotomy ha with hs|hu
    · have he := ((p x).split hs).upSize
      rw [fringe,if_neg hk.not_ge,mul_zero] at he
      exact Multiset.card_eq_zero.mp he
    · have := h.turn_up ha hu
      unfold On at *; omega
  · exact p.up_off st ha

theorem Play.inactive (p : Play d t f o) (st : Stock d t f) (h : Step Z d t) :
    Support d (t+1) (move o) := by
  intro x hn
  have hD : incoming o x = 0 := by
    cases x with
    | nil => rfl
    | cons j x => exact (p x).shut (fun hs => hn hs.2) j
  have hU (i : Fin Z.b) : (o (i::x)).up = 0 := by
    by_cases ha : On Z d t (x.length+1)
    · exact p.up_empty st h (by
        rw [List.length_cons]
        have := mt (h.to_parent ha) hn
        omega)
    · exact p.up_off st ha
  simp [move,Cell.nil,hD,hU]

theorem Play.up_same (p : Play d t f o) (h : Step Z d t) (x : Node Z)
    (i : Fin Z.b) : stamp (fromTop Z d (t+1) (i::x).length) (incoming o (i::x)) =
      stamp (send Z d t x.length) ((o x).dn i) := by
  by_cases hs : Splits Z d t x.length
  · rw [List.length_cons,down_time h hs,incoming]
  · rw [incoming,(p x).shut hs,stamp_zero,stamp_zero]

theorem tree_induction (d : ℕ) (P : Node Z → Prop)
    (outside : ∀ x, d < x.length → P x)
    (inside : ∀ x, x.length ≤ d → (∀ i, P (i::x)) → P x) (x : Node Z) : P x := by
  suffices ∀ k, d+1 ≤ k+x.length → P x from this (d+1) (by omega)
  intro k
  induction k generalizing x with
  | zero => intro h; apply outside; omega
  | succ k ih =>
    intro h
    by_cases hi : x.length ≤ d
    · exact inside x hi (fun i => ih _ (by simp; omega))
    · exact outside x (by omega)

theorem Play.subbuild (p : Play d t f o) (st : Stock d t f) (h : Step Z d t) (x : Node Z) :
    Build (bank d t f x + stamp (fromTop Z d (t+1) x.length) (incoming o x))
      (bank d (t+1) (move o) x + stamp (send Z d t x.length) (o x).up) := by
  induction x using tree_induction d with
  | outside x hx =>
    have hD := p.inactive st h x (fun ha => hx.not_ge (h.next.bound ha).le)
    have hd : incoming o x = 0 := congrArg Cell.D hD
    have hu := p.up_off (x := x) st (fun ha => hx.not_ge (h.toWindow.bound ha).le)
    rw [bank,bank,subtree_zero _ hx,subtree_zero _ hx,hu,hd,stamp_zero,stamp_zero]
    exact Build.refl _
  | inside x hx ih =>
    have hc := Build.sum (s := univ) (fun i _ => ih i)
    simp only [p.up_same h] at hc
    simp only [List.length_cons,sum_add_distrib] at hc
    rw [bank,bank,subtree_eq _ hx,subtree_eq _ hx]
    change Build (localBag d t f x + (∑ i : Fin Z.b, bank d t f (i::x)) + _)
      (localBag d (t+1) (move o) x + (∑ i : Fin Z.b, bank d (t+1) (move o) (i::x)) + _)
    apply (((p x).build.join (.refl _)).join (.refl _)).trans
    rw [Out.all,Out.down,stamp_add,stamp_sum]
    have hr := ((Build.refl (stamp (send Z d t x.length) (o x).up)).join hc).join
      (Build.refl (stamp (fromTop Z d (t+1) x.length) (incoming o x)))
    apply Build.trans _ (hr.trans _)
    · apply Build.eq; rw [add_assoc _ _ (∑ i : Fin Z.b, bank d t f (i::x))]
      rw [add_comm (∑ i : Fin Z.b, bank d t f (i::x))]
    · apply Build.eq
      rw [localBag,Cell.atTimes,move]
      simp only [stamp_sum,up_time h]
      exact (show ∀ a b c e : Bag n, a+(b+c)+e = e+c+b+a by
        intro a b c e
        rw [add_comm (a+_),add_comm a,add_comm b c,← add_assoc,← add_assoc]) _ _ _ _

def Launched (d t : ℕ) [Plan Z d] (f : State Z n) :=
  Build (stamp 0 (inputs n)) (bank d t f [])

theorem Play.advance (p : Play d t f o) (st : Stock d t f) (h : Step Z d t) (hb : Launched d t f) :
    Launched d (t+1) (move o) := by
  have he := p.subbuild st h []
  rw [incoming,p.up_empty st h (Nat.zero_le _),stamp_zero,stamp_zero,add_zero,add_zero] at he
  exact Build.trans hb he

theorem Play.conserve (p : Play d t f o) (st : Stock d t f) (h : Step Z d t) (x : Node Z) :
    (heap d f x).card + (incoming o x).card = (heap d (move o) x).card + (o x).up.card := by
  simpa only [erase_add,erase_bank,erase_stamp,Multiset.card_add] using
    (p.subbuild st h x).erase_card

theorem Play.enter (p : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (ha : On Z d (t+1) x.length) :
    (heap d (move o) x).card = (heap d f x).card + (incoming o x).card := by
  have he := p.conserve st h x
  rw [p.up_off st (by unfold On at *; omega),Multiset.card_zero,add_zero] at he
  exact he.symm

theorem Play.leave (p : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (ha : On Z d t x.length) :
    (heap d (move o) x).card + (o x).up.card = (heap d f x).card := by
  have he := p.conserve st h x
  have hi := p.inactive st h x (by unfold On at *; omega)
  have hd : incoming o x = 0 := congrArg Cell.D hi
  rw [hd,Multiset.card_zero,add_zero] at he
  exact he.symm

end
end AKS701.Relay.Band

/-! ## Band: Storage -/

/-! Conservation, packet sizes at every elevation, and the sorted
downward-arrival invariant for exact receivers. -/
namespace AKS701.Relay.Band
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Param}
variable {d n t i : ℕ} {x : Node Z} {f : State Z n} {o : Outputs Z n}
variable [P : Plan Z d]
set_option linter.unusedSectionVars false

theorem Step.no_parent (h : Step Z d t) (ha : On Z d (t+1) (i+1)) (hn : ¬Splits Z d t i) :
    i+1 = first Z d (t+1) ∧ i+2 = first Z d t := by
  have ht := (h.receives ha).resolve_left hn
  have hm := move_boundary Z d h.start
  have hl := h.toWindow.top_le
  unfold Splits On at *
  omega

theorem Play.cover_quiet (p : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (ha : On Z d (t+1) x.length) (ht : x.length = first Z d (t+1))
    (hu : x.length+1 = first Z d t) (he : incoming o x = 0) :
    (heap d (move o) x).card + gap d (t+1) x = span Z d x.length := by
  have htop : On Z d t (x.length+1) := by
    rw [hu]; exact ⟨le_rfl,h.toWindow.top_le,(first_spec Z d t).1.symm⟩
  have hk (i : Fin Z.b) : (heap d f (i::x)).card = span Z d (x.length+1) := by
    have hh := st.cover (i::x) htop
    rw [gap_top (show (i::x).length ≤ first Z d t from hu.le),add_zero] at hh
    exact hh
  rw [p.enter st h ha,he,Multiset.card_zero,add_zero,gap_top ht.le,add_zero,heap_size h.toWindow st.support,
    st.support x (by unfold On at *; omega),Cell.nil_live,Multiset.card_zero,zero_add]
  simp_rw [hk]
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,span_step (h.next.bound ha)]

theorem Play.cover (p : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (x : Node Z) (ha : On Z d (t+1) x.length) :
    (heap d (move o) x).card + gap d (t+1) x = span Z d x.length := by
  cases x with
  | nil =>
    have hm := move_boundary Z d h.start
    apply p.cover_quiet st h ha _ _ rfl <;> simp only [On,List.length_nil] at * <;> omega
  | cons i x =>
    by_cases hs : Splits Z d t x.length
    · rw [p.enter st h ha,incoming,((p x).split hs).size]; exact st.fill h hs i
    · obtain ⟨hu,hv⟩ := Step.no_parent (i := x.length) h ha hs
      exact p.cover_quiet st h ha hu hv ((p x).shut hs i)

theorem Play.child_debt (p : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (ha : On Z d (t+1) x.length) (hn : x.length < bot (t+1)) (i : Fin Z.b) :
    256*Z.b*(heap d (move o) (i::x)).card + cap Z d (t+1) x.length ≤
      256*Z.b*span Z d (x.length+1) ∧
    4*Z.b*span Z d (x.length+1) ≤ 4*Z.b*(heap d (move o) (i::x)).card + cap Z d (t+1) x.length := by
  have hs := h.from_below ha hn
  have he := p.leave st h (x := i::x) hs.1
  rw [((p (i::x)).split hs).upSize,List.length_cons] at he
  have hu := st.cover (i::x) hs.1
  rw [List.length_cons,← he] at hu
  have hf := fringe_exact hs.1 (by have := ha.1; omega)
  have hv := h.toWindow.gap_le (x := i::x) hs.1
  rw [List.length_cons] at hv
  obtain ⟨h₁,h₂⟩ := up_cap ha
  have hbp := Nat.zero_lt_of_lt Z.b_gt
  let F := fringe Z d t (x.length+1)
  have hh : Z.b*(256*Z.b*(2*F)) = cap Z d t (x.length+1) := by
    rw [← hf,← Z.bg]; unfold F; ring
  have hl := Nat.le_of_mul_le_mul_left (h₁.trans_eq hh.symm) hbp
  have hk : 256*Z.b*(2*F) ≤ 2*cap Z d (t+1) x.length := by
    apply Nat.le_of_mul_le_mul_left _ hbp
    rw [hh,mul_left_comm Z.b]; exact h₂
  have hg : 256*Z.b*gap d t (i::x) ≤ 55*cap Z d (t+1) x.length := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*Z.b by positivity)
    rw [show 2*Z.b*(256*Z.b*gap d t (i::x)) = Z.g*gap d t (i::x) by rw [← Z.bg]; ring]
    exact hv.trans ((Nat.mul_le_mul_left 55 h₂).trans_eq (by ring))
  change (heap d (move o) (i::x)).card + 2*F + gap d t (i::x) = _ at hu
  rw [← hu]
  simp only [mul_add,mul_assoc 256 Z.b,mul_assoc 4 Z.b] at *
  constructor <;> omega

theorem Play.packed (p : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (x : Node Z) (ha : On Z d (t+1) x.length) (hn : x.length < bot (t+1)) :
    cap Z d (t+1) x.length ≤ 512*(move o x).live.card ∧
    4*(move o x).live.card ≤ cap Z d (t+1) x.length ∧
    ∀ i : Fin Z.b, 256*Z.b*(heap d (move o) (i::x)).card + cap Z d (t+1) x.length ≤
      256*Z.b*span Z d (x.length+1) ∧
      4*Z.b*span Z d (x.length+1) ≤ 4*Z.b*(heap d (move o) (i::x)).card + cap Z d (t+1) x.length := by
  have he := p.child_debt st h ha hn
  have h₁ := sum_le_sum (s := univ) (fun i _ => (he i).1)
  have h₂ := sum_le_sum (s := univ) (fun i _ => (he i).2)
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul,mul_comm 256 Z.b,mul_assoc,mul_assoc,← mul_add] at h₁
  rw [sum_add_distrib,sum_const,sum_const,← mul_sum,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul,mul_comm 4 Z.b,mul_assoc,mul_assoc,← mul_add] at h₂
  have hbp := Nat.zero_lt_of_lt Z.b_gt
  have hh := Nat.le_of_mul_le_mul_left h₁ hbp
  have hk := Nat.le_of_mul_le_mul_left h₂ hbp
  have hc := p.cover st h x ha
  rw [heap_size h.next (p.inactive st h),span_step (h.next.bound ha)] at hc
  have hg : 512*55 ≤ Z.g := by have := Z.g_min; have := Z.b_min; omega
  have hl := (Nat.mul_le_mul_right _ hg).trans (h.next.gap_le (x := x) ha)
  rw [mul_left_comm Z.b 256] at hh
  rw [mul_left_comm Z.b 4] at hk
  exact ⟨by omega,by omega,he⟩

theorem Play.slim (p : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (x : Node Z) (_ : On Z d (t+1) x.length) (_ : t+1 ≠ 1) :
    4*Z.b*(move o x).D.card ≤ cap Z d (t+1) x.length := by
  cases x with
  | nil => simp [move,incoming]
  | cons i x =>
    change 4*Z.b*((o x).dn i).card ≤ _
    by_cases hs : Splits Z d t x.length
    · rw [((p x).split hs).size]; exact st.short h hs i
    rw [(p x).shut hs]; simp

theorem Play.down_ready (p : Play d t f o) (x : Node Z) :
    Small Z d (t+1) x.length → Sliced 1 (move o x).D := by
  intro hl
  cases x with
  | nil => exact Sliced.empty _ _
  | cons i x =>
    by_cases hs : Splits Z d t x.length
    · rw [Small,List.length_cons] at hl
      rw [row_down] at hl
      exact ((p x).split hs).ordered hl i
    · change Sliced _ ((o x).dn i)
      rw [(p x).shut hs]; exact Sliced.empty _ _

/-- On the turning step, all data came from above: no unmerged
upward packet can be hidden in the bypass. -/
theorem Play.fresh (p : Play d t f o) (st : Stock d t f) (x : Node Z)
    (_ : On Z d (t+1) x.length) (hu : Turns (t+1) x.length) : (move o x).U = 0 := by
  change (∑ i : Fin Z.b, (o (i::x)).up) = 0
  apply sum_eq_zero
  intro i _
  apply p.up_off st
  intro ha
  have := ha.2.1
  rw [List.length_cons] at this
  unfold Turns bot phase at *
  omega

theorem Play.run (p : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (ha : On Z d (t+1) x.length) (hc : row d (t+1) x.length < P.p)
    (i : Fin Z.b) :
    Sliced 1 (o (i::x)).up ∧ 4*(Z.b*(o (i::x)).up.card) ≤ cap Z d (t+1) x.length := by
  by_cases hs : On Z d t (i::x).length
  · have he : Small Z d t (i::x).length := by
      have := row_up ha
      have := P.mid; have := P.initial
      rw [Small,List.length_cons]
      omega
    have hv : cap Z d t (i::x).length ≤ 2*(Z.b*cap Z d (t+1) x.length) := (up_cap ha).2
    have hp := Nat.zero_lt_of_lt Z.b_gt
    rcases h.dichotomy hs with hh|hu
    · have hc' := (p (i::x)).split hh
      refine ⟨hc'.upSorted he,?_⟩
      rw [hc'.upSize]
      have hg := (fringe_le _ _ _ _).trans hv
      rw [← Z.bg,mul_assoc,mul_assoc] at hg
      rw [mul_left_comm Z.b 2]
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [mul_left_comm Z.b 4,mul_left_comm Z.b 2]
      omega
    · constructor
      · rw [(p (i::x)).bypass hu,Cell.live,st.fresh (i::x) hs hu,add_zero]
        exact st.ready _ hs he
      · have hh := st.cover (i::x) hs
        rw [heap_size h.toWindow st.support] at hh
        have hl : (o (i::x)).up.card ≤ span Z d (i::x).length :=
          (p.up_le _).trans (by omega)
        refine (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left Z.b hl)).trans ?_
        have hi : x.length = bot (t+1) := by
          have := (h.turn_up hs hu).2.2; simp at this; omega
        have hq : phase (t+1) = 0 := by have := hu.2; unfold phase at *; omega
        rw [List.length_cons,← span_step (h.next.bound ha),cap,hi,bot_eq _ _ h.next.start,hq,
          span,Param.b,← pow_mul,show 4 = (2:ℕ)^2 by decide,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        have hl' : (↑(Z.x*(d-bot (t+1))):ℤ) = (Z.x:ℤ)*(d-bot (t+1):ℤ) := by
          rw [Nat.cast_mul,Nat.cast_sub h.next.bottom.le]
        omega
  · rw [p.up_off st hs]
    exact ⟨Sliced.empty _ _,by simp⟩

theorem Play.grouped (p : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (x : Node Z) (ha : On Z d (t+1) x.length) : Grouped Z d (t+1) x.length (move o x).U := by
  intro hc
  choose v hv ho using fun i => (p.run st h ha hc i).1.packet
  refine ⟨v,?_,ho,?_⟩
  · simp_rw [hv]; rfl
  · intro i
    have ht := (p.run st h ha hc i).2
    rw [← hv i,Multiset.coe_card] at ht
    obtain ⟨hx,_,hw⟩ := bit_spec ha
    rw [hw] at ht
    apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt Z.b_gt)
    change Z.b*(v i).length ≤ 2^Z.x*2^(bits Z d (t+1) x.length-Z.x)
    rw [← pow_add,Nat.add_sub_cancel' hx]
    omega

theorem Play.stock (p : Play d t f o) (st : Stock d t f) (h : Step Z d t) :
    Stock d (t+1) (move o) :=
  ⟨p.inactive st h,p.cover st h,p.packed st h,p.slim st h,fun x _ => p.down_ready x,
    p.grouped st h,p.fresh st⟩

end
end AKS701.Relay.Band

/-! ## Band: Tails -/

/-! Rank counts on entire subtrees. A positive tail level is obtained by
peeling one generation. The fringe inequality is needed only at the
boundary of the tail and is applied before summation over the senders. -/
namespace AKS701.Relay.Band
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Param}
variable {n d t b r : ℕ} {f : State Z n} {o : Outputs Z n} {x : Node Z}
variable [P : Plan Z d]
set_option linter.unusedSectionVars false

theorem Play.node (q : Play d t f o) (x : Node Z) (rev : Bool) (p : Input n) (b : ℕ) :
    Tree.mark rev p b (f x).live = Tree.mark rev p b (o x).all := by
  simpa only [localBag,Cell.erase_times,erase_stamp] using Tree.mark_equal rev p b (q x).build

theorem Play.mark_enter (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (ho : ¬On Z d t x.length) (rev : Bool) (p : Input n) (b : ℕ) :
    Tree.mark rev p b (heap d (move o) x) = Tree.mark rev p b (heap d f x) + Tree.mark rev p b (incoming o x) := by
  have he := Tree.mark_equal rev p b (q.subbuild st h x)
  rw [erase_add,erase_add,erase_bank,erase_bank,erase_stamp,erase_stamp,q.up_off st ho,
    add_zero,Tree.mark_add] at he
  exact he.symm

theorem Play.enter_group (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (hp : t%2 = x.length%2) (s : Finset (Fin Z.b)) (rev : Bool) (p : Input n) (b : ℕ) :
    Tree.mark rev p b (∑ i ∈ s, heap d (move o) (i::x)) =
      Tree.mark rev p b (∑ i ∈ s, heap d f (i::x)) + Tree.mark rev p b (∑ i ∈ s, (o x).dn i) := by
  rw [Tree.mark_sum,Tree.mark_sum,Tree.mark_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => q.mark_enter st h
    (by unfold On; rw [List.length_cons]; omega) rev p b

theorem inactive_tail (st : Stock d t f) (h : Window Z d t) (ho : ¬On Z d t x.length) :
    heap d f x = tail d f 1 x := by
  rw [heap_eq h st.support,st.support _ ho,Cell.nil_live,zero_add]; rfl

theorem Play.escape (q : Play d t f o) (hx : 0 < x.length)
    (rev : Bool) (p : Input n) (b : ℕ) :
    (Tree.mark rev p b (f x).live:ℝ) ≤ Z.mu*cap Z d t x.length →
    (Tree.mark rev p b (o x).down:ℝ) ≤ Z.eps*Tree.mark rev p b (f x).live := by
  rw [q.node x rev p b]
  intro hm
  have := Z.eps_pos
  by_cases hs : Splits Z d t x.length
  · by_cases hf : fringe Z d t x.length = 0
    · have he := Z.tiny (fringe_zero hs.1 hx hf) hm
      rw [Out.all,Tree.mark_add] at he
      rw [show Tree.mark rev p b (o x).down = 0 by omega, Nat.cast_zero]
      positivity
    · have he := ((q x).split hs).escape (Nat.pos_of_ne_zero hf) p b
      cases rev
      · exact he.1 hm
      · exact he.2 hm
  · rw [Out.down,sum_eq_zero (fun i _ => (q x).shut hs i),Tree.mark_zero,Nat.cast_zero]
    positivity

/-- The middle value is the deeper old tail, not a second copy of the
entire old group. -/
def Transfer (Z : Param) (c : ℝ) (a z w : ℕ) : Prop := (a:ℝ) ≤ Z.mu*c → (w:ℝ) ≤ z + Z.eps*a

theorem transfer_sum {c : ℝ} {ι : Type} (s : Finset ι) {a z w : ι → ℕ}
    (h : ∀ i, Transfer Z c (a i) (z i) (w i)) :
    Transfer Z c (∑ i ∈ s, a i) (∑ i ∈ s, z i) (∑ i ∈ s, w i) := by
  intro ha
  have he (i) (hi : i ∈ s) : (w i:ℝ) ≤ z i + Z.eps*a i := by
    apply h
    exact (Nat.cast_le.mpr (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi)).trans ha
  rw [Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum he

theorem Play.transfer (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (hx : 0 < x.length) (hp : t%2 = (x.length+r)%2)
    (rev : Bool) (p : Input n) (b : ℕ) :
    Transfer Z (cap Z d t x.length) (Tree.mark rev p b (tail d f r x))
      (Tree.mark rev p b (tail d f (r+2) x)) (Tree.mark rev p b (tail d (move o) (r+1) x)) := by
  induction r generalizing x with
  | zero =>
    have he := q.enter_group st h (x := x) (by omega) univ rev p b
    have hc (i : Fin Z.b) := inactive_tail (x := i::x) st h.toWindow
      (by unfold On; rw [List.length_cons]; omega)
    rw [show (∑ i : Fin Z.b, heap d f (i::x)) = tail d f 2 x by
      rw [tail]; exact sum_congr rfl fun i _ => hc i] at he
    intro ha
    have hl : Tree.mark rev p b (f x).live ≤ Tree.mark rev p b (tail d f 0 x) := by
      rw [tail,heap_eq h.toWindow st.support,Tree.mark_add]; omega
    have hv := q.escape hx rev p b ((Nat.cast_le.mpr hl).trans ha)
    have hw : Tree.mark rev p b (tail d (move o) 1 x) =
        Tree.mark rev p b (tail d f 2 x) + Tree.mark rev p b (o x).down := he
    rw [hw,Nat.cast_add]
    exact add_le_add le_rfl (hv.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) Z.eps_pos.le))
  | succ r ih =>
    rw [tail,tail,tail,Tree.mark_sum,Tree.mark_sum,Tree.mark_sum]
    apply transfer_sum
    intro i ha
    apply ih (x := i::x) (by simp) (by rw [List.length_cons]; omega)
    exact ha.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (cap_mono Z d t (by simp : x.length ≤ (i::x).length))) Z.mu_pos.le)

theorem Transfer.bound {a z w : ℕ} {c B B' : ℝ} (ht : Transfer Z c a z w)
    (hc : 0 ≤ B) (hb : B ≤ Z.mu*c) (hn : B ≤ (2*Z.rad:ℝ)*B')
    (ha : (a:ℝ) ≤ B*Z.rho^r) (hz : (z:ℝ) ≤ B*Z.rho^(r+2)) :
    (w:ℝ) ≤ B'*Z.rho^(r+1) := by
  have hr := pow_le_one₀ Z.rho_pos.le Z.rho_le (n := r)
  have hq : B/(2*Z.rad) ≤ B' := by
    rw [div_le_iff₀ (by have := Z.real_rad; positivity),mul_comm]; exact hn
  calc
    (w:ℝ) ≤ (z:ℝ) + Z.eps*a := ht ((ha.trans (mul_le_of_le_one_right hc hr)).trans hb)
    _ ≤ B*Z.rho^(r+2) + Z.eps*(B*Z.rho^r) := add_le_add hz (mul_le_mul_of_nonneg_left ha Z.eps_pos.le)
    _ = B*Z.rho^r * (Z.rho^2+Z.eps) := by rw [pow_add]; ring
    _ ≤ B*Z.rho^r * (Z.rho/(2*Z.rad)) :=
      mul_le_mul_of_nonneg_left Z.contraction (mul_nonneg hc (pow_nonneg Z.rho_pos.le _))
    _ = B/(2*Z.rad)*Z.rho^(r+1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hq (pow_nonneg Z.rho_pos.le _)

theorem Play.group_tail (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (hp : t%2 = (x.length+1+r)%2) (hc : credit Z d t (x.length+1) ≤ (2*Z.rad:ℝ)*credit Z d (t+1) (x.length+1))
    (s : Finset (Fin Z.b)) (rev : Bool) (p : Input n) (b : ℕ)
    (ha : (Tree.mark rev p b (∑ i ∈ s, tail d f r (i::x)):ℝ) ≤ credit Z d t (x.length+1)*Z.rho^r)
    (hz : (Tree.mark rev p b (∑ i ∈ s, tail d f (r+2) (i::x)):ℝ) ≤ credit Z d t (x.length+1)*Z.rho^(r+2)) :
    (Tree.mark rev p b (∑ i ∈ s, tail d (move o) (r+1) (i::x)):ℝ) ≤
      credit Z d (t+1) (x.length+1)*Z.rho^(r+1) := by
  rw [Tree.mark_sum] at ha hz ⊢
  have he : Transfer Z (cap Z d t (x.length+1))
      (∑ i ∈ s, Tree.mark rev p b (tail d f r (i::x)))
      (∑ i ∈ s, Tree.mark rev p b (tail d f (r+2) (i::x)))
      (∑ i ∈ s, Tree.mark rev p b (tail d (move o) (r+1) (i::x))) :=
    transfer_sum s (fun i => q.transfer st h (x := i::x) (by simp) hp rev p b)
  exact he.bound (credit_nn _ _ _ _) (credit_range Z d t (x.length+1)).2 hc ha hz

end
end AKS701.Relay.Band

/-! ## Band: Tests -/

/-! Both sums of every sibling cut, including both exterior cuts. An
odd index uses the guards of the *upcoming* visit to the level. -/
namespace AKS701.Relay.Band
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Param}
variable {n d t g r a b : ℕ} {f : State Z n} {o : Outputs Z n} {x : Node Z}
variable [P : Plan Z d]
set_option linter.unusedSectionVars false

def family (d : ℕ) (f : State Z n) (x : Node Z) (r : ℕ) (i : Fin Z.b) := tail d f r (i::x)

def RankTests (d t g r : ℕ) (f : State Z n) (x : Node Z) : Prop :=
  ∀ (p : Input n) (j : ℕ), j ≤ Z.b →
    (low p (border d g x j) (east (family d f x r) j):ℝ) ≤ credit Z d t (x.length+1)*Z.rho^r ∧
    (high p (border d g x j) (west (family d f x r) j):ℝ) ≤ credit Z d t (x.length+1)*Z.rho^r

structure Sharp (d t : ℕ) (f : State Z n) : Prop where
  even : ∀ x : Node Z, On Z d t (x.length+1) → ∀ r, RankTests d t t (2*r) f x
  odd : Step Z d t → ∀ x : Node Z, On Z d (t+1) (x.length+1) → ∀ r, RankTests d t (t+1) (2*r+1) f x

theorem RankTests.zero (he : ∀ i, family d f x r i = 0) : RankTests d t g r f x := by
  intro p j _
  simp only [west,east,he,sum_const_zero,low_zero,high_zero,Nat.cast_zero,and_self]
  exact mul_nonneg (credit_nn _ _ _ _) (pow_nonneg Z.rho_pos.le _)

theorem RankTests.shift (h : Window Z d t) (h' : Window Z d (t+2)) (ha : On Z d t (x.length+1))
    (hb : On Z d (t+2) (x.length+1)) (ht : RankTests d t t r f x) : RankTests d t (t+2) r f x := by
  have hl := edge_decrease (x := 0::x) h h' ha hb 0 (Or.inl rfl)
  have hu := edge_decrease (x := Z.hi::x) h h' ha hb Z.hi (Or.inr rfl)
  intro p j hj
  obtain ⟨hu',hv'⟩ := ht p j hj
  constructor
  · apply le_trans _ hu'
    by_cases he : j = Z.b
    · simp [he,east]
    apply Nat.cast_le.mpr
    apply Tree.low_mono
    simp only [border,if_neg he]
    split <;> omega
  · apply le_trans _ hv'
    by_cases he : j = 0
    · simp [he,west]
    apply Nat.cast_le.mpr
    apply Tree.high_anti
    simp only [border,if_neg he]
    split <;> omega

theorem Play.raise (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (hp : t%2 = (x.length+1+r)%2) (hc : credit Z d t (x.length+1) ≤ (2*Z.rad:ℝ)*credit Z d (t+1) (x.length+1))
    (ha : RankTests d t g r f x) (hz : RankTests d t g (r+2) f x) :
    RankTests d (t+1) g (r+1) (move o) x := by
  intro p j hj
  obtain ⟨hl,hu⟩ := ha p j hj
  obtain ⟨hl',hu'⟩ := hz p j hj
  exact ⟨q.group_tail st h hp hc (after Z.b j) false p _ hl hl',
    q.group_tail st h hp hc (before Z.b j) true p _ hu hu'⟩

theorem Play.positive_even (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (sh : Sharp d t f) (ha : On Z d (t+1) (x.length+1)) (r : ℕ) :
    RankTests d (t+1) (t+1) (2*(r+1)) (move o) x := by
  have hh := sh.odd h x ha
  rw [show 2*(r+1) = 2*r+1+1 by omega]
  exact q.raise st h (by unfold On at ha; omega) (next_credit ha) (hh r)
    (by rw [show 2*r+1+2 = 2*(r+1)+1 by omega]; exact hh _)

theorem Play.odd (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (sh : Sharp d t f) (h' : Step Z d (t+1)) (x : Node Z) (ha : On Z d (t+2) (x.length+1))
    (r : ℕ) : RankTests d (t+1) (t+2) (2*r+1) (move o) x := by
  have hold (k : ℕ) : RankTests d t (t+2) (2*k) f x := by
    by_cases hb : On Z d t (x.length+1)
    · exact RankTests.shift h.toWindow h'.next hb ha (sh.even x hb k)
    have he := new_level_empty h.start ha hb
    exact RankTests.zero fun i => st.support.empty_tail (x := i::x) (by rw [List.length_cons]; omega) _
  exact q.raise st h (by unfold On at ha; omega) (odd_credit ha) (hold r)
    (by rw [show 2*r+2 = 2*(r+1) by omega]; exact hold _)

theorem Sharp.pending (sh : Sharp d t f) (st : Stock d t f) (h : Step Z d t)
    (ha : On Z d (t+1) (x.length+1)) (p : Input n) (j : ℕ) (hj : j ≤ Z.b) :
    (low p (border d (t+1) x j) (east (family d f x 0) j):ℝ) ≤ credit Z d t (x.length+1)*Z.rho ∧
    (high p (border d (t+1) x j) (west (family d f x 0) j):ℝ) ≤ credit Z d t (x.length+1)*Z.rho := by
  have he : family d f x 1 = family d f x 0 := by
    funext i
    exact (inactive_tail st h.toWindow (x := i::x)
      (by rw [List.length_cons]; unfold On at *; omega)).symm
  simpa only [mul_zero,zero_add,he,pow_one] using sh.odd h x ha 0 p j hj

theorem Play.quiet (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (sh : Sharp d t f) (ha : On Z d (t+1) (x.length+1)) (hn : ¬Splits Z d t x.length) :
    RankTests d (t+1) (t+1) 0 (move o) x := by
  intro p j hj
  obtain ⟨hl,hu⟩ := sh.pending st h ha p j hj
  have he (s : Finset (Fin Z.b)) (rev : Bool) :
      Tree.mark rev p (border d (t+1) x j) (∑ i ∈ s, family d (move o) x 0 i) =
      Tree.mark rev p (border d (t+1) x j) (∑ i ∈ s, family d f x 0 i) := by
    have hh := q.enter_group st h (x := x) (by unfold On at ha; omega) s rev p (border d (t+1) x j)
    rw [sum_eq_zero (f := (o x).dn) (fun i _ => (q x).shut hn i),Tree.mark_zero,add_zero] at hh
    exact hh
  have hk := quiet_credit ha
  rw [pow_zero,mul_one]
  have h1 : low p (border d (t+1) x j) (east (family d (move o) x 0) j) =
      low p (border d (t+1) x j) (east (family d f x 0) j) := he (after Z.b j) false
  have h2 : high p (border d (t+1) x j) (west (family d (move o) x 0) j) =
      high p (border d (t+1) x j) (west (family d f x 0) j) := he (before Z.b j) true
  rw [h1,h2]
  exact ⟨hl.trans hk,hu.trans hk⟩

end
end AKS701.Relay.Band

/-! ## Band: Borders -/

/-! Endpoints, rank Lipschitz bounds, and the exact cut identity. -/
namespace AKS701.Relay.Band
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Param}
variable {n d t a b j : ℕ} {f : State Z n} {o : Outputs Z n} {x : Node Z}
variable [P : Plan Z d]
set_option linter.unusedSectionVars false

theorem border_lower (d t : ℕ) (x : Node Z) (i : Fin Z.b) :
    border d t x i.val = lower d t (i::x) := by
  have hi : i.val ≠ Z.b := by omega
  rw [border,lower,base,if_neg hi,Nat.sub_zero]
  by_cases h : i = 0
  · subst i; simp
  · rw [if_neg (by exact fun h' => h (Fin.ext h')),edge,if_neg (by tauto)]

theorem border_upper (d t : ℕ) (x : Node Z) (i : Fin Z.b) :
    border d t x (i.val+1) = upper d t (i::x) := by
  rw [border,upper,base,List.length_cons,if_neg (by omega),Nat.add_zero,Nat.succ_mul,← Nat.add_assoc]
  by_cases h : i = Z.hi
  · subst i; rw [if_pos Z.hi_val]
  · have hi : i.val+1 ≠ Z.b := by
      intro he; apply h; apply Fin.ext; have := Z.hi_val; omega
    rw [if_neg hi,edge,if_neg (by tauto)]

theorem Launched.low_root (hb : Launched d t f) (p : Input n) (b : ℕ) :
    low p b (heap d f []) = min b n := by
  have he := Build.erase_low hb p b
  rw [erase_stamp,erase_bank,input_low] at he; exact he.symm

theorem Launched.unique (hb : Launched d t f) (st : Stock d t f) (h : Window Z d t)
    (x : Node Z) (p : Input n) (ha : a ≤ b) :
    low p b (heap d f x) ≤ low p a (heap d f x) + (b-a) ∧
    high p a (heap d f x) ≤ high p b (heap d f x) + (b-a) := by
  obtain ⟨M,hm⟩ := Multiset.le_iff_exists_add.mp (heap_le h st.support x)
  have hl := hb.low_root p a
  have hu := hb.low_root p b
  rw [hm,low_add] at hl hu
  have he := Tree.low_mono p M ha
  have hl' := low_high p a (heap d f x)
  have hu' := low_high p b (heap d f x)
  omega

theorem right_contains (X : Fin Z.b → Data n) (i : Fin Z.b) :
    X i ≤ east X i.val :=
  single_le_sum (f := X) (fun _ _ => Multiset.zero_le _)
    (show i ∈ after Z.b i.val by simp [after])
theorem left_contains (X : Fin Z.b → Data n) (i : Fin Z.b) :
    X i ≤ west X (i.val+1) :=
  single_le_sum (f := X) (fun _ _ => Multiset.zero_le _)
    (show i ∈ before Z.b (i.val+1) by simp [before])

theorem Sharp.outside (sh : Sharp d t f) (ha : On Z d t x.length) (p : Input n) :
    (low p (lower d t x) (heap d f x):ℝ) ≤ credit Z d t x.length ∧
    (high p (upper d t x) (heap d f x):ℝ) ≤ credit Z d t x.length ∨ x = [] := by
  cases x with
  | nil => exact Or.inr rfl
  | cons i x =>
    left
    have ht := sh.even x ha 0 p
    have hl := (ht i.val i.isLt.le).1
    have hu := (ht (i.val+1) i.isLt).2
    rw [mul_zero,pow_zero,mul_one,border_lower] at hl
    rw [mul_zero,pow_zero,mul_one,border_upper] at hu
    exact ⟨(Nat.cast_le.mpr (Tree.mark_mono false p _ (right_contains _ i))).trans hl,
      (Nat.cast_le.mpr (Tree.mark_mono true p _ (left_contains _ i))).trans hu⟩

theorem Sharp.exterior {F : State Z (Z.b^d)} (sh : Sharp d t F)
    (ha : On Z d t x.length) (p : Input (Z.b^d)) :
    (low p (lower d t x) (heap d F x):ℝ) ≤ credit Z d t x.length ∧
    (high p (upper d t x) (heap d F x):ℝ) ≤ credit Z d t x.length := by
  rcases sh.outside ha p with e|rfl
  · exact e
  have hl : low p 0 (heap d F []) = 0 := Multiset.countP_eq_zero.mpr (fun _ _ => Nat.not_lt_zero _)
  have hu : high p (Z.b^d) (heap d F []) = 0 :=
    Multiset.countP_eq_zero.mpr (fun a _ => (a p).isLt.not_ge)
  have hr : upper (Z := Z) d t [] = Z.b^d := by simp [upper,base,edge,span]
  rw [hr,show lower (Z := Z) d t [] = 0 from rfl,hl,hu,Nat.cast_zero]
  exact ⟨credit_nn _ _ _ _,credit_nn _ _ _ _⟩

theorem Stock.length (st : Stock d t f) (ha : On Z d t x.length) :
    lower d t x + (heap d f x).card = upper d t x := by
  have he := st.cover x ha
  unfold gap at he
  unfold lower upper
  omega

theorem Play.geometry (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (hs : Splits Z d t x.length) (hj : j ≤ Z.b) :
    lower d t x + (fringe Z d t x.length + (west (o x).dn j).card)
      + (west (family d f x 0) j).card = border d (t+1) x j := by
  have he (i : Fin Z.b) : (family d f x 0 i).card + ((o x).dn i).card + gap d (t+1) (i::x) =
      span Z d (x.length+1) := by
    rw [((q x).split hs).size]; exact st.fill h hs i
  have hv := sum_congr (s₁ := before Z.b j) rfl (fun i _ => he i)
  rw [sum_add_distrib,sum_add_distrib,sum_const,before_card hj,smul_eq_mul,
    ← Multiset.card_sum,← Multiset.card_sum] at hv
  have hg := gap_prefix hs.1 hj
  unfold west at hg ⊢
  rw [hg] at hv
  rw [border,lower,edge_send hs.1,edge_send hs.1,if_pos rfl,if_pos rfl]
  split_ifs at * <;> omega

theorem heap_decomp (st : Stock d t f) (h : Window Z d t) (x : Node Z) (j : ℕ) :
    heap d f x = (f x).live + (west (family d f x 0) j + east (family d f x 0) j) := by
  rw [sums,heap_eq h st.support x]; rfl

theorem Play.blocks (q : Play d t f o) (hs : Splits Z d t x.length) (j : ℕ) :
    fringe Z d t x.length + (west (o x).dn j).card +
      (fringe Z d t x.length + (east (o x).dn j).card) = (f x).live.card := by
  rw [← q.size x,Out.all,Multiset.card_add,((q x).split hs).upSize,Out.down,← sums (o x).dn j,
    Multiset.card_add]
  omega

end
end AKS701.Relay.Band

/-! ## Band: Induction -/

/-! Rank charges at the handoff. Pending low and high errors are counted
separately. The new test accounts for the mass already in each subtree. -/
namespace AKS701.Relay.Band
open Circuit
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Param}
variable {n d t j : ℕ} {x : Node Z} {f : State Z (Z.b^d)} {o : Outputs Z (Z.b^d)}
variable [P : Plan Z d]
set_option linter.unusedSectionVars false

theorem charge {a b z l m e x y w : ℕ} {c B : ℝ}
    (hc : 0 ≤ c) (he : (e:ℝ) ≤ B) (hx : (x:ℝ) ≤ Z.mu*c/112)
    (hy : (y:ℝ) ≤ Z.mu*c/112) (hl : l+y = m) (hs : z+(l+x) ≤ e+(b-a))
    (hv : a + j + m = b) (hw : (w:ℝ) ≤ Z.mu*c/112 + ((z-j:ℕ):ℝ)) :
    ((x+w:ℕ):ℝ) ≤ B+Z.mu*c/56 := by
  have he₀ := Nat.cast_nonneg (α := ℝ) e
  have hm := mul_nonneg Z.mu_pos.le hc
  rw [Nat.cast_add]
  rcases le_total z j with hj|hj
  · rw [Nat.sub_eq_zero_of_le hj,Nat.cast_zero] at hw
    linarith
  · have ht : (x:ℝ) + ((z-j:ℕ):ℝ) ≤ (e:ℝ) + y := by
      exact_mod_cast (by omega : x + (z-j) ≤ e+y)
    linarith

theorem two_sides (p : Input n) (v : Out Z n) (j : ℕ) (hj : j ≤ Z.b)
    (H M L R : Data n) (a b c F : ℕ) (C B : ℝ)
    (hc : 0 ≤ C)
    (he : H = M + (L+R)) (hspan : a+H.card = c)
    (hbox : F+(west v.dn j).card + (F+(east v.dn j).card) = M.card)
    (hg : a + (F+(west v.dn j).card) + L.card = b)
    (hl : (low p a H:ℝ) ≤ B) (hu : (high p c H:ℝ) ≤ B)
    (hx : (low p b R:ℝ) ≤ Z.mu*C/112) (hy : (high p b L:ℝ) ≤ Z.mu*C/112)
    (hsl : a ≤ b → low p b H ≤ low p a H + (b-a))
    (hsu : b ≤ c → high p b H ≤ high p c H + (c-b))
    (hm : low p b M = low p b v.all) (hb : Accuracy v F (Z.mu*C/112)) :
    ((low p b R + low p b (east v.dn j):ℕ):ℝ) ≤ B+Z.mu*C/56 ∧
    ((high p b L + high p b (west v.dn j):ℕ):ℝ) ≤ B+Z.mu*C/56 := by
  obtain ⟨hlo,hhi⟩ := hb p b j hj
  rw [← hm] at hlo hhi
  have hd := congrArg Multiset.card he
  rw [Multiset.card_add,Multiset.card_add] at hd
  have hr : b + (F+(east v.dn j).card) + R.card = c := by omega
  have hel := hsl (by omega)
  have heu := hsu (by omega)
  have hloH : low p b H = low p b M + (low p b L + low p b R) := by rw [he,low_add,low_add]
  have hhiH : high p b H = high p b M + (high p b R + high p b L) := by
    rw [he,high_add,high_add,add_comm (high p b L)]
  rw [hloH] at hel
  rw [hhiH] at heu
  have hzero : F+(west v.dn j).card-low p b M = high p b M-(F+(east v.dn j).card) :=
    by have := low_high p b M; omega
  rw [hzero] at hhi
  exact ⟨charge (Z := Z) hc hl hx hy (low_high p b L) hel hg hlo,
    charge (Z := Z) hc hu hy hx ((add_comm _ _).trans (low_high p b R)) heu hr hhi⟩

theorem Play.cross (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (sh : Sharp d t f) (hb : Launched d t f) (hs : Splits Z d t x.length) :
    RankTests d (t+1) (t+1) 0 (move o) x := by
  intro p j hj
  let b := border d (t+1) x j
  obtain ⟨hl,hu⟩ := sh.exterior hs.1 p
  obtain ⟨hx,hy⟩ := sh.pending st h hs.2 p j hj
  have hx := hx.trans (side_credit hs.1)
  have hy := hy.trans (side_credit hs.1)
  have hh := two_sides p (o x) j hj (heap d f x) (f x).live
    (west (family d f x 0) j) (east (family d f x 0) j)
    (lower d t x) b (upper d t x) (fringe Z d t x.length) (cap Z d t x.length) (credit Z d t x.length)
    (by positivity) (heap_decomp st h.toWindow x j) (st.length hs.1)
    (q.blocks hs j) (q.geometry st h hs hj) hl hu hx hy
    (fun h' => (hb.unique st h.toWindow x p h').1)
    (fun h' => (hb.unique st h.toWindow x p h').2) (q.node x false p b)
    ((q x).split hs).accurate
  have hleft : high p b (west (family d (move o) x 0) j) =
      high p b (west (family d f x 0) j) + high p b (west (o x).dn j) :=
    q.enter_group st h hs.1.2.2 (before Z.b j) true p b
  have hright : low p b (east (family d (move o) x 0) j) =
      low p b (east (family d f x 0) j) + low p b (east (o x).dn j) :=
    q.enter_group st h hs.1.2.2 (after Z.b j) false p b
  unfold b at hleft hright
  rw [credit_down hs.1,pow_zero,mul_one,hleft,hright]
  exact hh

theorem Play.sharp (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (sh : Sharp d t f) (hb : Launched d t f) : Sharp d (t+1) (move o) := by
  refine ⟨?_,q.odd st h sh⟩
  intro x ha r
  cases r with
  | zero =>
    by_cases hs : Splits Z d t x.length
    · exact q.cross st h sh hb hs
    · exact q.quiet st h sh ha hs
  | succ r => exact q.positive_even st h sh ha r

structure Valid (Z : Param) (d t : ℕ) [Plan Z d] (f : State Z (Z.b^d)) : Prop where
  stock : Stock d t f
  sharp : Sharp d t f
  built : Launched d t f

theorem Valid.next (H : Tests) (v : Valid Z d t f) (h : Step Z d t) : ∃ g, Valid Z d (t+1) g := by
  obtain ⟨o,q⟩ := v.stock.play H h
  exact ⟨move o,q.stock v.stock h,q.sharp v.stock h v.sharp v.built,q.advance v.stock h v.built⟩

theorem evolve (H : Tests) (hd : 64 ≤ d) (first : ∃ f, Valid Z d 1 f) (ht : 1 ≤ t) (he : t ≤ finish d) :
    ∃ f, Valid Z d t f := by
  induction t,ht using Nat.le_induction with
  | base => exact first
  | succ t ht ih =>
    obtain ⟨f,v⟩ := ih (by omega)
    exact v.next H ⟨⟨hd,ht,by omega⟩,he⟩

end
end AKS701.Relay.Band

/-! ## Band: Start -/

/-! The initialization at twice the precision. No assumed root
network and no sorted columns at the root. -/
namespace AKS701.Relay.Band
open Circuit Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {Z : Param} {d n i : ℕ}
variable [P : Plan Z d]
set_option linter.unusedSectionVars false

theorem first_window (hd : 64 ≤ d) : Window Z d 1 := ⟨hd,le_rfl,by unfold finish; omega⟩

theorem root_span (Z : Param) (hd : 64 ≤ d) :
    4*span Z d 1 = cap Z d 1 1 ∧ Z.b*span Z d 1 = Z.b^d := by
  constructor
  · rw [span,Param.b,← pow_mul,cap,(start_boundary Z hd).2.2]
    have h : (Z.x:ℤ)*((d:ℤ)-1) = ((↑(Z.x*(d-1)):ℤ)) := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    rw [h,show 4 = (2:ℕ)^2 by decide,← pow_add]; congr 1; omega
  rw [← span_step (show 0 < d by omega)]; simp [span]

theorem at_one (Z : Param) (hd : 64 ≤ d) : On Z d 1 i ↔ i = 1 := by
  have := start_boundary Z hd; unfold On; omega

def RootOK (d : ℕ) (v : Out Z (Z.b^d)) :=
  CutOutput v Z.twice (4*Z.b^d) 0 (fun _ => span Z d 1) False

theorem root_circuit (H : Tests) (hd : 64 ≤ d) :
    ∃ v : Out Z (Z.b^d), Build (stamp 0 (inputs (Z.b^d))) (stamp (Z.init) v.all) ∧ RootOK d v := by
  have heq : 4*Z.b^d = 2^(Z.x*d+2) := by rw [Param.b,pow_add,pow_mul,mul_comm]; rfl
  have hw : Z.twice.wide ≤ Z.x*d+2 := by
    apply le_trans _ ((Nat.mul_le_mul_left Z.x hd).trans (Nat.le_add_right _ 2))
    have := Z.base
    unfold Param.wide Param.full Param.block Param.twice Param.x Param.y Param.z
    dsimp; omega
  have hcost : 0+Z.twice.full+Z.twice.polar ≤ Z.init := by
    unfold Param.twice Param.full Param.polar Param.init
    dsimp; omega
  let x : Cell (Z.b^d) := ⟨inputs (Z.b^d),0⟩
  have hx : x.live.card = Z.b^d := by simp [x,Cell.live,input_size]
  obtain ⟨y,hb,hy⟩ := starter H hw x (by rw [hx]; have := Z.b_gt; positivity) (by rw [hx,heq])
    (F := 0) (Or.inl rfl) (by simp) hcost hcost
  rw [← heq] at hy
  simp only [x,Cell.atTimes,stamp_zero,add_zero] at hb
  have he : Z.b^d = y.length := by simpa only [input_size,Multiset.coe_card] using hb.size
  obtain ⟨h1,h2⟩ := root_span Z hd
  have hs : 0+(∑ _ : Fin Z.b, span Z d 1)+0 = y.length := by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,h2,zero_add,add_zero]; exact he
  obtain ⟨v,hv,hv'⟩ := readout (Z := Z) hy (small := False) (fun h => h.elim)
    (fun _ => span Z d 1) hs
  exact ⟨v,by rw [hv]; exact hb,hv'⟩

def initial (v : Out Z n) : State Z n
  | [i] => ⟨v.dn i,0⟩
  | _ => Cell.nil _

theorem first_support (hd : 64 ≤ d) (v : Out Z n) : Support d 1 (initial v) := by
  intro x hx
  rw [at_one Z hd] at hx
  cases x with
  | nil => rfl
  | cons i l => cases l with
    | nil => exact (hx rfl).elim
    | cons j y => rfl

theorem first_heap (hd : 64 ≤ d) (v : Out Z n) (i : Fin Z.b) :
    heap d (initial v) [i] = v.dn i := by
  have hs := first_support hd v
  rw [heap_eq (first_window hd) hs,sum_eq_zero (fun j _ => (hs.empty
    (x := [j,i]) (by decide : bot 1 < 2)).1),add_zero]
  exact add_zero _

theorem first_bank (hd : 64 ≤ d) (v : Out Z n) :
    bank d 1 (initial v) [] = stamp (Z.init) v.down := by
  have hs := first_support hd v
  have he (i : Fin Z.b) : bank d 1 (initial v) [i] = stamp (Z.init) (v.dn i) := by
    rw [bank,subtree_eq _ (by simp; omega)]
    change localBag d 1 (initial v) [i] + (∑ j : Fin Z.b, bank d 1 (initial v) [j,i]) = _
    rw [sum_eq_zero (fun j _ => (hs.empty (x := [j,i]) (by decide : bot 1 < 2)).2),add_zero]
    simp [localBag,initial,Cell.atTimes,fromTop]
  rw [bank,subtree_eq _ (by simp)]
  change localBag d 1 (initial v) [] + (∑ i : Fin Z.b, bank d 1 (initial v) [i]) = _
  simp only [he,localBag,initial,Cell.nil_times,zero_add,Out.down,stamp_sum]

variable {v : Out Z (Z.b^d)}
theorem RootOK.stock (hd : 64 ≤ d) (hv : RootOK d v) : Stock d 1 (initial v) := by
  refine ⟨first_support hd _,?_,?_,fun _ _ hn => (hn rfl).elim,?_,?_,?_⟩
  · intro x ha
    have hx := (at_one Z hd).mp ha
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hx
    rw [first_heap hd, hv.size,gap_top (by rw [hx,(start_boundary Z hd).1]),hx,add_zero]
  · intro x ha hn
    have hx := (at_one Z hd).mp ha
    rw [hx,(start_boundary Z hd).2.1] at hn
    exact (lt_irrefl 1 hn).elim
  · intro x ha
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp ((at_one Z hd).mp ha)
    intro hl
    have := first_high Z d; have := P.mid
    rw [Small,List.length_singleton] at hl; omega

  · intro x ha _
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp ((at_one Z hd).mp ha)
    exact Runs.empty _ _ _
  · intro x ha _
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp ((at_one Z hd).mp ha)
    rfl

theorem first_border (Z : Param) (hd : 64 ≤ d) (j : ℕ) :
    border (Z := Z) d 1 [] j = j*span Z d 1 := by
  have h0 := edge_top (Z := Z) (d := d) (t := 1) (x := [0]) 0 (by rw [(start_boundary Z hd).1]; exact le_rfl)
  have h7 := edge_top (d := d) (t := 1) (x := [Z.hi]) Z.hi (by rw [(start_boundary Z hd).1]; exact le_rfl)
  simp only [border,base,h0,h7,List.length_nil,zero_add,ite_self,add_zero,Nat.sub_zero]

theorem Param.precision (Z : Param) (c : ℕ) :
    Z.twice.mu*(↑(Z.b*c:ℕ):ℝ)/2 ≤ Z.mu*c := by
  have h : (Z.b:ℝ)*Z.g ≤ Z.twice.g := by
    have hp : Z.b*Z.g ≤ Z.twice.g := by
      rw [Param.b,Param.g,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [Z.twice_z]
      have := Z.large; unfold Param.x Param.y; omega
    exact_mod_cast hp
  rw [Param.mu,Param.mu,Nat.cast_mul]
  have := Z.real_g
  have := Z.twice.real_g
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) c),
    mul_nonneg Z.twice.real_g.le (Nat.cast_nonneg (α := ℝ) c)]

theorem RootOK.first_cut (hd : 64 ≤ d) (hv : RootOK d v)
    (hb : Build (stamp 0 (inputs (Z.b^d))) (stamp (Z.init) v.all)) :
    RankTests d 1 1 0 (initial v) [] := by
  obtain ⟨he,he'⟩ := root_span Z hd
  have hpre := Param.precision Z (span Z d 1)
  rw [he'] at hpre
  have hlim : Z.twice.mu*(4*Z.b^d:ℕ)/112 ≤ credit Z d 1 1 := by
    apply le_trans _ (credit_range Z d 1 1).1
    rw [← he,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]; linarith [mul_nonneg Z.mu_pos.le (Nat.cast_nonneg (α := ℝ) (span Z d 1))]
  intro p j hj
  have hf : family d (initial v) [] 0 = v.dn := funext fun i => first_heap hd v i
  rw [hf,first_border Z hd,List.length_nil,zero_add,pow_zero,mul_one]
  have hl : (west v.dn j).card = j*span Z d 1 := by
    rw [west,Multiset.card_sum]
    simp_rw [hv.size]
    rw [sum_const,before_card hj,smul_eq_mul]
  have hm : j*span Z d 1 ≤ Z.b^d := by rw [← he']; exact Nat.mul_le_mul_right _ hj
  have heq : low p (j*span Z d 1) v.all = j*span Z d 1 := by
    rw [← hb.low_eq p _,input_low,min_eq_left hm]
  have hh := hv.accurate p (j*span Z d 1) j hj
  simp only [heq,hl,zero_add,Nat.sub_self,Nat.cast_zero,add_zero] at hh
  exact ⟨hh.1.trans hlim,hh.2.trans hlim⟩

theorem start (H : Tests) (hd : 64 ≤ d) : ∃ f, Valid Z d 1 f := by
  obtain ⟨v,hb,hv⟩ := root_circuit (Z := Z) H hd
  change RootOK d v at hv
  have hs := first_support hd v
  refine ⟨initial v,RootOK.stock hd hv,⟨?_,?_⟩,?_⟩
  · intro x ha r
    have hx := (at_one Z hd).mp ha
    obtain rfl : x = [] := List.length_eq_zero_iff.mp (by omega)
    cases r with
    | zero => exact RootOK.first_cut hd hv hb
    | succ r =>
      apply RankTests.zero
      intro i
      rw [family,show 2*(r+1) = 2*r+1+1 by omega,tail]
      exact sum_eq_zero fun j _ => hs.empty_tail (x := [j,i]) (by decide : bot 1 < 2) _
  · intro _ x ha r
    apply RankTests.zero
    intro i
    apply hs.empty_tail
    have := ha.2.2
    rw [(start_boundary Z hd).2.1,List.length_cons]; omega
  · rw [Launched,first_bank hd]
    have hz : v.up = 0 := Multiset.card_eq_zero.mp (hv.upSize.trans (by decide))
    rw [Out.all,hz,zero_add] at hb
    exact hb
end
end AKS701.Relay.Band

/-! ## Band: Finish -/

/-! The meeting, final exact sort and physical interpretation. No
assumptions on global routing, tail counts or comparison depth. -/
namespace AKS701.Relay.Band
open Circuit Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {Z : Param} {n d t i : ℕ} {x : Node Z} {f : State Z (Z.b^d)}
variable [P : Plan Z d]
set_option linter.unusedSectionVars false

theorem last_window (hd : 64 ≤ d) : Window Z d (finish d) :=
  ⟨hd,by unfold finish; omega,le_rfl⟩

theorem last_spec (hd : 64 ≤ d) (ha : On Z d (finish d) i) :
    i = last d ∧ i = bot (finish d) ∧ i = first Z d (finish d) ∧
    cap Z d (finish d) i < Z.g ∧ span Z d i ≤ 2^(4*Z.z) := by
  obtain ⟨ht,hb,he⟩ := stop_boundary Z hd
  have hi : i = last d := by unfold On at ha; omega
  refine ⟨hi,by omega,by omega,?_,?_⟩
  · rw [cap,hi,he]
    have := Z.y_eq
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : (4*(Z.y:ℤ)+2).toNat < 4*Z.z+1)
  · rw [span,hi,show d-last d = 2 by unfold last; omega,Param.b,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold Param.x Param.y; omega

theorem last_packet (hd : 64 ≤ d) (v : Valid Z d (finish d) f)
    (ha : On Z d (finish d) x.length) :
    heap d f x = (f x).live ∧ (heap d f x).card = (span Z d x.length) ∧
    ∀ p b, low p b (heap d f x) = min (b-lower d (finish d) x) (span Z d x.length) := by
  obtain ⟨_,hb,ht,hc,_⟩ := last_spec hd ha
  have hcard := v.stock.cover x ha
  rw [gap_top ht.le,add_zero] at hcard
  refine ⟨?_,hcard,?_⟩
  · rw [heap_eq (last_window hd) v.stock.support x]
    rw [sum_eq_zero (fun i _ => (v.stock.support.empty (x := i::x)
      (by rw [List.length_cons]; omega)).1),add_zero]
  · intro p b
    obtain ⟨hl,hu⟩ := v.sharp.exterior ha p
    have hz := Z.tiny hc.le (hl.trans (credit_range _ _ _ _).2)
    have hw := Z.tiny hc.le (hu.trans (credit_range _ _ _ _).2)
    have he := v.stock.length ha
    have hm := low_high p b (heap d f x)
    by_cases ha' : b ≤ lower d (finish d) x
    · have hh := Tree.low_mono p (heap d f x) ha'
      omega
    by_cases hb' : upper d (finish d) x ≤ b
    · have hh := Tree.high_anti p (heap d f x) hb'
      omega
    have h1 := (v.built.unique v.stock (last_window hd) x p (le_of_not_ge ha')).1
    have h2 := (v.built.unique v.stock (last_window hd) x p (le_of_not_ge hb')).2
    omega

theorem last_sort (hd : 64 ≤ d) (v : Valid Z d (finish d) f) (x : Node Z) :
    Tree.Done (budget Z d) (localBag d (finish d) f x) := by
  by_cases ha : On Z d (finish d) x.length
  · obtain ⟨hi,_,_,_,_⟩ := last_spec hd ha
    obtain ⟨he,hc,hr⟩ := last_packet hd v ha
    rw [he] at hc
    have hv : 4*(f x).live.card ≤ cap Z d (finish d) x.length := by
      rw [hc,span,cap,hi,(stop_boundary Z hd).2.2,show d-last d = 2 by unfold last; omega,
        Param.b,← pow_mul,show 4 = (2:ℕ)^2 by decide,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold Param.x; omega
    have hh : Small Z d (finish d) x.length := by
      have := P.stop; rw [Small,hi]; unfold row climb finish last; omega
    obtain ⟨y,ho,h⟩ := exact_band (last_window hd) ha _ hv hh (v.stock.ready x ha hh) (v.stock.grouped x ha)
    refine ⟨y,h.later_end (finish_time hd ha),Tree.fixed_order ho ?_⟩
    intro p b
    have hl (r : Input (Z.b^d)) : low r b (heap d f x) = low r b y := by
      rw [he]; simpa only [Cell.erase_times,erase_stamp] using h.erase_low r b
    rw [← hl p,← hl 1,hr,hr]
  · rw [localBag,v.stock.support x ha,Cell.nil_times]
    exact Tree.Done.zero

theorem done_tree (hd : 64 ≤ d) (v : Valid Z d (finish d) f) (x : Node Z) :
    Tree.Done (budget Z d) (bank d (finish d) f x) := by
  induction x using tree_induction d with
  | outside x hx => rw [bank,subtree_zero _ hx]; exact Tree.Done.zero
  | inside x hx ih =>
    rw [bank,subtree_eq _ hx]
    exact (last_sort hd v x).join (Tree.Done.sum _ univ ih)

/-- Conditional power theorem. The two scalar tests will be discharged by rational certificates. -/
theorem power (H : Tests) (hd : 64 ≤ d) :
    ∃ S : ComparatorNetwork (Z.b^d), ComparatorNetwork.Sorts.{0} S ∧
      S.depth ≤ budget Z d := by
  obtain ⟨f,v⟩ := evolve (Z := Z) H hd (start H hd) (last_window (Z := Z) hd).start le_rfl
  obtain ⟨M,hm,hfixed⟩ := done_tree hd v []
  exact realize (Build.trans v.built hm) hfixed

end
end AKS701.Relay.Band
