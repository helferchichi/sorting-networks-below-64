import AKS701.WaveStart

/-! The meeting, final exact sort and physical interpretation. No
assumptions on global routing, tail counts or comparison depth. -/
namespace AKS701.Wave
open Circuit Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {Z : Param} {n d t i : ℕ} {x : Node Z} {f : State Z (Z.b^d)}

theorem last_window (hd : 64 ≤ d) : Window Z d (finish d) :=
  ⟨hd,by unfold finish; omega,le_rfl⟩

theorem last_spec (hd : 64 ≤ d) (ha : On Z d (finish d) i) :
    i = last d ∧ i = bot (finish d) ∧ i = first Z d (finish d) ∧
    cap Z d (finish d) i < Z.g ∧ span Z d i ≤ 2^(4*Z.z) := by
  obtain ⟨ht,hb,he⟩ := stop_boundary Z hd
  have hi : i = last d := by unfold On at ha; omega
  refine ⟨hi,by omega,by omega,?_,?_⟩
  · rw [cap,hi,he]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : (4*(Z.z:ℤ)-2).toNat < 4*Z.z+1)
  · rw [span,hi,show d-last d = 2 by unfold last; omega,Param.b,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold Param.x; omega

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
    have hz := Z.tiny hc hl
    have hw := Z.tiny hc hu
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
  · obtain ⟨_,_,_,_,hs⟩ := last_spec hd ha
    obtain ⟨he,hc,hr⟩ := last_packet hd v ha
    rw [he] at hc
    obtain ⟨ht,hu,_⟩ := times (last_window hd) ha
    have hw := CellWait (f x) (s := fromTop Z d (finish d) x.length)
      (u := fromBot Z d (finish d) x.length) (t := clock Z d (finish d) x.length)
      (by omega) (by omega)
    obtain ⟨y,ho,h⟩ := logsort _ (hc.trans_le hs) (clock Z d (finish d) x.length)
    refine ⟨y,(hw.trans h).later_end (finish_time hd ha),Tree.fixed_order ho ?_⟩
    intro p b
    have hl (r : Input (Z.b^d)) : low r b (heap d f x) = low r b y := by
      rw [he]; exact h.low_eq r b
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

/-- Conditional power theorem. Both premises refer only to Large. -/
theorem power (H : Large Z) (H₂ : Large Z.twice) (hd : 64 ≤ d) :
    ∃ S : ComparatorNetwork (Z.b^d), ComparatorNetwork.Sorts.{0} S ∧
      S.depth ≤ (168*Z.z+16503)*d+320000*Z.z := by
  obtain ⟨f,v⟩ := evolve H hd (start H₂ hd) (last_window (Z := Z) hd).start le_rfl
  obtain ⟨M,hm,hfixed⟩ := done_tree hd v []
  exact realize (Build.trans v.built hm) hfixed

end
end AKS701.Wave
