import AKS701.Ledger

/-! Simultaneously choose all local circuits, then join them. At each
subtree boundary there is exactly one entering and one leaving packet. -/
namespace AKS701.Tree
open Circuit Finset
noncomputable section
variable {d n t : ℕ} {x : Node} {f : State n} {o : Outputs n}

theorem Stock.emit (st : Stock d t f) (h : Step d t) (x : Node) :
    ∃ v : Out n, Emission d t f x v := by
  by_cases ha : Active d t x.length
  · have hr := st.ready x ha
    rcases h.dichotomy ha with hs|hu
    · have hc := le_or_gt (cap d t x.length) (2^23)
      obtain ⟨v,hb,hv⟩ := splitter hr (hc.imp_right (width_spec _ _ _))
        (st.density h ha) (fringe_spec ha) _ (st.allocate h hs)
      exact ⟨v,by rw [send_eq h hs]; exact hb,fun _ => hv,fun hn => (hn hs).elim⟩
    · refine ⟨⟨(f x).live,fun _ => 0⟩,?_,fun hs => (h.not_turn hs hu).elim,fun _ _ => rfl⟩
      simp only [Out.all,Out.down,sum_const_zero,add_zero,Cell.live,localBag,Cell.atTimes,stamp_add]
      obtain ⟨hs,hb⟩ := turn_budget h ha hu
      exact (Build.later _ hs).join (Build.later _ hb)
  · refine ⟨⟨0,fun _ => 0⟩,?_,fun hs => (ha hs.1).elim,fun _ _ => rfl⟩
    simp [localBag,st.support x ha,Out.all,Out.down,Build.refl]

theorem Stock.play (st : Stock d t f) (h : Step d t) : ∃ o, Play d t f o :=
  Classical.axiomOfChoice (st.emit h)

theorem Play.size (p : Play d t f o) (x : Node) : (o x).all.card = (f x).live.card := by
  simpa [localBag] using (p x).build.erase_card.symm

theorem Play.up_le (p : Play d t f o) (x : Node) : (o x).up.card ≤ (f x).live.card := by
  rw [← p.size x,Out.all,Multiset.card_add]; omega

theorem Play.up_off (p : Play d t f o) (st : Stock d t f) (ha : ¬Active d t x.length) :
    (o x).up = 0 := by
  have hh := p.up_le x
  rw [st.support x ha,Cell.nil_live,Multiset.card_zero] at hh
  exact Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)

theorem Play.up_empty (p : Play d t f o) (st : Stock d t f) (h : Step d t)
    (hi : x.length ≤ top d (t+1)) : (o x).up = 0 := by
  by_cases ha : Active d t x.length
  · have hm := (top_spec d (t+1)).1
    have hk : x.length < top d (t+1) := by unfold Active at ha; omega
    rcases h.dichotomy ha with hs|hu
    · have he := ((p x).split hs).upSize
      rw [fringe,if_neg hk.not_ge,mul_zero] at he
      exact Multiset.card_eq_zero.mp he
    · have := h.turn_up ha hu
      unfold Active at *; omega
  · exact p.up_off st ha

theorem Play.inactive (p : Play d t f o) (st : Stock d t f) (h : Step d t) :
    Support d (t+1) (move o) := by
  intro x hn
  have hD : incoming o x = 0 := by
    cases x with
    | nil => rfl
    | cons j x => exact (p x).shut (fun hs => hn hs.2) j
  have hU (i : Digit) : (o (i::x)).up = 0 := by
    by_cases ha : Active d t (x.length+1)
    · exact p.up_empty st h (by
        rw [List.length_cons]
        have := mt (h.to_parent ha) hn
        omega)
    · exact p.up_off st ha
  simp [move,Cell.nil,hD,hU]

theorem Play.up_same (p : Play d t f o) (h : Step d t) (x : Node)
    (i : Digit) : stamp (fromTop d (t+1) (i::x).length) (incoming o (i::x)) =
      stamp (send d t x.length) ((o x).dn i) := by
  by_cases hs : Splits d t x.length
  · rw [List.length_cons,down_time h hs,incoming]
  · rw [incoming,(p x).shut hs,stamp_zero,stamp_zero]

theorem tree_induction (d : ℕ) (P : Node → Prop)
    (outside : ∀ x, d < x.length → P x)
    (inside : ∀ x, x.length ≤ d → (∀ i, P (i::x)) → P x) (x : Node) : P x := by
  suffices ∀ k, d+1 ≤ k+x.length → P x from this (d+1) (by omega)
  intro k
  induction k generalizing x with
  | zero => intro h; apply outside; omega
  | succ k ih =>
    intro h
    by_cases hi : x.length ≤ d
    · exact inside x hi (fun i => ih _ (by simp; omega))
    · exact outside x (by omega)

theorem Play.subbuild (p : Play d t f o) (st : Stock d t f) (h : Step d t) (x : Node) :
    Build (bank d t f x + stamp (fromTop d (t+1) x.length) (incoming o x))
      (bank d (t+1) (move o) x + stamp (send d t x.length) (o x).up) := by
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
    change Build (localBag d t f x + (∑ i : Digit, bank d t f (i::x)) + _)
      (localBag d (t+1) (move o) x + (∑ i : Digit, bank d (t+1) (move o) (i::x)) + _)
    apply (((p x).build.join (.refl _)).join (.refl _)).trans
    rw [Out.all,Out.down,stamp_add,stamp_sum]
    have hr := ((Build.refl (stamp (send d t x.length) (o x).up)).join hc).join
      (Build.refl (stamp (fromTop d (t+1) x.length) (incoming o x)))
    apply Build.trans _ (hr.trans _)
    · apply Build.eq; rw [add_assoc _ _ (∑ i : Digit, bank d t f (i::x))]
      rw [add_comm (∑ i : Digit, bank d t f (i::x))]
    · apply Build.eq
      rw [localBag,Cell.atTimes,move]
      simp only [stamp_sum,up_time]
      exact (show ∀ a b c e : Bag n, a+(b+c)+e = e+c+b+a by
        intro a b c e
        rw [add_comm (a+_),add_comm a,add_comm b c,← add_assoc,← add_assoc]) _ _ _ _

def Launched (d t : ℕ) (f : State n) :=
  Build (stamp 0 (inputs n)) (bank d t f [])

theorem Play.advance (p : Play d t f o) (st : Stock d t f) (h : Step d t) (hb : Launched d t f) :
    Launched d (t+1) (move o) := by
  have he := p.subbuild st h []
  rw [incoming,p.up_empty st h (Nat.zero_le _),stamp_zero,stamp_zero,add_zero,add_zero] at he
  exact Build.trans hb he

theorem Play.conserve (p : Play d t f o) (st : Stock d t f) (h : Step d t) (x : Node) :
    (heap d f x).card + (incoming o x).card = (heap d (move o) x).card + (o x).up.card := by
  simpa only [erase_add,erase_bank,erase_stamp,Multiset.card_add] using
    (p.subbuild st h x).erase_card

theorem Play.enter (p : Play d t f o) (st : Stock d t f) (h : Step d t)
    (ha : Active d (t+1) x.length) :
    (heap d (move o) x).card = (heap d f x).card + (incoming o x).card := by
  have he := p.conserve st h x
  rw [p.up_off st (by unfold Active at *; omega),Multiset.card_zero,add_zero] at he
  exact he.symm

theorem Play.leave (p : Play d t f o) (st : Stock d t f) (h : Step d t)
    (ha : Active d t x.length) :
    (heap d (move o) x).card + (o x).up.card = (heap d f x).card := by
  have he := p.conserve st h x
  have hi := p.inactive st h x (by unfold Active at *; omega)
  have hd : incoming o x = 0 := congrArg Cell.D hi
  rw [hd,Multiset.card_zero,add_zero] at he
  exact he.symm

end
end AKS701.Tree
