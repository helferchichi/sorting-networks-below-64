import AKS701.Start

/-! The meeting state. Integrality kills every exterior error. The sorted
packet at each node is constant as a function of the input permutation,
and compilation then enforces standard physical output order. -/
namespace AKS701.Tree
open Circuit Finset Cut
noncomputable section
variable {n d t i : ℕ} {x : Node} {f : State (8^d)}

theorem fixed_order {y : Packet n} (ho : Ordered y)
    (he : ∀ (p : Input n) b, low p b y = low (1 : Input n) b y) :
    ∀ a ∈ (y : Data n), ∀ p, a p = a 1 := by
  induction y with
  | nil => simp
  | cons a l ih =>
    have e : (↑(a::l) : Data n) = {a} + (l : Data n) := rfl
    have hm (p q : Input n) : a p ≤ a q := by
      by_contra! h
      let b := (a p).val
      have hh := (he p b).trans (he q b).symm
      have hx : (a q).val < b := h
      rw [e,low_add,low_add,low_single,low_single,if_pos hx,if_neg (lt_irrefl b),
        ho.no_low p b le_rfl] at hh
      omega
    have ha (p) := le_antisymm (hm p 1) (hm 1 p)
    have hl (p : Input n) (b) : low p b l = low (1 : Input n) b l := by
      have hh := he p b
      rw [e,low_add,low_add,low_single,low_single,ha p] at hh
      exact Nat.add_left_cancel hh
    intro z hz
    rw [e,Multiset.mem_add,Multiset.mem_singleton] at hz
    rcases hz with rfl|hz
    · exact ha
    · exact ih (List.pairwise_cons.mp ho).2 hl z hz

def Done (t : ℕ) (A : Bag n) : Prop :=
  ∃ M : Data n, Build A (stamp t M) ∧ ∀ a ∈ M, ∀ p, a p = a 1

theorem Done.zero : Done t (0 : Bag n) := ⟨0,by rw [stamp_zero]; exact Build.refl _,by simp⟩
theorem Done.join {A B : Bag n} (ha : Done t A) (hb : Done t B) : Done t (A+B) := by
  obtain ⟨M,hm,hu⟩ := ha
  obtain ⟨N,hn,hv⟩ := hb
  refine ⟨M+N,by rw [stamp_add]; exact hm.join hn,?_⟩
  intro a h
  exact (Multiset.mem_add.mp h).elim (hu a) (hv a)

theorem Done.sum {ι : Type} (g : ι → Bag n) (s : Finset ι)
    (h : ∀ i, Done t (g i)) : Done t (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Done.zero
  | @insert i s hi ih => rw [sum_insert hi]; exact (h i).join ih

theorem last_window (hd : 10 ≤ d) : Window d (finalTime d) :=
  ⟨hd,by unfold finalTime; omega,le_rfl⟩

theorem last_spec (hd : 10 ≤ d) (ha : Active d (finalTime d) i) :
    i = lastLevel d ∧ i = bot (finalTime d) ∧ i = top d (finalTime d) ∧
    cap d (finalTime d) i = 512 ∧ span d i = 512 ∧
    fromTop d (finalTime d) i ≤ 584*d-2690 ∧ fromBot d (finalTime d) i ≤ 584*d-2875 := by
  obtain ⟨ht,hb,he⟩ := stop_boundary hd
  have hi : i = lastLevel d := by unfold Active at ha; omega
  refine ⟨hi,by omega,by omega,?_,?_,?_,?_⟩
  · rw [cap,hi,he]; rfl
  · rw [span,hi,show d-lastLevel d = 3 by unfold lastLevel; omega]; rfl
  · rw [hi]; unfold fromTop clock saved finalTime lastLevel; split <;> omega
  · apply (send_le _ _ _).trans
    rw [hi]; unfold clock saved finalTime lastLevel; omega

theorem last_packet (hd : 10 ≤ d) (v : Valid d (finalTime d) f)
    (ha : Active d (finalTime d) x.length) :
    heap d f x = (f x).live ∧ (heap d f x).card = 512 ∧
    ∀ p b, low p b (heap d f x) = min (b-lower d (finalTime d) x) 512 := by
  obtain ⟨_,hb,ht,hc,hs,_,_⟩ := last_spec hd ha
  have hcard := v.stock.cover x ha
  rw [gap_top ht.le,add_zero,hs] at hcard
  refine ⟨?_,hcard,?_⟩
  · rw [heap_eq (last_window hd) v.stock.support x]
    rw [sum_eq_zero (fun i _ => (v.stock.support.empty (x := i::x)
      (by rw [List.length_cons]; omega)).1),add_zero]
  · intro p b
    obtain ⟨hl,hu⟩ := v.sharp.exterior ha p
    rw [hc,Nat.cast_ofNat] at hl hu
    have hz := vanish hl
    have hw := vanish hu
    have he := v.stock.length ha
    have hm := low_high p b (heap d f x)
    by_cases ha' : b ≤ lower d (finalTime d) x
    · have hh := low_mono p (heap d f x) ha'
      omega
    by_cases hb' : upper d (finalTime d) x ≤ b
    · have hh := high_anti p (heap d f x) hb'
      omega
    have h1 := (v.built.unique v.stock (last_window hd) x p (le_of_not_ge ha')).1
    have h2 := (v.built.unique v.stock (last_window hd) x p (le_of_not_ge hb')).2
    omega

/-- The last downward packet is already sorted. Sort only the upward
arrival in the 185-layer lead, then merge in nine rather than 43 layers. -/
theorem meeting_sort (x : Cell n) {s u t : ℕ} (hs : Sliced 1 x.D)
    (hc : x.live.card = 512) (hd : s+9 ≤ t) (hu : u+52 ≤ t) :
    ∃ y : Packet n, Ordered y ∧ Build (x.atTimes s u) (stamp t y) := by
  obtain ⟨z,hz,ho⟩ := hs.packet
  rw [Cell.live,Multiset.card_add] at hc
  obtain ⟨a,ha,h⟩ := sort x.U (b := 9) (by omega) u
  have hw : z.length + a.length ≤ 2^9 := by
    have he : x.U.card = a.length := h.size
    rw [← Multiset.coe_card,hz]
    omega
  obtain ⟨y,hy,he⟩ := meet ho ha hw (d := s) (u := u+A 9) (t := t) hd
    (by have := budgets; omega)
  rw [hz] at he
  exact ⟨y,hy,((Build.refl _).join h).trans he⟩

theorem last_sort (hd : 10 ≤ d) (v : Valid d (finalTime d) f) (x : Node) :
    Done (584*d-2681) (localBag d (finalTime d) f x) := by
  by_cases ha : Active d (finalTime d) x.length
  · obtain ⟨_,_,_,hcap,_,hdn,hup⟩ := last_spec hd ha
    obtain ⟨he,hc,hr⟩ := last_packet hd v ha
    have hD := (v.stock.ready x ha).down
    rw [hcap, width, if_pos (by decide)] at hD
    rw [he] at hc
    obtain ⟨y,ho,h⟩ := meeting_sort (f x) hD hc (s := fromTop d (finalTime d) x.length)
      (u := fromBot d (finalTime d) x.length) (t := 584*d-2681) (by omega) (by omega)
    refine ⟨y,h,fixed_order ho ?_⟩
    intro p b
    have hl (r : Input (8^d)) : low r b (heap d f x) = low r b y := by
      have h' := h.erase_low r b
      rwa [Cell.erase_times,erase_stamp,← he] at h'
    rw [← hl p,← hl 1,hr,hr]
  · rw [localBag,v.stock.support x ha,Cell.nil_times]
    exact Done.zero

theorem done_tree (hd : 10 ≤ d) (v : Valid d (finalTime d) f) (x : Node) :
    Done (584*d-2681) (bank d (finalTime d) f x) := by
  induction x using tree_induction d with
  | outside x hx => rw [bank,subtree_zero _ hx]; exact Done.zero
  | inside x hx ih =>
    rw [bank,subtree_eq _ hx]
    exact (last_sort hd v x).join (Done.sum _ univ ih)

/-- A single physical, input-independent comparator network, at every
exponent in the proposed range. No history, routing or oracle hypothesis. -/
theorem power_mixed (d : ℕ) (hd : 10 ≤ d) :
    ∃ S : ComparatorNetwork (8^d), ComparatorNetwork.Sorts.{0} S ∧ S.depth + 2681 ≤ 584*d := by
  obtain ⟨f,v⟩ := evolve hd (start hd) (last_window hd).start le_rfl
  obtain ⟨M,hm,hfixed⟩ := done_tree hd v []
  obtain ⟨S,hs,hD⟩ := realize (Build.trans v.built hm) hfixed
  exact ⟨S,hs,by omega⟩

/-- Compatibility with the earlier separate-shuffle bound. -/
theorem power_twin (d : ℕ) (hd : 10 ≤ d) :
    ∃ S : ComparatorNetwork (8^d), ComparatorNetwork.Sorts.{0} S ∧ S.depth + 2711 ≤ 588*d := by
  obtain ⟨S,hs,hD⟩ := power_mixed d hd
  exact ⟨S,hs,by omega⟩

/-- Compatibility with the intermediate joined-column bound. -/
theorem power_joined (d : ℕ) (hd : 10 ≤ d) :
    ∃ S : ComparatorNetwork (8^d), ComparatorNetwork.Sorts.{0} S ∧ S.depth + 2186 ≤ 691*d := by
  obtain ⟨S,hs,hD⟩ := power_twin d hd
  exact ⟨S,hs,by omega⟩

/-- Compatibility with the original, weaker power theorem. -/
theorem power (d : ℕ) (hd : 10 ≤ d) : PowerWitness d := by
  obtain ⟨S,hs,hD⟩ := power_twin d hd
  exact ⟨S,hs,by omega⟩

end
end AKS701.Tree
