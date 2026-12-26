import AKS701.Induction

/-! The special root. Its output packets are subdivided eight ways,
so at time 1 each child has a single sorted family and no upward data. -/
namespace AKS701.Tree
open Circuit Finset Cut
noncomputable section
variable {d n q i : ℕ}

def rootWidth (d : ℕ) := 35*2^(3*d-30)

theorem root_width (hd : 10 ≤ d) : 2^30*rootWidth d = 35*8^d := by
  rw [rootWidth,mul_left_comm,← pow_add,show 30+(3*d-30) = 3*d by omega,pow_mul]
  rfl

theorem first_window (hd : 10 ≤ d) : Window d 1 := ⟨hd,le_rfl,by unfold finalTime; omega⟩

theorem first_spec (hd : 10 ≤ d) :
    span d 1 = cap d 1 1 ∧ 8*cap d 1 1 = 8^d ∧ 2^23 < cap d 1 1 ∧
    width (cap d 1 1) = 8*rootWidth d ∧ 0 < rootWidth d := by
  have hl := (start_boundary hd).2.2
  have he : span d 1 = cap d 1 1 := by
    rw [span_two (by omega),cap,hl,show (3*(d:ℤ)-3).toNat = 3*(d-1) by omega]
  have he' : 8*cap d 1 1 = 8^d := by
    rw [← he,← span_step (show 0 < d by omega)]; simp [span]
  have hm : 2^23 < cap d 1 1 := by
    rw [cap,hl]
    apply Nat.pow_lt_pow_right (by decide); omega
  have hw := (width_spec _ _ _ hm).1
  have hr := root_width hd
  exact ⟨he,he',hm,by omega,by unfold rootWidth; positivity⟩

theorem at_one (hd : 10 ≤ d) : Active d 1 i ↔ i = 1 := by
  have := start_boundary hd; unfold Active; omega

theorem root_circuit (hd : 10 ≤ d) :
    ∃ v : Out (8^d), Build (stamp 0 (inputs (8^d))) (stamp 638 v.all) ∧
      CutOutput v (rootWidth d) 0 (fun _ => span d 1) (4200.25*rootWidth d) 0 0 := by
  obtain ⟨he,he',_,_,hq⟩ := first_spec hd
  have hw := root_width hd
  obtain ⟨X,hx,hb⟩ := first_sort (inputs (8^d)) hq (b := 25) (by rw [input_size]; omega) 0
  obtain ⟨Y,hy,ha,hc⟩ := start_rectangle hq hx (0+A 25)
  have hh := hb.trans hc
  rw [show 0+A 25+A 25 = 638 by decide] at hh
  have hs : 0+(∑ _ : Digit, span d 1)+0 = (total Y).card := by
    rw [← hh.size,input_size,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]; omega
  obtain ⟨v,hv,hv'⟩ := readout hq hy.even hy.sorted (ha.shift (Δ := 0)) (ends_zero Y) (by simp : 0*rootWidth d ≤ 0)
    (fun _ => span d 1) hs
  exact ⟨v,by rw [hv]; exact hh,hv'⟩

def initial (v : Out n) : State n
  | [i] => ⟨v.dn i,0⟩
  | _ => Cell.nil _

theorem first_support (hd : 10 ≤ d) (v : Out n) : Support d 1 (initial v) := by
  intro x hx
  rw [at_one hd] at hx
  cases x with
  | nil => rfl
  | cons i l => cases l with
    | nil => exact (hx rfl).elim
    | cons j y => rfl

theorem first_heap (hd : 10 ≤ d) (v : Out n) (i : Digit) :
    heap d (initial v) [i] = v.dn i := by
  have hs := first_support hd v
  rw [heap_eq (first_window hd) hs,sum_eq_zero (fun j _ => (hs.empty
    (x := [j,i]) (by decide : bot 1 < 2)).1),add_zero]
  exact add_zero _

theorem first_bank (hd : 10 ≤ d) (v : Out n) :
    bank d 1 (initial v) [] = stamp 638 v.down := by
  have hs := first_support hd v
  have he (i : Digit) : bank d 1 (initial v) [i] = stamp 638 (v.dn i) := by
    rw [bank,subtree_eq _ (by simp; omega)]
    change localBag d 1 (initial v) [i] + (∑ j : Digit, bank d 1 (initial v) [j,i]) = _
    rw [sum_eq_zero (fun j _ => (hs.empty (x := [j,i]) (by decide : bot 1 < 2)).2),add_zero]
    simp [localBag,initial,Cell.atTimes,fromTop]
  rw [bank,subtree_eq _ (by simp)]
  change localBag d 1 (initial v) [] + (∑ i : Digit, bank d 1 (initial v) [i]) = _
  simp only [he,localBag,initial,Cell.nil_times,zero_add,Out.down,stamp_sum]

variable {v : Out (8^d)}
def RootOK (d : ℕ) (v : Out (8^d)) :=
  CutOutput v (rootWidth d) 0 (fun _ => span d 1) (4200.25*rootWidth d) 0 0

theorem RootOK.stock (hd : 10 ≤ d) (hv : RootOK d v) : Stock d 1 (initial v) := by
  obtain ⟨he,he',hm,hw,hq⟩ := first_spec hd
  refine ⟨first_support hd _,?_,?_,?_⟩
  · intro x ha
    have hx := (at_one hd).mp ha
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hx
    rw [first_heap hd, hv.size,gap_top (by rw [hx,(start_boundary hd).1]),hx,add_zero]
  · intro x ha hn
    have hx := (at_one hd).mp ha
    rw [hx,(start_boundary hd).2.1] at hn
    exact (lt_irrefl 1 hn).elim
  · intro x ha
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp ((at_one hd).mp ha)
    have hc : 638+185 ≤ clock d 1 1 := by unfold clock saved finalTime; omega
    refine ⟨?_,Nat.zero_le _,Or.inr ⟨hm,Or.inr ⟨hc,rfl⟩⟩⟩
    change Sliced (width (cap d 1 1)) (v.dn i)
    rw [hw]
    exact (hv.ordered i).refineWidth hq (by decide)

theorem first_border (hd : 10 ≤ d) (j : ℕ) :
    border d 1 [] j = j*span d 1 := by
  have h0 := edge_top (d := d) (t := 1) (x := [0]) 0 (by rw [(start_boundary hd).1]; decide)
  have h7 := edge_top (d := d) (t := 1) (x := [7]) 7 (by rw [(start_boundary hd).1]; decide)
  simp only [border,base,h0,h7,List.length_nil,zero_add,ite_self,add_zero,Nat.sub_zero]

theorem RootOK.first_cut (hd : 10 ≤ d) (hv : RootOK d v)
    (hb : Build (stamp 0 (inputs (8^d))) (stamp 638 v.all)) :
    Tests d 1 1 0 (initial v) [] := by
  obtain ⟨he,he',_,_,_⟩ := first_spec hd
  have hw : 2^30*(rootWidth d:ℝ) = 35*(8*cap d 1 1) := by
    exact_mod_cast (root_width hd).trans (congrArg (35*·) he'.symm)
  have hlim : 4200.25*(rootWidth d:ℝ) ≤ μ*cap d 1 1 := by
    unfold μ; linarith [Nat.cast_nonneg (α := ℝ) (rootWidth d)]
  intro p j hj
  have hf : family d (initial v) [] 0 = v.dn := funext fun i => first_heap hd v i
  rw [hf,first_border hd,List.length_nil,zero_add,pow_zero,mul_one]
  have hl : (leftSum v.dn j).card = j*span d 1 := by
    rw [leftSum,Multiset.card_sum]
    simp_rw [hv.size]
    rw [sum_const,before_card hj,smul_eq_mul]
  have hm : j*span d 1 ≤ 8^d := by rw [he,← he']; exact Nat.mul_le_mul_right _ hj
  have heq : low p (j*span d 1) v.all = j*span d 1 := by
    rw [← hb.low_eq p _,input_low,min_eq_left hm]
  have hh := hv.accurate p (j*span d 1) j hj
  simp only [heq,hl,zero_add,Nat.sub_self,Nat.cast_zero,max_self,add_zero] at hh
  exact ⟨hh.1.trans hlim,hh.2.trans hlim⟩

theorem start (hd : 10 ≤ d) : ∃ f, Valid d 1 f := by
  obtain ⟨v,hb,hv⟩ := root_circuit hd
  change RootOK d v at hv
  have hs := first_support hd v
  refine ⟨initial v,RootOK.stock hd hv,⟨?_,?_⟩,?_⟩
  · intro x ha r
    have hx := (at_one hd).mp ha
    obtain rfl : x = [] := List.length_eq_zero_iff.mp (by omega)
    cases r with
    | zero => exact RootOK.first_cut hd hv hb
    | succ r =>
      apply Tests.zero
      intro i
      rw [family,show 2*(r+1) = 2*r+1+1 by omega,tail]
      exact sum_eq_zero fun j _ => hs.empty_tail (x := [j,i]) (by decide : bot 1 < 2) _
  · intro _ x ha r
    apply Tests.zero
    intro i
    apply hs.empty_tail
    have := ha.2.2
    rw [(start_boundary hd).2.1,List.length_cons]; omega
  · rw [Launched,first_bank hd]
    have hz : v.up = 0 := Multiset.card_eq_zero.mp (hv.upSize.trans (by decide))
    rw [Out.all,hz,zero_add] at hb
    exact hb
end
end AKS701.Tree
