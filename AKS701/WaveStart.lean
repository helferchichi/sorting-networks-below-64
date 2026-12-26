import AKS701.WaveInduction

/-! The initialization at twice the precision. No assumed root
network and no sorted columns at the root. -/
namespace AKS701.Wave
open Circuit Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {Z : Param} {d n i : ℕ}

theorem first_window (hd : 64 ≤ d) : Window Z d 1 := ⟨hd,le_rfl,by unfold finish; omega⟩

theorem root_span (Z : Param) (hd : 64 ≤ d) :
    span Z d 1 = cap Z d 1 1 ∧ Z.b*cap Z d 1 1 = Z.b^d := by
  have he : span Z d 1 = cap Z d 1 1 := by
    rw [span,Param.b,← pow_mul,cap,(start_boundary Z hd).2.2]
    have h : (Z.x:ℤ)*((d:ℤ)-1) = ((↑(Z.x*(d-1)):ℤ)) := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    rw [h,Int.toNat_natCast]
  refine ⟨he,?_⟩
  rw [← he,← span_step (show 0 < d by omega)]; simp [span]

theorem at_one (Z : Param) (hd : 64 ≤ d) : On Z d 1 i ↔ i = 1 := by
  have := start_boundary Z hd; unfold On; omega

def RootOK (d : ℕ) (v : Out Z (Z.b^d)) :=
  CutOutput v Z.twice (Z.b^d) 0 (fun _ => span Z d 1) False

theorem root_circuit (H : Large Z.twice) (hd : 64 ≤ d) :
    ∃ v : Out Z (Z.b^d), Build (stamp 0 (inputs (Z.b^d))) (stamp (112*Z.z) v.all) ∧ RootOK d v := by
  have hw : 2^(54*Z.twice.z) ≤ Z.b^d := by
    rw [Param.b,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have hp := Nat.mul_le_mul_left Z.x hd
    have := Z.large
    change 54*(2*Z.z) ≤ Z.x*d
    unfold Param.x at *; omega
  obtain ⟨y,hb,hy⟩ := H (inputs (Z.b^d)) 0 (F := 0) (by rw [input_size]; exact hw)
    (by rw [input_size]; omega : (inputs (Z.b^d)).card ≤ 2*Z.b^d) (Or.inl rfl) (by simp)
  rw [show 0+56*Z.twice.z = 112*Z.z by unfold Param.twice; simp; omega] at hb
  have he : Z.b^d = y.length := by simpa only [input_size,Multiset.coe_card] using hb.size
  obtain ⟨h1,h2⟩ := root_span Z hd
  have hs : 0+(∑ _ : Fin Z.b, span Z d 1)+0 = y.length := by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,h1,h2,zero_add,add_zero]; exact he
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
    bank d 1 (initial v) [] = stamp (112*Z.z) v.down := by
  have hs := first_support hd v
  have he (i : Fin Z.b) : bank d 1 (initial v) [i] = stamp (112*Z.z) (v.dn i) := by
    rw [bank,subtree_eq _ (by simp; omega)]
    change localBag d 1 (initial v) [i] + (∑ j : Fin Z.b, bank d 1 (initial v) [j,i]) = _
    rw [sum_eq_zero (fun j _ => (hs.empty (x := [j,i]) (by decide : bot 1 < 2)).2),add_zero]
    simp [localBag,initial,Cell.atTimes,fromTop]
  rw [bank,subtree_eq _ (by simp)]
  change localBag d 1 (initial v) [] + (∑ i : Fin Z.b, bank d 1 (initial v) [i]) = _
  simp only [he,localBag,initial,Cell.nil_times,zero_add,Out.down,stamp_sum]

variable {v : Out Z (Z.b^d)}
theorem RootOK.stock (hd : 64 ≤ d) (hv : RootOK d v) : Stock d 1 (initial v) := by
  refine ⟨first_support hd _,?_,?_,?_⟩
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
    exact (not_lt_of_ge hl (first_large Z hd)).elim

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
      change Z.x + (4*Z.z+1) ≤ 4*(2*Z.z)+1
      unfold Param.x; omega
    exact_mod_cast hp
  rw [Param.mu,Param.mu,Nat.cast_mul]
  have := Z.real_g
  have := Z.twice.real_g
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) c),
    mul_nonneg Z.twice.real_g.le (Nat.cast_nonneg (α := ℝ) c)]

theorem RootOK.first_cut (hd : 64 ≤ d) (hv : RootOK d v)
    (hb : Build (stamp 0 (inputs (Z.b^d))) (stamp (112*Z.z) v.all)) :
    Tests d 1 1 0 (initial v) [] := by
  obtain ⟨he,he'⟩ := root_span Z hd
  have hlim := Z.precision (cap Z d 1 1)
  rw [he'] at hlim
  intro p j hj
  have hf : family d (initial v) [] 0 = v.dn := funext fun i => first_heap hd v i
  rw [hf,first_border Z hd,List.length_nil,zero_add,pow_zero,mul_one]
  have hl : (west v.dn j).card = j*span Z d 1 := by
    rw [west,Multiset.card_sum]
    simp_rw [hv.size]
    rw [sum_const,before_card hj,smul_eq_mul]
  have hm : j*span Z d 1 ≤ Z.b^d := by rw [he,← he']; exact Nat.mul_le_mul_right _ hj
  have heq : low p (j*span Z d 1) v.all = j*span Z d 1 := by
    rw [← hb.low_eq p _,input_low,min_eq_left hm]
  have hh := hv.accurate p (j*span Z d 1) j hj
  simp only [heq,hl,zero_add,Nat.sub_self,Nat.cast_zero,add_zero] at hh
  exact ⟨hh.1.trans hlim,hh.2.trans hlim⟩

theorem start (H : Large Z.twice) (hd : 64 ≤ d) : ∃ f, Valid Z d 1 f := by
  obtain ⟨v,hb,hv⟩ := root_circuit H hd
  change RootOK d v at hv
  have hs := first_support hd v
  refine ⟨initial v,RootOK.stock hd hv,⟨?_,?_⟩,?_⟩
  · intro x ha r
    have hx := (at_one Z hd).mp ha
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
    rw [(start_boundary Z hd).2.1,List.length_cons]; omega
  · rw [Launched,first_bank hd]
    have hz : v.up = 0 := Multiset.card_eq_zero.mp (hv.upSize.trans (by decide))
    rw [Out.all,hz,zero_add] at hb
    exact hb
end
end AKS701.Wave
