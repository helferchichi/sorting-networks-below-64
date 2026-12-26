import AKS701.Movement

/-! Conservation implies the new active volumes. In particular the
35/32 bound follows from the joint bound on eight previous guards,
not from treating the two extremal guards independently. -/
namespace AKS701.Tree
open Circuit Finset
noncomputable section
variable {d n t i : ℕ} {x : Node} {f : State n} {o : Outputs n}

theorem Step.no_parent (h : Step d t) (ha : Active d (t+1) (i+1)) (hn : ¬Splits d t i) :
    i+1 = top d (t+1) ∧ i+2 = top d t := by
  have ht := (h.receives ha).resolve_left hn
  have hm := move_boundary d h.start
  have hl := h.toWindow.top_le
  unfold Splits Active at *
  omega

theorem Play.cover_quiet (p : Play d t f o) (st : Stock d t f) (h : Step d t)
    (ha : Active d (t+1) x.length) (ht : x.length = top d (t+1))
    (hu : x.length+1 = top d t) (he : incoming o x = 0) :
    (heap d (move o) x).card + gap d (t+1) x = span d x.length := by
  have htop : Active d t (x.length+1) := by
    rw [hu]; exact ⟨le_rfl,h.toWindow.top_le,(top_spec d t).1.symm⟩
  have hk (i : Digit) : (heap d f (i::x)).card = span d (x.length+1) := by
    have hh := st.cover (i::x) htop
    rw [gap_top (show (i::x).length ≤ top d t from hu.le),add_zero] at hh
    exact hh
  rw [p.enter st h ha,he,Multiset.card_zero,add_zero,gap_top ht.le,add_zero,heap_size h.toWindow st.support,
    st.support x (by unfold Active at *; omega),Cell.nil_live,Multiset.card_zero,zero_add]
  simp_rw [hk]
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,span_step (h.next.bound ha)]

theorem Play.cover (p : Play d t f o) (st : Stock d t f) (h : Step d t)
    (x : Node) (ha : Active d (t+1) x.length) :
    (heap d (move o) x).card + gap d (t+1) x = span d x.length := by
  cases x with
  | nil =>
    have hm := move_boundary d h.start
    apply p.cover_quiet st h ha _ _ rfl <;> simp only [Active,List.length_nil] at * <;> omega
  | cons i x =>
    by_cases hs : Splits d t x.length
    · rw [p.enter st h ha,incoming,((p x).split hs).size]; exact st.fill h hs i
    · obtain ⟨hu,hv⟩ := h.no_parent (i := x.length) ha hs
      exact p.cover_quiet st h ha hu hv ((p x).shut hs i)

theorem Play.child_debt (p : Play d t f o) (st : Stock d t f) (h : Step d t)
    (ha : Active d (t+1) x.length) (hn : x.length < bot (t+1)) (i : Digit) :
    8*(heap d (move o) (i::x)).card + 8*gap d t (i::x) + cap d (t+1) x.length =
      8*span d (x.length+1) := by
  have hs := h.from_below ha hn
  have he := p.leave st h (x := i::x) hs.1
  rw [((p (i::x)).split hs).upSize,List.length_cons] at he
  have hu := st.cover (i::x) hs.1
  rw [List.length_cons] at hu
  have hf := fringe_exact hs.1 (by have := ha.1; omega)
  rw [up_cap ha] at hf
  omega

theorem Play.packed (p : Play d t f o) (st : Stock d t f) (h : Step d t)
    (x : Node) (ha : Active d (t+1) x.length) (hn : x.length < bot (t+1)) :
    32*(move o x).live.card ≤ 35*cap d (t+1) x.length ∧
    ∀ i : Digit, 8*(heap d (move o) (i::x)).card + cap d (t+1) x.length ≤ 8*span d (x.length+1) ∧
      16*span d (x.length+1) ≤ 16*(heap d (move o) (i::x)).card + 3*cap d (t+1) x.length := by
  have he := p.child_debt st h ha hn
  have hg' (i : Digit) : 512*gap d t (i::x) ≤ 32*cap d (t+1) x.length := by
    have := h.toWindow.gap_le (x := i::x) (h.from_below ha hn).1
    rwa [List.length_cons,up_cap ha] at this
  refine ⟨?_,fun i => by have := he i; have := hg' i; constructor <;> omega⟩
  have hs := sum_congr (s₁ := univ) rfl fun i _ => he i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,smul_eq_mul,← span_step (h.next.bound ha)] at hs
  have hc := p.cover st h x ha
  rw [heap_size h.next (p.inactive st h)] at hc
  have hg := h.toWindow.gap_group (x := x) (h.from_below ha hn).1
  rw [up_cap ha] at hg
  omega

theorem Play.down_ready (p : Play d t f o) (x : Node) :
    Sliced (width (cap d (t+1) x.length)) (move o x).D := by
  cases x with
  | nil => exact Sliced.empty _ _
  | cons i x =>
    by_cases hs : Splits d t x.length
    · exact rewidth hs.1 (((p x).split hs).ordered i)
    · change Sliced _ ((o x).dn i)
      rw [(p x).shut hs]; exact Sliced.empty _ _

/-- For a noninitial node, the downward family is much smaller than the
upward one. At the previous frontier the span suffices. In the interior,
use the opposite inequality on the previous child debt. -/
theorem Play.down_volume (p : Play d t f o) (st : Stock d t f) (h : Step d t)
    (x : Node) : 32*(move o x).D.card ≤ 3*cap d (t+1) x.length := by
  cases x with
  | nil =>
    change 32*(0 : Data n).card ≤ _
    simp
  | cons i x =>
    change 32*((o x).dn i).card ≤ _
    by_cases hs : Splits d t x.length
    · rw [((p x).split hs).size,List.length_cons,down_cap hs.1,blockSize]
      rcases hs.1.2.1.eq_or_lt with hb|hb
      · have hh : span d x.length ≤ cap d t x.length := by
          rw [h.bottom_ratio hb]; exact Nat.le_mul_of_pos_left _ (by positivity)
        rw [span_step (h.toWindow.bound hs.1)] at hh
        omega
      · have := ((st.packed x hs.1 hb).2 i).2
        omega
    · rw [(p x).shut hs,Multiset.card_zero]
      omega

theorem Play.up_volume (p : Play d t f o) (st : Stock d t f) (h : Step d t)
    (ha : Active d (t+1) x.length) : (move o x).U.card ≤ cap d (t+1) x.length := by
  change (∑ i : Digit, (o (i::x)).up).card ≤ _
  rw [Multiset.card_sum]
  by_cases hc : Active d t (x.length+1)
  · rcases h.dichotomy hc with hs|hu
    · have he (i : Digit) : (o (i::x)).up.card = 2*fringe d t (x.length+1) :=
        ((p (i::x)).split hs).upSize
      simp_rw [he]
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      have := fringe_le d t (x.length+1)
      rw [up_cap ha] at this
      omega
    · have he (i : Digit) : (o (i::x)).up.card ≤ span d (x.length+1) := by
        have hh := st.cover (i::x) hc
        rw [heap_size h.toWindow st.support,List.length_cons] at hh
        exact (p.up_le _).trans (by omega)
      apply (sum_le_sum (s := univ) (fun i _ => he i)).trans
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      have hh := h.all_up (d := d) hu
      rw [up_cap ha] at hh
      omega
  · have he (i : Digit) : (o (i::x)).up = 0 := p.up_off st hc
    simp [he]

theorem Play.up_regular (p : Play d t f o) (st : Stock d t f) (h : Step d t)
    (ha : Active d (t+1) x.length) (hl : 2^23 < cap d (t+1) x.length)
    (hn : ¬Turns t (x.length+1)) :
    Sliced (512*width (cap d (t+1) x.length)) (move o x).U := by
  change Sliced _ (∑ i : Digit, (o (i::x)).up)
  by_cases hc : Active d t (x.length+1)
  · have hs := (h.dichotomy hc).resolve_right hn
    rw [← up_width ha hl]
    have hw := width_pos d t (x.length+1)
    have hz : 0 < outWidth (cap d t (x.length+1)) := by unfold outWidth; split <;> omega
    exact Sliced.stack hz (fun i => ((p (i::x)).split hs).upOrdered)
      (m := 2*fringe d t (x.length+1)) (fun i => ((p (i::x)).split hs).upSize)
  · have he (i : Digit) : (o (i::x)).up = 0 := p.up_off st hc
    simp only [he,sum_const_zero]
    exact Sliced.empty _ _

theorem Play.ready (p : Play d t f o) (st : Stock d t f) (h : Step d t)
    (x : Node) (ha : Active d (t+1) x.length) :
    Ready (move o x) (cap d (t+1) x.length)
      (fromTop d (t+1) x.length) (fromBot d (t+1) x.length) (clock d (t+1) x.length) := by
  refine ⟨p.down_ready x,p.up_volume st h ha,?_⟩
  rcases arrival_times h.next h.start ha with hl|⟨hl,hd,hu,he⟩
  · exact Or.inl hl
  · refine Or.inr ⟨hl,Or.inl ⟨p.down_volume st h x,hd,hu,?_⟩⟩
    exact or_iff_not_imp_left.mpr fun he' => p.up_regular st h ha hl (mt he he')

theorem Play.stock (p : Play d t f o) (st : Stock d t f) (h : Step d t) :
    Stock d (t+1) (move o) :=
  ⟨p.inactive st h,p.cover st h,p.packed st h,p.ready st h⟩

end
end AKS701.Tree
