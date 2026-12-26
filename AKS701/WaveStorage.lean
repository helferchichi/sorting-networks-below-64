import AKS701.WaveMovement

/-! Conservation, packet sizes at every elevation, and the sorted
downward-arrival invariant for exact receivers. -/
namespace AKS701.Wave
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Param}
variable {d n t i : ℕ} {x : Node Z} {f : State Z n} {o : Outputs Z n}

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
    · obtain ⟨hu,hv⟩ := h.no_parent (i := x.length) ha hs
      exact p.cover_quiet st h ha hu hv ((p x).shut hs i)

theorem Play.child_debt (p : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (ha : On Z d (t+1) x.length) (hn : x.length < bot (t+1)) (i : Fin Z.b) :
    Z.b*(heap d (move o) (i::x)).card + Z.b*gap d t (i::x) + cap Z d (t+1) x.length =
      Z.b*span Z d (x.length+1) := by
  have hs := h.from_below ha hn
  have he := p.leave st h (x := i::x) hs.1
  rw [((p (i::x)).split hs).upSize,List.length_cons] at he
  have hu := st.cover (i::x) hs.1
  rw [List.length_cons] at hu
  have hf := fringe_exact hs.1 (by have := ha.1; omega)
  rw [up_cap ha] at hf
  have hc : Z.b*(2*fringe Z d t (x.length+1)) = cap Z d (t+1) x.length := by
    apply Nat.eq_of_mul_eq_mul_left Z.u_pos
    rw [← hf,← Z.bg]; ring
  rw [← hc,add_right_comm,← mul_add,he,← mul_add,hu]

theorem Play.packed (p : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (x : Node Z) (ha : On Z d (t+1) x.length) (hn : x.length < bot (t+1)) :
    cap Z d (t+1) x.length ≤ 2*(move o x).live.card ∧
    (move o x).live.card ≤ 2*cap Z d (t+1) x.length ∧
    ∀ i : Fin Z.b, Z.b*(heap d (move o) (i::x)).card + cap Z d (t+1) x.length ≤
      Z.b*span Z d (x.length+1) := by
  have he := p.child_debt st h ha hn
  have hg' (i : Fin Z.b) : Z.b*gap d t (i::x) ≤ cap Z d (t+1) x.length := by
    have hv := h.toWindow.gap_le (x := i::x) (h.from_below ha hn).1
    rw [List.length_cons,up_cap ha,← Z.bg,
      show 2*Z.b*Z.u*gap d t (i::x) = Z.u*(2*(Z.b*gap d t (i::x))) by ring] at hv
    have := Nat.le_of_mul_le_mul_left hv Z.u_pos
    omega
  have hs := sum_congr (s₁ := univ) rfl fun i _ => he i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,smul_eq_mul,← span_step (h.next.bound ha),← mul_add,← mul_add] at hs
  have hbp := Nat.zero_lt_of_lt Z.b_gt
  have hv := Nat.eq_of_mul_eq_mul_left hbp hs
  have hc := p.cover st h x ha
  rw [heap_size h.next (p.inactive st h)] at hc
  have hg := sum_le_sum (s := univ) (fun i _ => hg' i)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hg
  have hu := Nat.le_of_mul_le_mul_left hg hbp
  have hl := (Nat.mul_le_mul_right _ Z.gr).trans (h.next.gap_le (x := x) ha)
  exact ⟨by omega,by omega,fun i => by have := he i; omega⟩

theorem Play.down_ready (p : Play d t f o) (x : Node Z) :
    Small Z d (t+1) x.length → Sliced 1 (move o x).D := by
  intro hl
  cases x with
  | nil => exact Sliced.empty _ _
  | cons i x =>
    by_cases hs : Splits Z d t x.length
    · rw [Small,List.length_cons,step_down] at hl
      exact ((p x).split hs).ordered (by unfold Small; omega) i
    · change Sliced _ ((o x).dn i)
      rw [(p x).shut hs]; exact Sliced.empty _ _

theorem Play.stock (p : Play d t f o) (st : Stock d t f) (h : Step Z d t) :
    Stock d (t+1) (move o) :=
  ⟨p.inactive st h,p.cover st h,p.packed st h,fun x _ => p.down_ready x⟩

end
end AKS701.Wave
