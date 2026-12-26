import AKS701.Relay.Scale

/-! Directed deficits and exact guard identities, with arbitrary radix. -/
namespace AKS701.Relay
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000

instance (Z : Param) : NeZero Z.b := ⟨(Nat.zero_lt_of_lt Z.b_gt).ne'⟩
def Param.hi (Z : Param) : Fin Z.b := ⟨Z.b-1,by have := Z.b_gt; omega⟩
theorem Param.hi_val (Z : Param) : Z.hi.val+1 = Z.b := by
  have := Z.b_gt; unfold hi; simp; omega
theorem Param.ne_hi (Z : Param) : 0 ≠ Z.hi := by
  intro e; have := Z.hi_val; rw [← e,Fin.val_zero] at this
  have := Z.b_gt; omega

def west {k : ℕ} {α : Type} [AddCommMonoid α] (f : Fin k → α) (j : ℕ) := ∑ i ∈ before k j, f i
def east {k : ℕ} {α : Type} [AddCommMonoid α] (f : Fin k → α) (j : ℕ) := ∑ i ∈ after k j, f i
theorem sums {k : ℕ} {α : Type} [AddCommMonoid α] (f : Fin k → α) (j : ℕ) :
    west f j + east f j = ∑ i, f i := before_after f j

abbrev Node (Z : Param) := List (Fin Z.b)
variable {Z : Param}
variable {d t i j : ℕ} {x : Node Z}

def base (d : ℕ) : Node Z → ℕ
  | [] => 0
  | h::x => base d x + h.val*span Z d (x.length+1)

def edge (d : ℕ) (e : Fin Z.b) : ℕ → Node Z → ℕ
  | _, [] => 0
  | t, h::x => if h = e ∧ first Z d t ≤ x.length then
      edge d e (t-1) x + cap Z d (t-1) x.length / Z.g else 0

def gap (d t : ℕ) (x : Node Z) := edge d 0 t x + edge d Z.hi t x
def fringe (Z : Param) (d t i : ℕ) := if first Z d (t+1) ≤ i then cap Z d t i / Z.g else 0
def lower (d t : ℕ) (x : Node Z) := base d x + edge d 0 t x
def upper (d t : ℕ) (x : Node Z) := base d x + span Z d x.length - edge d Z.hi t x

def border (d t : ℕ) (x : Node Z) (j : ℕ) :=
  base d x + j*span Z d (x.length+1) + (if j = 0 then edge d 0 t (0::x) else 0)
    - (if j = Z.b then edge d Z.hi t (Z.hi::x) else 0)

theorem edge_top (e : Fin Z.b) (h : x.length ≤ first Z d t) : edge d e t x = 0 := by
  cases x with
  | nil => rfl
  | cons j x => rw [edge,if_neg (by simp only [List.length_cons] at h; omega)]

theorem gap_top (h : x.length ≤ first Z d t) : gap d t x = 0 := by
  rw [gap,edge_top _ h,edge_top _ h,zero_add]

theorem fringe_exact (ha : On Z d t i) (h : first Z d (t+1) ≤ i) :
    Z.g*fringe Z d t i = cap Z d t i := by
  have hl := guard_floor ha h
  have := Z.y_eq
  rw [fringe,if_pos h]
  exact Nat.mul_div_cancel' (pow_dvd_pow 2 (by omega : 4*Z.z+1 ≤ (lc Z d t i).toNat))

theorem fringe_le (Z : Param) (d t i : ℕ) : Z.g*fringe Z d t i ≤ cap Z d t i := by
  unfold fringe; split
  · exact Nat.mul_div_le _ _
  · simp

theorem fringe_spec (ha : On Z d t i) :
    fringe Z d t i = 0 ∨ Z.g*fringe Z d t i = cap Z d t i := by
  by_cases h : first Z d (t+1) ≤ i
  · exact Or.inr (fringe_exact ha h)
  · exact Or.inl (if_neg h)

theorem fringe_zero (ha : On Z d t i) (hi : 0 < i) (hf : fringe Z d t i = 0) :
    cap Z d t i ≤ Z.g := by
  have h : i < first Z d (t+1) := by
    by_contra! h
    have he := fringe_exact ha h
    rw [hf,mul_zero] at he
    exact (cap_pos Z d t i).ne he
  have hl := guard_ceiling ha hi h
  have := Z.y_eq
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (lc Z d t i).toNat ≤ 4*Z.z+1)

theorem edge_send (_ha : On Z d t x.length) (e h : Fin Z.b) :
    edge d e (t+1) (h::x) = if h = e then edge d e t x + fringe Z d t x.length else 0 := by
  rw [edge,Nat.add_sub_cancel,fringe]
  by_cases h' : first Z d (t+1) ≤ x.length
  · simp [h']
  have hx : x.length ≤ first Z d t := by
    have hv := (first_spec Z d (t+1)).2.2 (first Z d t+1)
      (by have := (first_spec Z d t).1; omega)
      (by have := step_down Z d t (first Z d t); have := (first_spec Z d t).2.1; omega)
    omega
  simp [h',edge_top _ hx]

theorem Window.previous (h : Window Z d (t+1)) (ht : 1 ≤ t) : Step Z d t :=
  ⟨⟨h.large,ht,Nat.le_of_succ_le h.stop⟩,h.stop⟩

theorem Window.parent (h : Window Z d t) (ha : On Z d t (i+1)) (hi : first Z d t ≤ i) :
    ∃ u, t = u+1 ∧ Step Z d u ∧ Splits Z d u i := by
  have ht : 1 < t := by
    have hs := start_boundary Z h.large
    have := h.start
    by_contra! h'
    obtain rfl : t = 1 := by omega
    unfold On at ha; omega
  cases t with
  | zero => omega
  | succ t =>
    have hh := h.previous (by omega)
    exact ⟨t,rfl,hh,(hh.receives ha).resolve_right (by omega)⟩

theorem Window.gap_wt (h : Window Z d t) (ha : On Z d t x.length) :
    Z.g*gap d t x ≤ wt Z d t x.length := by
  induction x generalizing t with
  | nil => simp [gap,edge]
  | cons j x ih =>
    by_cases hi : first Z d t ≤ x.length
    · obtain ⟨u,rfl,hu,hs⟩ := h.parent (by simpa using ha) hi
      have hb := ih hu.toWindow hs.1
      have hf := fringe_le Z d u x.length
      rw [List.length_cons,(down_cap hs.1).2.2,gap,edge_send hs.1,edge_send hs.1]
      rw [gap,mul_add] at hb
      by_cases h0 : j = 0
      · subst j; rw [if_pos rfl,if_neg Z.ne_hi,add_zero,mul_add]; omega
      · rw [if_neg h0,zero_add]
        split
        · rw [mul_add]; omega
        · simp
    · rw [gap_top (by simp only [List.length_cons]; omega)]; simp

theorem Window.gap_le (h : Window Z d t) (ha : On Z d t x.length) :
    Z.g*gap d t x ≤ 55*cap Z d t x.length :=
  (h.gap_wt ha).trans (wt_bounds _ _ _ _).2

theorem edge_decrease (h : Window Z d t) (h' : Window Z d (t+2)) (ha : On Z d t x.length)
    (hb : On Z d (t+2) x.length) (e : Fin Z.b) (he' : e = 0 ∨ e = Z.hi) :
    edge d e (t+2) x ≤ edge d e t x := by
  cases x with
  | nil => exact le_rfl
  | cons j x =>
    by_cases hj : j = e
    · subst j
      by_cases hi : first Z d t ≤ x.length
      · obtain ⟨u,rfl,hu,hs⟩ := h.parent (by simpa using ha) hi
        have he := fringe_exact hs.1 hi
        have hl := h'.gap_le hb
        have hc := two_cap hb
        have hp : 110 ≤ Z.b := by have := Z.b_min; omega
        rw [List.length_cons] at hc hl
        have hd := (down_cap hs.1).2.1
        have hle : edge d e (u+1+2) (e::x) ≤ gap d (u+1+2) (e::x) := by
          rcases he' with rfl|rfl <;> unfold gap <;> omega
        rw [edge_send hs.1,if_pos rfl]
        apply hle.trans
        apply le_trans _ (Nat.le_add_left _ _)
        apply Nat.le_of_mul_le_mul_left _ Z.g_pos
        rw [he]
        have := Nat.mul_le_mul_right (cap Z d (u+1+2) (x.length+1)) hp
        omega
      · have hm := (move_boundary Z d h.start).2.2.1
        rw [edge_top _ (by simp only [List.length_cons]; omega)]; omega
    · simp [edge,hj]

theorem gap_prefix (ha : On Z d t x.length) (hj : j ≤ Z.b) :
    west (fun k => gap d (t+1) (k::x)) j =
      (if j = 0 then 0 else edge d 0 t x + fringe Z d t x.length) +
      (if j = Z.b then edge d Z.hi t x + fringe Z d t x.length else 0) := by
  have := Z.hi_val
  simp only [west,gap,edge_send ha,sum_add_distrib,sum_ite_eq',before,mem_filter,mem_univ,
    true_and,Fin.val_zero]
  split_ifs <;> omega

theorem gap_sum (ha : On Z d t x.length) :
    (∑ j : Fin Z.b, gap d (t+1) (j::x)) = gap d t x + 2*fringe Z d t x.length := by
  have he := gap_prefix ha (j := Z.b) le_rfl
  simp only [west,before_full,NeZero.ne Z.b,if_false,if_true] at he
  rw [he,gap]; omega

end
end AKS701.Relay
