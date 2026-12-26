import AKS701.Scale

/-! A node is a path written with the most recent digit first. The two
directed deficits are fixed by the schedule, independently of all keys. -/
namespace AKS701.Tree
open Circuit Finset
noncomputable section
abbrev Node := List Digit
variable {d t i j : ℕ} {x : Node}

def base (d : ℕ) : Node → ℕ
  | [] => 0
  | h::x => base d x + h.val*span d (x.length+1)

def edge (d : ℕ) (e : Digit) : ℕ → Node → ℕ
  | _, [] => 0
  | t, h::x => if h = e ∧ top d t ≤ x.length then
      edge d e (t-1) x + cap d (t-1) x.length / 512 else 0

def gap (d t : ℕ) (x : Node) := edge d 0 t x + edge d 7 t x
def fringe (d t i : ℕ) := if top d (t+1) ≤ i then cap d t i / 512 else 0
def lower (d t : ℕ) (x : Node) := base d x + edge d 0 t x
def upper (d t : ℕ) (x : Node) := base d x + span d x.length - edge d 7 t x

def border (d t : ℕ) (x : Node) (j : ℕ) :=
  base d x + j*span d (x.length+1) + (if j = 0 then edge d 0 t (0::x) else 0)
    - (if j = 8 then edge d 7 t (7::x) else 0)

theorem edge_top (e : Digit) (h : x.length ≤ top d t) : edge d e t x = 0 := by
  cases x with
  | nil => rfl
  | cons j x => rw [edge,if_neg (by simp only [List.length_cons] at h; omega)]

theorem gap_top (h : x.length ≤ top d t) : gap d t x = 0 := by
  rw [gap,edge_top _ h,edge_top _ h,zero_add]

theorem fringe_exact (ha : Active d t i) (h : top d (t+1) ≤ i) :
    512*fringe d t i = cap d t i := by
  have hm := (top_spec d (t+1)).1
  have hl := (guard_integrality ha).2.1 (by unfold Active at ha; omega)
  rw [fringe,if_pos h]
  exact cap_div (k := 9) (Nat.pow_le_pow_right (by decide) (by omega))

theorem fringe_le (d t i : ℕ) : 512*fringe d t i ≤ cap d t i := by
  unfold fringe; split
  · exact Nat.mul_div_le _ _
  · simp

theorem fringe_spec (ha : Active d t i) : fringe d t i = 0 ∨ 512*fringe d t i = cap d t i := by
  by_cases h : top d (t+1) ≤ i
  · exact Or.inr (fringe_exact ha h)
  · exact Or.inl (if_neg h)

theorem fringe_zero (ha : Active d t i) (hi : 0 < i) (hf : fringe d t i = 0) :
    cap d t i < 512 := by
  have h : i < top d (t+1) := by
    by_contra! h
    have := fringe_exact ha h
    have := cap_pos d t i
    omega
  have hl := (guard_integrality ha).2.2 hi h
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : (logCap d t i).toNat < 9)

theorem edge_send (ha : Active d t x.length) (e h : Digit) :
    edge d e (t+1) (h::x) = if h = e then edge d e t x + fringe d t x.length else 0 := by
  rw [edge,Nat.add_sub_cancel,fringe]
  by_cases h' : top d (t+1) ≤ x.length
  · simp [h']
  have hx : x.length ≤ top d t := by
    have ht := (top_spec d (t+1)).1
    have hc := active_log ha
    have hp := (top_spec d t).1
    have he := (top_spec d (t+1)).2.2
    by_contra! h
    have h1 : 4 ≤ logCap d (t+1) (x.length-1) := by
      have := (top_spec d t).2.1
      unfold Active logCap at *; omega
    have := he (x.length-1) (by unfold Active at ha; omega) h1
    omega
  simp [h',edge_top _ hx]

theorem Window.previous (h : Window d (t+1)) (ht : 1 ≤ t) : Step d t :=
  ⟨⟨h.large,ht,Nat.le_of_succ_le h.stop⟩,h.stop⟩

theorem Window.parent (h : Window d t) (ha : Active d t (i+1)) (hi : top d t ≤ i) :
    ∃ u, t = u+1 ∧ Step d u ∧ Splits d u i := by
  have ht : 1 < t := by
    have hs := start_boundary h.large
    have := h.start
    by_contra! h'
    obtain rfl : t = 1 := by omega
    unfold Active at ha; omega
  cases t with
  | zero => omega
  | succ t =>
    have hh := h.previous (by omega)
    exact ⟨t,rfl,hh,(hh.receives ha).resolve_right (by omega)⟩

theorem Window.gap_le (h : Window d t) (ha : Active d t x.length) :
    512*gap d t x ≤ cap d t x.length := by
  induction x generalizing t with
  | nil => simp [gap,edge]
  | cons j x ih =>
    by_cases hi : top d t ≤ x.length
    · obtain ⟨u,rfl,hu,hs⟩ := h.parent (by simpa using ha) hi
      have hb := ih hu.toWindow hs.1
      have hf := fringe_le d u x.length
      rw [List.length_cons,down_cap hs.1,gap,edge_send hs.1,edge_send hs.1]
      unfold gap at hb
      have hne : (0:Digit) ≠ 7 := by decide
      by_cases h0 : j = 0
      · subst j; rw [if_pos rfl,if_neg hne]; omega
      · rw [if_neg h0]; split <;> omega
    · rw [gap_top (by simp only [List.length_cons]; omega)]; simp

theorem edge_decrease (h : Window d t) (h' : Window d (t+2)) (ha : Active d t x.length)
    (hb : Active d (t+2) x.length) (e : Digit) (he' : e = 0 ∨ e = 7) :
    edge d e (t+2) x ≤ edge d e t x := by
  cases x with
  | nil => exact le_rfl
  | cons j x =>
    by_cases hj : j = e
    · subst j
      by_cases hi : top d t ≤ x.length
      · obtain ⟨u,rfl,hu,hs⟩ := h.parent (by simpa using ha) hi
        have he := fringe_exact hs.1 hi
        have hl := h'.gap_le hb
        have hc := two_cap hb
        rw [List.length_cons,down_cap hs.1] at hc
        rw [List.length_cons] at hl
        have hle : edge d e (u+1+2) (e::x) ≤ gap d (u+1+2) (e::x) := by
          rcases he' with rfl|rfl <;> unfold gap <;> omega
        rw [edge_send hs.1,if_pos rfl]
        omega
      · have hm := (move_boundary d h.start).2.2.1
        rw [edge_top _ (by simp only [List.length_cons]; omega)]; omega
    · simp [edge,hj]

theorem gap_prefix (ha : Active d t x.length) (hj : j ≤ 8) :
    leftSum (fun k => gap d (t+1) (k::x)) j =
      (if j = 0 then 0 else edge d 0 t x + fringe d t x.length) +
      (if j = 8 then edge d 7 t x + fringe d t x.length else 0) := by
  simp only [leftSum,gap,edge_send ha,sum_add_distrib,sum_ite_eq',before,mem_filter,mem_univ,
    true_and,show (0:Digit).val = 0 from rfl,show (7:Digit).val = 7 from rfl]
  split_ifs <;> omega

theorem gap_sum (ha : Active d t x.length) :
    (∑ j : Digit, gap d (t+1) (j::x)) = gap d t x + 2*fringe d t x.length := by
  have he := gap_prefix ha (j := 8) le_rfl
  simp only [leftSum,before_full,show ¬(8:ℕ) = 0 by decide,if_false,if_true] at he
  rw [he,gap]; omega

theorem Window.gap_group (h : Window d t) (ha : Active d t (x.length+1)) :
    1024*(∑ j : Digit, gap d t (j::x)) ≤ 3*cap d t (x.length+1) := by
  by_cases hi : top d t ≤ x.length
  · obtain ⟨u,rfl,hu,hs⟩ := h.parent ha hi
    rw [gap_sum hs.1,down_cap hs.1]
    have hb := hu.toWindow.gap_le (x := x) hs.1
    have hf := fringe_le d u x.length
    omega
  have he (j : Digit) : gap d t (j::x) = 0 := gap_top (by simp only [List.length_cons]; omega)
  simp [he]

end
end AKS701.Tree
