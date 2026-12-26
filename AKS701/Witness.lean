import AKS701.Product
import AKS701.Rate

/-! A prefix vector may be chosen after all permutations are known.
These are deterministic witness implications, uniformly in that vector. -/

namespace AKS701.Shuffle
open Finset Walk Rate
open scoped BigOperators
noncomputable section
variable {w q k : ℕ}

def selected (L : Layout q w k) (xs : List (Row w)) (r : Fin q → ℕ) (i : Fin q) :=
  (word L xs i).take (r i)

def marks (L : Layout q w k) (xs : List (Row w)) (r : Fin q → ℕ) : ℝ :=
  ∑ i, ((selected L xs r i).length : ℝ)

def count (L : Layout q w k) (xs : List (Row w)) (r : Fin q → ℕ) (S : Test w) : ℝ :=
  ∑ i, mass S (selected L xs r i)

def Bulk (L : Layout q w k) (D : ℝ) (xs : List (Row w)) (S : Test w) : Prop :=
  ∀ r, count L xs r S ≤ density S * marks L xs r + D*q

def Fringe (L : Layout q w k) (xs : List (Row w)) (S : Test w) : Prop :=
  ∀ r, marks L xs r ≤ 732*(q:ℝ) →
    count L xs r S ≤ 467*S.card + 0.0049*marks L xs r

theorem peak_bounds (S : Test w) (a : ℝ) (ys : List (Fin w)) (r : ℕ) :
    mass S (ys.take r) - a*(ys.take r).length ≤ peak S a ys := by
  induction ys generalizing r with
  | nil => simp [peak,scan]
  | cons j ys ih =>
    cases r with
    | zero => simpa using peak_nonneg S a (j::ys)
    | succ r =>
      apply le_trans _ (le_max_right 0 (peak S a ys + hit S j - a))
      rw [List.take_succ_cons,mass_cons,List.length_cons,Nat.cast_succ]
      linarith [ih r]

theorem anchor (S : Test w) (hw : 0 < w) (xs ys : List (Fin w)) (r : ℕ) :
    mass S ((xs++ys).take r) - density S*((xs++ys).take r).length ≤
      (mass S xs - density S*xs.length) +
      max (peak S (density S) ys) (peak Sᶜ (density Sᶜ) xs.reverse) := by
  rcases le_total r xs.length with h|h
  · rw [List.take_append_of_le_length h]
    apply le_trans _ (add_le_add le_rfl (le_max_right _ _))
    have hh := peak_bounds Sᶜ (density Sᶜ) xs.reverse (xs.length-r)
    rw [← List.reverse_drop, mass_reverse, List.length_reverse,
      complement S hw,mass_compl] at hh
    have he := congrArg (mass S) (List.take_append_drop r xs)
    rw [mass_append] at he
    have hl : ((xs.take r).length : ℝ) + (xs.drop r).length = xs.length := by
      rw [← Nat.cast_add,← List.length_append,List.take_append_drop]
    rw [complement S hw]
    linarith [congrArg (fun x => density S*x) hl]
  · rw [List.take_append,List.take_of_length_le h, mass_append,List.length_append,Nat.cast_add]
    apply le_trans _ (add_le_add le_rfl (le_max_left _ _))
    linarith [peak_bounds S (density S) ys (r-xs.length)]

def both (L : Layout q w k) (S : Test w) (xs ys : List (Row w)) (i : Fin q) :=
  max (peak S (density S) (word L ys i))
    (peak Sᶜ (density Sᶜ) (word L.flip xs.reverse i))

theorem bulk_witness (L : Layout q w k) (S : Test w) (hw : 0 < w)
    (xs ys : List (Row w)) (r : Fin q → ℕ) :
    count L (xs++ys) r S - density S * marks L (xs++ys) r ≤
      ∑ i, both L S xs ys i := by
  unfold count marks selected
  rw [mul_sum,← sum_sub_distrib]
  have h (i : Fin q) := anchor S hw (word L xs i) (word L ys i) (r i)
  simp only [word_append,both,word_flip]
  apply (sum_le_sum (fun i _ => h i)).trans
  rw [sum_add_distrib,sum_sub_distrib,conservation]
  simp only [word_length,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  have he : (S.card:ℝ) = density S*((k:ℝ)*q) := by
    rw [card_density S,← Nat.cast_mul,← L.width]
  rw [he]
  exact le_of_eq (by ring)

theorem count_le (L : Layout q w k) (xs : List (Row w)) (r : Fin q → ℕ)
    (S : Test w) : count L xs r S ≤ marks L xs r :=
  sum_le_sum fun _ _ => mass_bound _ _

theorem empty_fringe (L : Layout q w k) (xs : List (Row w)) :
    Fringe L xs ∅ := by
  intro r _
  have hz (ys : List (Fin w)) : mass ∅ ys = 0 := by
    induction ys <;> simp_all only [mass_nil,mass_cons,hit,notMem_empty,↓reduceIte,zero_add]
  simp only [count,hz,sum_const_zero,card_empty,Nat.cast_zero,mul_zero,zero_add]
  unfold marks
  positivity

theorem dense_fringe (L : Layout q (2*q) k) (xs : List (Row (2*q))) (S : Test (2*q))
    (hp : 0.781 ≤ density S) : Fringe L xs S := by
  intro r hr
  have hc := card_density S
  push_cast at hc
  linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) q), count_le L xs r S]

theorem large_witness (L : Layout q (2*q) k) (xs : List (Row (2*q))) (S : Test (2*q))
    (hl : 0.002 ≤ density S) (hu : density S ≤ 0.781) (h : ¬ Fringe L xs S) :
    bigTarget (density S)*q ≤ ∑ i, peak S (drift (density S)) (word L xs i) := by
  unfold Fringe at h
  push Not at h
  obtain ⟨r,hr,hbad⟩ := h
  have hsum : count L xs r S - drift (density S)*marks L xs r ≤
      ∑ i, peak S (drift (density S)) (word L xs i) := by
    rw [count,marks,mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun i _ => peak_bounds S _ _ (r i)
  have hc := card_density S
  push_cast at hc
  unfold bigTarget
  linarith [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (drift_bounds hl hu).1)]

/-- When a prefix ends early, only the initial whole-row charge is used. -/
theorem skip_prefix (S : Test w) (xs ys : List (Fin w)) (r : ℕ) :
    mass S ((xs++ys).take r) - 0.0049*((xs++ys).take r).length ≤
      mass S xs + max 0 (peak S 0.0049 ys - 0.0049*xs.length) := by
  rcases le_total r xs.length with h|h
  · rw [List.take_append_of_le_length h]
    apply le_trans _ (add_le_add le_rfl (le_max_left _ _))
    have he := congrArg (mass S) (List.take_append_drop r xs)
    rw [mass_append] at he
    linarith [mass_nonneg S (xs.drop r), Nat.cast_nonneg (α := ℝ) (xs.take r).length]
  · rw [List.take_append,List.take_of_length_le h, mass_append,List.length_append,Nat.cast_add]
    apply le_trans _ (add_le_add le_rfl (le_max_right _ _))
    linarith [peak_bounds S 0.0049 ys (r-xs.length)]

theorem too_short (L : Layout q (2*q) 2) (xs : List (Row (2*q))) (S : Test (2*q))
    (h : xs.length ≤ 250) : Fringe L xs S := by
  intro r _
  have he : count L xs r S ≤ ∑ i, mass S (word L xs i) := by
    apply sum_le_sum
    intro i _
    have hh := congrArg (mass S) (List.take_append_drop (r i) (word L xs i))
    rw [mass_append] at hh
    unfold selected
    linarith [mass_nonneg S ((word L xs i).drop (r i))]
  rw [conservation] at he
  have hl : (xs.length:ℝ) ≤ 250 := by exact_mod_cast h
  have hp : 0 ≤ marks L xs r := by unfold marks; positivity
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) S.card),
    Nat.cast_nonneg (α := ℝ) S.card]

theorem small_witness (L : Layout q (2*q) 2) (xs : List (Row (2*q))) (S : Test (2*q))
    (h : ¬ Fringe L xs S) :
    434*density S*q ≤
      ∑ i, max 0 (peak S 0.0049 (word L (xs.drop 250) i) - 500*0.0049) := by
  have hl : 250 ≤ xs.length := le_of_not_gt (fun e => h (too_short L xs S e.le))
  unfold Fringe at h
  push Not at h
  obtain ⟨r,_,hbad⟩ := h
  have hh (i : Fin q) := skip_prefix S (word L (xs.take 250) i) (word L (xs.drop 250) i) (r i)
  simp only [← word_append,List.take_append_drop,word_length,List.length_take,min_eq_left hl] at hh
  have hs := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,conservation,List.length_take,min_eq_left hl] at hs
  have hc := card_density S
  push_cast at hc
  unfold count marks selected at hbad
  norm_num at hbad hs ⊢
  linarith

end
end AKS701.Shuffle
