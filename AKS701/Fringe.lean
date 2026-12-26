import AKS701.Witness

/-! The sparse witness estimate, first at a fixed set, then for all sizes
and all sets at once. No variable here restricts the prefix vector. -/

namespace AKS701.Shuffle
open Finset Walk Rate Real
open scoped BigOperators
noncomputable section
variable {q w k n : ℕ}
open Classical in
def bad (P : Prop) : ℝ := if P then 0 else 1

theorem bad_nonneg (P : Prop) : 0 ≤ bad P := by unfold bad; split <;> norm_num

theorem of_bad {P : Prop} (h : bad P < 1) : P := by
  by_contra e
  simp [bad,e] at h

theorem bad_union {ι : Type} (s : Finset ι) (P : ι → Prop) :
    bad (∀ i ∈ s, P i) ≤ ∑ i ∈ s, bad (P i) := by
  by_cases h : ∀ i ∈ s, P i
  · rw [bad,if_pos h]
    exact sum_nonneg (fun i _ => bad_nonneg _)
  rw [bad,if_neg h]
  push Not at h
  obtain ⟨i,hi,hp⟩ := h
  have he : bad (P i) = 1 := by simp [bad,hp]
  exact he.ge.trans (single_le_sum (f := fun i => bad (P i)) (fun _ _ => bad_nonneg _) hi)

theorem markov {R : Type} [Fintype R] (n q : ℕ) {P : List R → Prop}
    (X : List R → Fin q → ℝ) (t D : ℝ) (ht : 0 ≤ t)
    (h : ∀ xs, xs.length = n → ¬P xs → D*q ≤ ∑ i, X xs i) :
    sample n (fun xs => bad (P xs)) ≤
      exp (-(t*(D*q))) * sample n (fun xs => ∏ i, exp (t*X xs i)) := by
  rw [← sample.mul]
  apply sample.mono
  intro xs hx
  rw [← Real.exp_sum,← Real.exp_add,← mul_sum]
  unfold bad
  split
  · exact (exp_pos _).le
  · rename_i hn
    rw [one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_left (h xs hx hn) ht]

theorem markov_exp {R : Type} [Fintype R] (n q : ℕ) {P : List R → Prop}
    (X : List R → Fin q → ℝ) (t D C : ℝ) (ht : 0 ≤ t)
    (h : ∀ xs, xs.length = n → ¬P xs → D*q ≤ ∑ i, X xs i)
    (he : sample n (fun xs => ∏ i, exp (t*X xs i)) ≤ exp (t*D-C)^q) :
    sample n (fun xs => bad (P xs)) ≤ exp (-(q:ℝ)*C) := by
  apply (markov n q X t D ht h).trans
  apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add]
  exact le_of_eq (by congr 1; ring)

theorem fixed_fringe (L : Layout q (2*q) 2) (n : ℕ) (S : Test (2*q))
    (hv : 0 < S.card) :
    sample n (fun xs => bad (Fringe L xs S)) ≤
      exp (-(q:ℝ)*(charge (density S)+loss (density S))) := by
  let p := density S
  have hp : 0 < p := by
    have hq : 0 < 2*q := hv.trans_le (card_bound S)
    unfold p density
    positivity
  by_cases hd : 0.781 ≤ p
  · exact sample.le fun xs _ => by
      rw [bad, if_pos (dense_fringe L xs S hd)]
      exact (exp_pos _).le
  have hu : p ≤ 0.781 := le_of_not_ge hd
  by_cases hs : p ≤ 0.002
  · have ht : 0 ≤ tilt p := by linarith [tilt_lower hp hs]
    apply markov_exp n q
      (fun xs i => max 0 (peak S 0.0049 (word L (xs.drop 250) i) - 500*0.0049))
      (tilt p) (434*p) _ ht (fun xs _ => small_witness L xs S)
    change sample n (fun xs =>
      ∏ i, excess (tilt p) (500*0.0049) (peak S 0.0049 (word L (xs.drop 250) i))) ≤ _
    rw [sample.drop n 250 (fun xs =>
      ∏ i, excess (tilt p) (500*0.0049) (peak S 0.0049 (word L xs i)))]
    apply (product_const L S 0.0049 _ (Good.excess_good ht (500*0.0049))).trans
    apply pow_le_pow_left₀ (Walk.nonneg (prob S) (fun _ => (exp_pos _).le)) _ q
    apply (small_mgf hp hs _).trans
    apply exp_le_exp.mpr
    change _ ≤ tilt p * (434*p) - (charge p + loss p)
    rw [loss,if_pos hs]
    linarith [small_gap hp hs]
  · have hl : 0.002 ≤ p := le_of_not_ge hs
    apply markov_exp n q (fun xs i => peak S (drift p) (word L xs i))
      0.2 (bigTarget p) _ (by norm_num) (fun xs _ => large_witness L xs S hl hu)
    apply (product_const L S (drift p) _ (Good.exponential (by norm_num : (0:ℝ) ≤ 0.2))).trans
    apply pow_le_pow_left₀ (Walk.nonneg (prob S) (fun _ => (exp_pos _).le)) _ q
    apply (large_mgf hl hu _).trans
    apply exp_le_exp.mpr
    change _ ≤ 0.2*bigTarget p - (charge p + loss p)
    rw [loss,if_neg hs]
    linarith

theorem size_fringe (L : Layout q (2*q) 2) (hq : 70 ≤ q) (n : ℕ)
    (v : ℕ) (hv : 1 ≤ v) :
    (∑ S ∈ (univ : Test (2*q)).powersetCard v,
      sample n (fun xs => bad (Fringe L xs S))) ≤ exp (-1.68 - 0.4*v) := by
  let p : ℝ := v / ((2*q:ℕ):ℝ)
  have hp : (v:ℝ) = 2*p*q := by unfold p; push_cast; field_simp
  apply le_trans _ (counted hq hv hp)
  have he :
      (∑ _S ∈ (univ : Test (2*q)).powersetCard v,
        exp (-(q:ℝ)*(charge p+loss p))) =
      ((2*q).choose v:ℝ) * exp (-(q:ℝ)*(charge p+loss p)) := by
    rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← he]
  apply sum_le_sum
  intro S hS
  have hc := (mem_powersetCard.mp hS).2
  have hd : density S = p := by rw [density,hc]
  simpa only [hd] using fixed_fringe L n S (by omega)

theorem geometric (n : ℕ) :
    (∑ v ∈ Icc 1 n, exp (-1.68-0.4*v)) ≤ exp (-1.68) / (exp 0.4-1) := by
  have h : exp (-0.4) < 1 := exp_lt_one_iff.mpr (by norm_num)
  apply (Chvatal.geom_right_sum _ (exp_pos _) h
    (fun v => exp (-1.68-0.4*v)) (fun _ => (exp_pos _).le) 1 n ?_).trans
  · have hn : 0 < exp 0.4 - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by norm_num))
    apply le_of_eq
    rw [Nat.cast_one,mul_one,exp_sub,div_eq_div_iff (by linarith : 1-exp (-0.4) ≠ 0)
      hn.ne',exp_neg (0.4:ℝ)]
    field_simp
  intro v _ _
  dsimp only
  rw [← exp_add,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by congr 1; ring)

def Sparse (L : Layout q w k) (xs : List (Row w)) := ∀ S, Fringe L xs S

theorem fringe_fail (L : Layout q (2*q) 2) (hq : 70 ≤ q) (n : ℕ) :
    sample n (fun xs => bad (Sparse L xs)) ≤ exp (-1.68) / (exp 0.4-1) := by
  let sets (v : ℕ) := (univ : Test (2*q)).powersetCard v
  let J := Icc 1 (2*q)
  have hu (xs : List (Row (2*q))) (_ : xs.length = n) :
      bad (Sparse L xs) ≤ ∑ v ∈ J, ∑ S ∈ sets v, bad (Fringe L xs S) := by
    have eq : Sparse L xs ↔ ∀ v ∈ J, ∀ S ∈ sets v, Fringe L xs S := by
      constructor
      · exact fun h _ _ _ _ => h _
      · intro h S
        rcases S.eq_empty_or_nonempty with hS|hS
        · rw [hS]; exact empty_fringe L xs
        exact h _ (mem_Icc.mpr ⟨card_pos.mpr hS, card_bound S⟩) S
          (mem_powersetCard.mpr ⟨subset_univ _,rfl⟩)
    rw [eq]
    exact (bad_union J (fun v => ∀ S ∈ sets v, Fringe L xs S)).trans
      (sum_le_sum fun v _ => bad_union (sets v) (Fringe L xs))
  apply (sample.mono hu).trans
  rw [sample.sum n J (fun v xs => ∑ S ∈ sets v, bad (Fringe L xs S))]
  apply le_trans _ (geometric (2*q))
  refine sum_le_sum fun v hv => ?_
  rw [sample.sum n (sets v) (fun S xs => bad (Fringe L xs S))]
  exact size_fringe L hq n v (mem_Icc.mp hv).1

end
end AKS701.Shuffle
