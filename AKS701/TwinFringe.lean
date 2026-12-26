import AKS701.TwinBulk
import AKS701.Padding

/-!
# Simultaneous choice of both rectangular shuffles

The two matrices may have unrelated heights, including zero. First
bound the sum of the two excesses using the total number of marked keys.
Only then take a union bound over the common destination sets.
-/
namespace AKS701.Shuffle
open Finset Real Walk TwinRate
noncomputable section
set_option maxHeartbeats 1600000
variable {q m n : ℕ}

abbrev PairRows (q : ℕ) := List (Row (2*q))

def twinFringe (L : Layout q (2*q) 2) (xs ys : PairRows q) (S : Test (2*q)) :=
  ∀ r s, marks L xs r + marks L ys s ≤ 658*(q:ℝ) →
    count L xs r S + count L ys s S ≤ 464*S.card + 0.0066*(marks L xs r + marks L ys s)

def twinSparse (L : Layout q (2*q) 2) (xs ys : PairRows q) := ∀ S, twinFringe L xs ys S

def twinWorks (L : Layout q (2*q) 2) (xs ys : PairRows q) :=
  twinWide L xs ys ∧ twinSparse L xs ys ∧ twinSparse L.flip xs.reverse ys.reverse

theorem zero_twin (L : Layout q (2*q) 2) (xs ys : PairRows q) :
    twinFringe L xs ys ∅ := by
  intro r s _
  have he (zs : PairRows q) (a : Fin q → ℕ) : count L zs a ∅ = 0 := by
    have hz (us : List (Fin (2*q))) : mass ∅ us = 0 := by
      induction us <;> simp_all only [mass_nil,mass_cons,hit,notMem_empty,↓reduceIte,zero_add]
    simp only [count,hz,sum_const_zero]
  rw [he,he,zero_add]
  unfold marks
  positivity

theorem dense_twin (L : Layout q (2*q) 2) (xs ys : PairRows q) (S : Test (2*q))
    (hp : 0.75 ≤ density S) : twinFringe L xs ys S := by
  intro r s hr
  have hc := card_density S
  push_cast at hc
  linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) q),
    count_le L xs r S, count_le L ys s S, Nat.cast_nonneg (α := ℝ) q]

def far (L : Layout q (2*q) 2) (S : Test (2*q)) (xs : PairRows q) :=
  ∑ i, peak S (drift (density S)) (word L xs i)

theorem far_le (L : Layout q (2*q) 2) (S : Test (2*q)) (xs : PairRows q) (r : Fin q → ℕ) :
    count L xs r S - drift (density S)*marks L xs r ≤ far L S xs := by
  rw [count,marks,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun i _ => peak_bounds S _ _ (r i)

theorem far_witness (L : Layout q (2*q) 2) (xs ys : PairRows q) (S : Test (2*q))
    (hl : 0.002 ≤ density S) (hu : density S ≤ 0.75) (h : ¬twinFringe L xs ys S) :
    big (density S)*q ≤ far L S xs + far L S ys := by
  unfold twinFringe at h
  push Not at h
  obtain ⟨r,s,hr,hbad⟩ := h
  have hc := card_density S
  push_cast at hc
  unfold big
  linarith [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (drift_bounds hl hu).1),
    far_le L S xs r,far_le L S ys s]

theorem far_moment (L : Layout q (2*q) 2) (S : Test (2*q)) (n : ℕ)
    (hl : 0.002 ≤ density S) (hu : density S ≤ 0.75) :
    sample n (fun xs => exp (0.25*far L S xs)) ≤
      exp ((0.25*big (density S) - charge (density S) -
        (0.8*density S+0.048))/2) ^ q := by
  unfold far
  simp_rw [mul_sum,Real.exp_sum]
  apply (product_const L S (drift (density S)) _
    (Good.exponential (by norm_num : (0:ℝ) ≤ 0.25))).trans
  apply pow_le_pow_left₀ (Walk.nonneg (prob S) (fun _ => (exp_pos _).le)) _ q
  exact large_mgf hl hu _

def near (L : Layout q (2*q) 2) (S : Test (2*q)) (xs : PairRows q) :=
  ∑ i, max 0 (peak S 0.0066 (word L (xs.drop 152) i) - 304*0.0066)

theorem jump (S : Test (2*q)) (xs ys : List (Fin (2*q))) (r : ℕ) :
    mass S ((xs++ys).take r) - 0.0066*((xs++ys).take r).length ≤
      mass S xs + max 0 (peak S 0.0066 ys - 0.0066*xs.length) := by
  rcases le_total r xs.length with h|h
  · rw [List.take_append_of_le_length h]
    apply le_trans _ (add_le_add le_rfl (le_max_left _ _))
    have he := congrArg (mass S) (List.take_append_drop r xs)
    rw [mass_append] at he
    linarith [mass_nonneg S (xs.drop r), Nat.cast_nonneg (α := ℝ) (xs.take r).length]
  · rw [List.take_append,List.take_of_length_le h, mass_append,List.length_append,Nat.cast_add]
    apply le_trans _ (add_le_add le_rfl (le_max_right _ _))
    linarith [peak_bounds S 0.0066 ys (r-xs.length)]

theorem near_le (L : Layout q (2*q) 2) (S : Test (2*q)) (xs : PairRows q) (r : Fin q → ℕ) :
    count L xs r S - 0.0066*marks L xs r ≤ 152*S.card + near L S xs := by
  rcases le_total 152 xs.length with hl|hl
  · have hh (i : Fin q) := jump S (word L (xs.take 152) i) (word L (xs.drop 152) i) (r i)
    simp only [← word_append,List.take_append_drop,word_length,List.length_take,min_eq_left hl] at hh
    have hs := sum_le_sum (s := univ) (fun i _ => hh i)
    rw [sum_sub_distrib,← mul_sum,sum_add_distrib,conservation,List.length_take,min_eq_left hl] at hs
    unfold count marks selected near
    norm_num at hs ⊢
    exact hs
  · have he : count L xs r S ≤ ∑ i, mass S (word L xs i) :=
      sum_le_sum fun _ _ => mass_take_le _ _ _
    rw [conservation] at he
    have h' := he.trans (mul_le_mul_of_nonneg_right
      (show (xs.length:ℝ) ≤ 152 by exact_mod_cast hl) (Nat.cast_nonneg _))
    have hz : 0 ≤ near L S xs := sum_nonneg fun _ _ => le_max_left _ _
    have hn : 0 ≤ marks L xs r := by unfold marks; positivity
    linarith

theorem near_witness (L : Layout q (2*q) 2) (xs ys : PairRows q) (S : Test (2*q))
    (h : ¬twinFringe L xs ys S) :
    320*density S*q ≤ near L S xs + near L S ys := by
  unfold twinFringe at h
  push Not at h
  obtain ⟨r,s,_,hbad⟩ := h
  have hc := card_density S
  push_cast at hc
  linarith [near_le L S xs r, near_le L S ys s]

theorem near_moment (L : Layout q (2*q) 2) (S : Test (2*q)) (n : ℕ)
    (hp : 0 < density S) (hs : density S ≤ 0.002) :
    sample n (fun xs => exp (tilt (density S)*near L S xs)) ≤ exp ((density S/0.0066)^2) ^ q := by
  have ht : 0 ≤ tilt (density S) := by linarith [tilt_lower hp hs]
  unfold near
  simp_rw [mul_sum,Real.exp_sum]
  change sample n (fun xs =>
    ∏ i, excess (tilt (density S)) (304*0.0066) (peak S 0.0066 (word L (xs.drop 152) i))) ≤ _
  rw [sample.drop n 152 (fun xs =>
    ∏ i, excess (tilt (density S)) (304*0.0066) (peak S 0.0066 (word L xs i)))]
  apply (product_const L S 0.0066 _ (Good.excess_good ht (304*0.0066))).trans
  apply pow_le_pow_left₀ (Walk.nonneg (prob S) (fun _ => (exp_pos _).le)) _ q
  exact small_mgf hp hs _

theorem fringe_fixed2 (L : Layout q (2*q) 2) (S : Test (2*q)) (hv : 0 < S.card)
    (m n : ℕ) :
    risk m n (fun xs ys => bad (twinFringe L xs ys S)) ≤
      exp (-(q:ℝ)*(charge (density S)+loss (density S))) := by
  have hp : 0 < density S := by
    have hq : 0 < 2*q := hv.trans_le (card_bound S)
    unfold density
    positivity
  by_cases hd : 0.75 ≤ density S
  · unfold risk
    apply sample.le
    intro xs _
    apply sample.le
    intro ys _
    have hz : bad (twinFringe L xs ys S) = 0 := by
      simp [bad,dense_twin L xs ys S hd]
    change bad (twinFringe L xs ys S) ≤ _
    rw [hz]
    exact (exp_pos _).le
  have hu : density S ≤ 0.75 := le_of_not_ge hd
  by_cases hs : density S ≤ 0.002
  · have ht : 0 ≤ tilt (density S) := by linarith [tilt_lower hp hs]
    refine joint_markov (near L S) (near L S) (D := 320*density S) ht
      (fun xs ys _ _ => near_witness L xs ys S)
      (near_moment L S m hp hs) (near_moment L S n hp hs) ?_
    rw [loss,if_pos hs]
    linarith [small_gap hp hs]
  · have hl : 0.002 ≤ density S := le_of_not_ge hs
    refine joint_markov (far L S) (far L S) (D := big (density S)) (by norm_num : (0:ℝ) ≤ 0.25)
      (fun xs ys _ _ => far_witness L xs ys S hl hu)
      (far_moment L S m hl hu) (far_moment L S n hl hu) ?_
    rw [loss,if_neg hs]
    linarith

theorem size_fringe2 (L : Layout q (2*q) 2) (hq : 35 ≤ q) (m n v : ℕ)
    (hv : 1 ≤ v) :
    (∑ S ∈ (univ : Test (2*q)).powersetCard v,
      risk m n (fun xs ys => bad (twinFringe L xs ys S))) ≤ exp (-1.68 - 0.4*v) := by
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
  simpa only [hd] using fringe_fixed2 L S (by omega) m n

theorem fringe_fail2 (L : Layout q (2*q) 2) (hq : 35 ≤ q) (m n : ℕ) :
    risk m n (fun xs ys => bad (twinSparse L xs ys)) ≤ exp (-1.68) / (exp 0.4-1) := by
  let sets (v : ℕ) := (univ : Test (2*q)).powersetCard v
  let J := Icc 1 (2*q)
  have hu (xs ys : PairRows q) (_ : xs.length = m) (_ : ys.length = n) :
      bad (twinSparse L xs ys) ≤ ∑ v ∈ J, ∑ S ∈ sets v, bad (twinFringe L xs ys S) := by
    have eq : twinSparse L xs ys ↔ ∀ v ∈ J, ∀ S ∈ sets v, twinFringe L xs ys S := by
      constructor
      · exact fun h _ _ _ _ => h _
      · intro h S
        rcases S.eq_empty_or_nonempty with hS|hS
        · rw [hS]; exact zero_twin L xs ys
        exact h _ (mem_Icc.mpr ⟨card_pos.mpr hS, card_bound S⟩) S
          (mem_powersetCard.mpr ⟨subset_univ _,rfl⟩)
    rw [eq]
    exact (bad_union J (fun v => ∀ S ∈ sets v, twinFringe L xs ys S)).trans
      (sum_le_sum fun v _ => bad_union (sets v) (twinFringe L xs ys))
  apply (risk_mono hu).trans
  rw [risk_sum m n J (fun v xs ys => ∑ S ∈ sets v, bad (twinFringe L xs ys S))]
  apply le_trans _ (geometric (2*q))
  refine sum_le_sum fun v hv => ?_
  rw [risk_sum m n (sets v) (fun S xs ys => bad (twinFringe L xs ys S))]
  exact size_fringe2 L hq m n v (mem_Icc.mp hv).1

theorem risk_reverse (m n : ℕ) (f : PairRows q → PairRows q → ℝ) :
    risk m n (fun xs ys => f xs.reverse ys.reverse) = risk m n f := by
  unfold risk
  simp_rw [sample.reverse n]
  exact sample.reverse m (fun xs => sample n (f xs))

/-- A single pair of shuffles for every threshold and every prefix vector.
The empty matrix is allowed on either side. -/
theorem fixed_twin (L : Layout q (2*q) 2) (hq : 35 ≤ q) (hs : m+n ≤ 2^17) :
    ∃ xs ys : PairRows q, xs.length = m+m ∧ ys.length = n+n ∧ twinWorks L xs ys := by
  have h : risk (m+m) (n+n) (fun xs ys =>
      bad (twinSparse L xs ys) + bad (twinSparse L.flip xs.reverse ys.reverse) +
        bad (twinWide L xs ys)) < 1 := by
    rw [risk_add,risk_add,risk_reverse _ _ (fun xs ys => bad (twinSparse L.flip xs ys))]
    apply lt_of_le_of_lt
      (add_le_add (add_le_add (fringe_fail2 L hq _ _) (fringe_fail2 L.flip hq _ _))
        (twin_bulk_fail L hq hs))
    have hB : exp (-2.45) ≤ (11:ℝ)⁻¹ := by
      rw [exp_neg]
      simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<11) boundEleven
    linarith [Numeric.union, exp_pos (-3.15)]
  obtain ⟨xs,hx,he⟩ := sample.exists_lt h
  obtain ⟨ys,hy,he'⟩ := sample.exists_lt he
  have h₁ := bad_nonneg (twinSparse L xs ys)
  have h₂ := bad_nonneg (twinSparse L.flip xs.reverse ys.reverse)
  have h₃ := bad_nonneg (twinWide L xs ys)
  exact ⟨xs,ys,hx,hy,of_bad (by linarith),of_bad (by linarith),of_bad (by linarith)⟩

theorem fixed_start (hq : 0 < q) :
    ∃ xs : List (Row q), xs.length = 2^25 ∧ Wide (plain q) 4200 xs := by
  have hq' : (0:ℝ) < q := by positivity
  have h : sample (2^24+2^24) (fun xs => bad (Wide (plain q) 4200 xs)) ≤ exp (-0.01*q) := by
    apply bulk_fail _ hq _ (by norm_num : (0:ℝ) ≤ 0.0009)
    unfold bulkFactor
    norm_num at *
    have h' : 2*(4*exp (2^25*0.0009^2/16)-2) ≤ exp (4200*0.0009-0.01) := by
      linarith [boundRootHi,boundRootLo]
    norm_num at h'
    exact h'
  obtain ⟨xs,hx,he⟩ := sample.exists_lt (h.trans_lt (exp_lt_one_iff.mpr (by linarith)))
  exact ⟨xs,hx,of_bad he⟩

end
end AKS701.Shuffle
