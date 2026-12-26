import AKS701.Discrepancy

/-! Sentinels and the reversed sparse test. The rows skipped at the right
end are determined solely by the unmarked shape. All sums after that
truncation are charged only for real marked entries. -/
namespace AKS701.Shuffle
open Finset
noncomputable section
variable {q w k m : ℕ} {L : Layout q w k} {xs : List (Row w)}

theorem mass_take_le (S : Test w) (l : List (Fin w)) (r : ℕ) :
    mass S (l.take r) ≤ mass S l := by
  have he := congrArg (mass S) (List.take_append_drop r l)
  rw [mass_append] at he
  linarith [mass_nonneg S (l.drop r)]

theorem truncated (L : Layout q w k) (xs : List (Row w)) (r : Heights q) (S : Test w)
    (m : ℕ) :
    count L xs r S ≤ m*(S.card:ℝ) + count L (xs.drop m) (fun i => r i-m*k) S := by
  by_cases hm : m ≤ xs.length
  · have he (i : Fin q) :
        mass S (selected L xs r i) ≤ mass S (word L (xs.take m) i) +
          mass S (selected L (xs.drop m) (fun i => r i-m*k) i) := by
      have hx : word L xs i = word L (xs.take m) i ++ word L (xs.drop m) i :=
        by rw [← word_append,List.take_append_drop]
      unfold selected
      rw [hx,List.take_append,mass_append,word_length,List.length_take,min_eq_left hm]
      exact add_le_add (mass_take_le _ _ _) le_rfl
    have h := sum_le_sum (s := univ) (fun i _ => he i)
    rw [sum_add_distrib,conservation,List.length_take,min_eq_left hm] at h
    exact h
  · have he : count L xs r S ≤ ∑ i, mass S (word L xs i) :=
      sum_le_sum fun _ _ => mass_take_le _ _ _
    rw [conservation] at he
    exact he.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (le_of_not_ge hm)) (Nat.cast_nonneg _))
      (sum_nonneg fun _ _ => mass_nonneg _ _))

theorem full_prefix (L : Layout q w k) (xs : List (Row w)) (r : Heights q) (S : Test w)
    (hm : m ≤ xs.length) (hr : ∀ i, m*k ≤ r i) :
    (m:ℝ)*S.card ≤ count L xs r S := by
  have he (i : Fin q) : mass S (word L (xs.take m) i) ≤ mass S (selected L xs r i) := by
    have hx : word L xs i = word L (xs.take m) i ++ word L (xs.drop m) i :=
      by rw [← word_append,List.take_append_drop]
    unfold selected
    rw [hx,List.take_append,mass_append,List.take_of_length_le (by
      simpa [min_eq_left hm] using hr i : (word L (xs.take m) i).length ≤ r i)]
    exact le_add_of_nonneg_right (mass_nonneg _ _)
  have h := sum_le_sum (s := univ) (fun i _ => he i)
  rw [conservation,List.length_take,min_eq_left hm] at h
  exact h

theorem short_prefix (L : Layout q w k) (xs : List (Row w)) (r : Heights q) (S : Test w)
    (hr : ∀ i, r i ≤ m*k) : count L xs r S ≤ (m:ℝ)*S.card := by
  have h := truncated L xs r S m
  have h0 : (fun i => r i-m*k) = fun _ => 0 := funext fun i => Nat.sub_eq_zero_of_le (hr i)
  rw [h0,show count L (xs.drop m) (fun _ => 0) S = 0 by simp [count,selected],add_zero] at h
  exact h

/-- Pick a complete-row lower bound using the least source-column height. -/
theorem floor_rows {r : Heights q} (hq : 0 < q) (hk : 0 < k)
    (hv : Balanced r) (h : ∀ i, r i ≤ m*k) :
    ∃ a ≤ m, ∀ i, a*k ≤ r i ∧ r i ≤ (a+1)*k := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ r ⟨⟨0,hq⟩,mem_univ _⟩
  refine ⟨r j / k, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hk
    rw [mul_comm (r j/k)]
    exact (Nat.mul_div_le _ _).trans (h j)
  intro i
  constructor
  · rw [mul_comm]
    exact (Nat.mul_div_le _ _).trans (hj i (mem_univ i))
  · have he := Nat.mod_add_div (r j) k
    have := Nat.mod_lt (r j) hk
    rw [Nat.succ_mul,mul_comm (r j/k)]
    have := hv i j
    omega

def Matches (L : Layout q w k) (xs : List (Row w)) (r : Heights q) (u : Heights w) :=
  ∀ S, count L xs r S = part u S

theorem output_rows {a : ℕ} {r : Heights q} {u : Heights w}
    (ha : a ≤ xs.length) (hr : ∀ i, a*k ≤ r i ∧ r i ≤ (a+1)*k)
    (hu : Matches L xs r u) :
    (∀ j, a ≤ u j ∧ u j ≤ a+1) ∧ Balanced u := by
  have he (j : Fin w) : a ≤ u j ∧ u j ≤ a+1 := by
    have hl := full_prefix L xs r {j} ha (fun i => (hr i).1)
    have hh := short_prefix L xs r {j} (fun i => (hr i).2)
    rw [hu] at hl hh
    simp only [part,sum_singleton,card_singleton,Nat.cast_one,mul_one] at hl hh
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hh⟩
  exact ⟨he,fun i j => by have := he i; have := he j; omega⟩

theorem uniform_floor {v : Heights w} (hv : Balanced v) (hb : m*w ≤ amount v) :
    ∀ j, m ≤ v j := by
  intro j
  by_contra! h
  have h' : amount v < ∑ _ : Fin w, m := by
    apply sum_lt_sum (fun i _ => by have := hv i j; omega)
    exact ⟨j,mem_univ _,h⟩
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at h'
  omega

theorem high_fringe {L : Layout q w 2} {r pad : Heights q} {u v : Heights w}
    (good : Sparse L.flip (xs.reverse.drop m))
    (hu : Matches L.flip xs.reverse (fun i => pad i+r i) u)
    (hj : (amount r:ℝ) ≤ 732*q) (hpad : ∀ i, pad i ≤ m*2)
    (hv : ∀ j, v j < u j → m+467 ≤ v j) :
    (misses u v:ℝ) ≤ 0.0049*amount r := by
  let tail (i : Fin q) := pad i+r i-m*2
  let S := excessSet u v
  have ht : marks L.flip (xs.reverse.drop m) tail ≤ amount r := by
    rw [marks,amount,Nat.cast_sum]
    apply sum_le_sum
    intro i _
    rw [selected,List.length_take]
    exact Nat.cast_le.mpr ((min_le_left _ _).trans (by unfold tail; have := hpad i; omega))
  have he := good S tail (ht.trans hj)
  have h := truncated L.flip xs.reverse (fun i => pad i+r i) S m
  rw [hu] at h
  have hc : ((m:ℝ)+467) * S.card ≤ part v S := by
    have hh := sum_le_sum (s := S) fun i hi => hv i (mem_filter.mp hi).2
    rw [sum_const,nsmul_eq_mul,mul_comm] at hh
    exact_mod_cast hh
  have hx : (misses u v:ℝ) + part v S = part u S := by exact_mod_cast excess_identity u v
  unfold tail at ht he
  linarith

end
end AKS701.Shuffle
