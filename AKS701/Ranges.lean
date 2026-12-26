import AKS701.Specification

/-!
# Two different strengthenings of the range

The offset theorem for 701/3 below has no upper restriction on n.
All the 99 theorems in this file have a finite upper restriction.
They do not establish an asymptotic coefficient of 99.
-/

namespace AKS701
open SortingDepth
universe u
variable {n b : ℕ}

theorem log_lower_power {k r a : ℕ} (hak : 2^k ≤ a^r) (han : a ≤ n) :
    (k : ℝ) ≤ r * Real.logb 2 n := by
  have h : (2:ℝ)^k ≤ (n:ℝ)^r := by
    exact_mod_cast hak.trans (Nat.pow_le_pow_left han r)
  have hw := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  rw [Real.logb_pow,Real.logb_pow] at hw
  norm_num at hw
  exact hw

private theorem short_offset_budget (hl : 8 ≤ b) (hu : b ≤ 27) :
    3 * (A b + 1491) ≤ 701 * (b-1) := by
  have hq : b*(b+1) + 8*27 ≤ 36*b := by nlinarith
  rw [A_eq]
  omega

/-- The original negative intercept, already from n = 91.
The short interval below 129 is handled by the exact inequality 2^13 ≤ 91^2. -/
theorem offset_from_91 (n : ℕ) (hn : 91 ≤ n) :
    Achieved n ((701:ℝ)/3 * Real.logb 2 n - 1491) := by
  by_cases h : 2^27 < n
  · exact offset_of_remaining remaining_proved h
  by_cases hs : n ≤ 2^7
  · refine ⟨column n, column_sorts n, ?_⟩
    have hc : (column n).depth ≤ 27 := column_bound (b := 7) hs
    have hp : ((column n).depth:ℝ) ≤ 27 := by exact_mod_cast hc
    have hx := log_lower_power (k := 13) (r := 2) (by decide) hn
    norm_num at hx
    linarith
  · have hl : 8 ≤ Nat.clog 2 n :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (lt_of_not_ge hs)
    exact col_log (c := 1491) (by omega)
      (short_offset_budget hl (Nat.clog_le_of_le_pow (not_lt.mp h)))

theorem minimum_offset_from_91 (n : ℕ) (hn : 91 ≤ n) :
    (minimum n : ℝ) ≤ 701/3 * Real.logb 2 n - 1491 :=
  (offset_from_91 n hn).minimum

noncomputable def certificate_from_91 : UpperBoundCertificate (701/3) (-1491) where
  threshold := 91
  network n hn := by
    rw [← sub_eq_add_neg]
    exact offset_from_91 n hn

private theorem col99 {a : ℕ} (hn : 1 < n)
    (hc : A (Nat.clog 2 n) + a ≤ 99 * (Nat.clog 2 n - 1)) :
    ((column n).depth:ℝ) ≤ 99 * Real.logb 2 n - a := by
  have h0 := Nat.clog_pos (by decide : 1 < 2) hn
  have hd := (Nat.add_le_add_right (column_depth_le_budget n) a).trans hc
  have h' : ((column n).depth:ℝ) + a ≤ 99 * ((Nat.clog 2 n - 1 : ℕ):ℝ) := by
    exact_mod_cast hd
  rw [Nat.cast_sub h0, Nat.cast_one] at h'
  have hl := log_lower (k := 1) (by decide : 1 < 2) (by decide) hn
  norm_num at hl
  linarith

private theorem budget99 (hl : 2 ≤ b) (hu : b ≤ 196) : A b ≤ 99*(b-1) := by
  have hq : b*(b+1) + 2*196 ≤ 199*b := by nlinarith
  rw [A_eq]
  omega

private theorem budget99_offset (hl : 11 ≤ b) (hu : b ≤ 186) :
    A b + 925 ≤ 99*(b-1) := by
  have hq : b*(b+1) + 11*186 ≤ 198*b := by nlinarith
  rw [A_eq]
  omega

/-- A concrete sorter, not the infinite tree. The range ends at 2^196. -/
theorem column_99 (n : ℕ) (hn : 0 < n) (hu : n ≤ 2^196) :
    ((column n).depth:ℝ) ≤ 99 * Real.logb 2 n := by
  by_cases h : n ≤ 2
  · interval_cases n
    · have hz : (column 1).depth ≤ 0 := column_bound (b := 0) (by decide)
      simp [Nat.eq_zero_of_le_zero hz, Real.logb]
    · have hz : (column 2).depth ≤ 1 := column_bound (b := 1) (by decide)
      norm_num
      exact (Nat.cast_le.mpr hz).trans (by norm_num)
  have hl : 2 ≤ Nat.clog 2 n :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (show 2^1 < n by omega)
  simpa using col99 (n := n) (a := 0) (by omega)
    (by simpa using budget99 hl (Nat.clog_le_of_le_pow hu))

/-- A stronger finite-range bound starting at one thousand. -/
theorem column_99_from_1000 (n : ℕ) (hn : 1000 ≤ n) (hu : n ≤ 2^186) :
    ((column n).depth:ℝ) ≤ 99 * Real.logb 2 n - 925 := by
  by_cases h : n ≤ 2^10
  · have hc : (column n).depth ≤ 53 := column_bound (b := 10) h
    have hp : ((column n).depth:ℝ) ≤ 53 := by exact_mod_cast hc
    have hx := log_lower_power (k := 99) (r := 10) (by decide +kernel) hn
    norm_num at hx
    linarith
  · have hl : 11 ≤ Nat.clog 2 n :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (lt_of_not_ge h)
    exact col99 (a := 925) (by omega) (budget99_offset hl (Nat.clog_le_of_le_pow hu))

theorem minimum_99 (n : ℕ) (hn : 0 < n) (hu : n ≤ 2^196) :
    (minimum n:ℝ) ≤ 99 * Real.logb 2 n :=
  Achieved.minimum ⟨column n, column_sorts _, column_99 n hn hu⟩

theorem minimum_99_from_1000 (n : ℕ) (hn : 1000 ≤ n) (hu : n ≤ 2^186) :
    (minimum n:ℝ) ≤ 99 * Real.logb 2 n - 925 :=
  Achieved.minimum ⟨column n, column_sorts _, column_99_from_1000 n hn hu⟩

theorem Achieved.layers {r : ℝ} (h : Achieved n r) :
    ∃ K : List (List (Comparator n)), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧ (K.length:ℝ) ≤ r := by
  obtain ⟨G,hs,hD⟩ := h
  obtain ⟨K,hk,hp,he⟩ := Layers.disjoint_sorter.{u} hs
  exact ⟨K,hp,he,by rwa [hk]⟩

theorem layers_offset_from_91 (n : ℕ) (hn : 91 ≤ n) :
    ∃ K : List (List (Comparator n)), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧
      (K.length:ℝ) ≤ 701/3 * Real.logb 2 n - 1491 :=
  (offset_from_91 n hn).layers

theorem layers_99 (n : ℕ) (hn : 0 < n) (hu : n ≤ 2^196) :
    ∃ K : List (List (Comparator n)), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧ (K.length:ℝ) ≤ 99 * Real.logb 2 n :=
  Achieved.layers ⟨column n, column_sorts _, column_99 n hn hu⟩

theorem layers_99_from_1000 (n : ℕ) (hn : 1000 ≤ n) (hu : n ≤ 2^186) :
    ∃ K : List (List (Comparator n)), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧ (K.length:ℝ) ≤ 99 * Real.logb 2 n - 925 :=
  Achieved.layers ⟨column n, column_sorts _, column_99_from_1000 n hn hu⟩

end AKS701
