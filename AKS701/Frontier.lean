import AKS701.Progress
import AKS701.Counting

/-! Explicit comparisons between finite guarantees and general lower bounds.
All the claims with 99 on the upper-bound side are finite-range results.
The two infinite endpoint families use 196 and 701/3 respectively. -/
namespace AKS701
open SortingDepth
variable {n b a : ℕ}
set_option maxHeartbeats 800000
set_option exponentiation.threshold 4096

private theorem use_budget (hn : 1 < n)
    (hc : A (Nat.clog 2 n) + a ≤ 99 * (Nat.clog 2 n - 1)) :
    Achieved n (99*Real.logb 2 n - a) := by
  refine ⟨column n,column_sorts n,?_⟩
  have hb := Nat.clog_pos (by decide : 1 < 2) hn
  have hd := (Nat.add_le_add_right (column_depth_le_budget n) a).trans hc
  have h : ((column n).depth:ℝ) + a ≤ 99*((Nat.clog 2 n - 1:ℕ):ℝ) := by exact_mod_cast hd
  rw [Nat.cast_sub hb,Nat.cast_one] at h
  have hx := log_lower (k := 1) (by decide : 1 < 2) (by decide) hn
  norm_num at hx
  linarith

private theorem budget926 (hl : 11 ≤ b) (hu : b ≤ 186) :
    A b + 926 ≤ 99 * (b-1) := by
  have hq : b*(b+1) + 11*186 ≤ 198*b := by nlinarith
  rw [A_eq]
  omega

/-- The integer saving 926 comes from the first input after 2^10. -/
theorem finite_99_926 (n : ℕ) (hn : 1000 ≤ n) (hu : n ≤ 2^186) :
    Achieved n (99*Real.logb 2 n - 926) := by
  by_cases h : n ≤ 2^10
  · refine ⟨column n,column_sorts n,?_⟩
    have hc : (column n).depth ≤ 53 := column_bound (b := 10) h
    have hp : ((column n).depth:ℝ) ≤ 53 := by exact_mod_cast hc
    have hx := log_lower_power (k := 279) (r := 28) (by decide +kernel) hn
    norm_num at hx
    linarith
  have hl : 11 ≤ Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (lt_of_not_ge h)
  simpa using use_budget (n := n) (a := 926) (by omega)
    (budget926 hl (Nat.clog_le_of_le_pow hu))

private theorem budget1491 (hl : 18 ≤ b) (hu : b ≤ 179) :
    A b + 1491 ≤ 99 * (b-1) := by
  have hq : b*(b+1) + 18*179 ≤ 198*b := by nlinarith
  rw [A_eq]
  omega

/-- Preserve the old intercept in a finite sub-100 theorem. -/
theorem finite_99_1491 (n : ℕ) (hn : 96998 ≤ n) (hu : n ≤ 2^179) :
    Achieved n (99*Real.logb 2 n - 1491) := by
  by_cases h : n ≤ 2^17
  · refine ⟨column n,column_sorts n,?_⟩
    have hc : (column n).depth ≤ 149 := column_bound (b := 17) h
    have hp : ((column n).depth:ℝ) ≤ 149 := by exact_mod_cast hc
    have hx := log_lower_power (k := 1640) (r := 99) (by decide +kernel) hn
    norm_num at hx
    linarith
  have hl : 18 ≤ Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (lt_of_not_ge h)
  simpa using use_budget (n := n) (a := 1491) (by omega)
    (budget1491 hl (Nat.clog_le_of_le_pow hu))

theorem minimum_99_926 (n : ℕ) (hn : 1000 ≤ n) (hu : n ≤ 2^186) :
    (minimum n:ℝ) ≤ 99*Real.logb 2 n - 926 := (finite_99_926 n hn hu).minimum

theorem minimum_99_1491 (n : ℕ) (hn : 96998 ≤ n) (hu : n ≤ 2^179) :
    (minimum n:ℝ) ≤ 99*Real.logb 2 n - 1491 := (finite_99_1491 n hn hu).minimum

universe u

theorem layers_99_926 (n : ℕ) (hn : 1000 ≤ n) (hu : n ≤ 2^186) :
    ∃ K : List (List (Comparator n)), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧ (K.length:ℝ) ≤ 99 * Real.logb 2 n - 926 :=
  (finite_99_926 n hn hu).layers

theorem layers_99_1491 (n : ℕ) (hn : 96998 ≤ n) (hu : n ≤ 2^179) :
    ∃ K : List (List (Comparator n)), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧ (K.length:ℝ) ≤ 99 * Real.logb 2 n - 1491 :=
  (finite_99_1491 n hn hu).layers

/-- For context, a much smaller coefficient already covers the old cutoff. -/
theorem minimum_15 (n : ℕ) (hn : 0 < n) (hu : n ≤ 2^28) :
    (minimum n:ℝ) ≤ 15*Real.logb 2 n := by
  apply Achieved.minimum
  refine ⟨column n,column_sorts n,?_⟩
  by_cases h : n ≤ 2
  · interval_cases n
    · have hz : (column 1).depth ≤ 0 := column_bound (b := 0) (by decide)
      simp [Nat.eq_zero_of_le_zero hz, Real.logb]
    · have hz : (column 2).depth ≤ 1 := column_bound (b := 1) (by decide)
      norm_num
      exact (Nat.cast_le.mpr hz).trans (by norm_num)
  let b := Nat.clog 2 n
  have hl : 2 ≤ b := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (show 2^1 < n by omega)
  have hh : b ≤ 28 := Nat.clog_le_of_le_pow hu
  have hq : b*(b+1) + 2*28 ≤ 31*b := by nlinarith
  have hd : (column n).depth ≤ A b := column_depth_le_budget n
  rw [A_eq] at hd
  have he : (column n).depth ≤ 15*(b-1) := by omega
  have hr : ((column n).depth:ℝ) ≤ 15*((b-1:ℕ):ℝ) := by exact_mod_cast he
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one] at hr
  have hx := log_lower (k := 1) (by decide : 1 < 2) (by decide) (show 1 < n by omega)
  norm_num at hx
  unfold b at hr
  linarith

theorem thousand_lower (hn : 1000 ≤ n) : 18 ≤ minimum n := by
  have hl := Counting.lower n (by omega)
  have hx := log_lower_power (k := 279) (r := 28) (by decide +kernel) hn
  norm_num at hx
  exact (show 17 < minimum n by exact_mod_cast (show (17:ℝ) < minimum n by linarith))

theorem thousand_depth : 18 ≤ minimum 1000 ∧ minimum 1000 ≤ 53 := by
  have hm : (column 1000).depth ≤ 53 := column_bound (b := 10) (by decide)
  exact ⟨thousand_lower le_rfl,(minimum_le _ (column_sorts 1000)).trans hm⟩

/-- Even for a completely different construction, the indicated integer
intercepts are upper limits if the estimate must include n = 1000. -/
theorem thousand_savings (a : ℕ) :
    ((minimum 1000:ℝ) ≤ 196*Real.logb 2 1000 - a → a ≤ 1935) ∧
    ((minimum 1000:ℝ) ≤ 99*Real.logb 2 1000 - a → a ≤ 968) := by
  have h : (18:ℝ) ≤ minimum 1000 := by exact_mod_cast thousand_depth.1
  have h₁ := Counting.log_upper_power (r := 196) (k := 1954)
    (by decide : 0 < (1000:ℕ)) le_rfl (by decide +kernel)
  have h₂ := Counting.log_upper_power (r := 99) (k := 987)
    (by decide : 0 < (1000:ℕ)) le_rfl (by decide +kernel)
  norm_num at h₁ h₂
  constructor
  · intro ha
    exact Nat.le_of_lt_succ (by exact_mod_cast (show (a:ℝ) < 1936 by linarith))
  · intro ha
    exact Nat.le_of_lt_succ (by exact_mod_cast (show (a:ℝ) < 969 by linarith))

end AKS701
