import AKS701.Frontier

/-!
# Finite-width examples and two earlier starting points

This supplement checks the README's numerical examples and extends two
existing inequalities down from 1,000 inputs. It is not an assumption of
the asymptotic proof.
-/
namespace AKS701
open SortingDepth
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 52000

/-- The budget is d layers, not necessarily the optimum. The ratio d / log₂ n
rounded up to hundredths is r / 100. Only the budget has a lower inequality. -/
def ColumnRow (n b d r : ℕ) : Prop :=
  Nat.clog 2 n = b ∧ A b = d ∧ minimum n ≤ d ∧
  ((r : ℝ) - 1) / 100 * Real.logb 2 n < d ∧
  (d : ℝ) ≤ (r : ℝ) / 100 * Real.logb 2 n

private theorem check_column_row {n b d r : ℕ}
    (h : 2^(b-1) < n ∧ n ≤ 2^b ∧ A b = d ∧
      1 ≤ r ∧ n^(r-1) < 2^(100*d) ∧ 2^(100*d) ≤ n^r) :
    ColumnRow n b d r := by
  obtain ⟨hl,hu,hd,hr,hlo,hhi⟩ := h
  have hn : 0 < n := lt_trans (by positivity) hl
  have hb₁ : b-1 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hl
  have hb₂ : Nat.clog 2 n ≤ b := Nat.clog_le_of_le_pow hu
  have hp := ((minimum_le _ (column_sorts n)).trans (column_bound hu)).trans hd.le
  have hx := Counting.log_upper_power hn le_rfl hlo
  have hy := log_lower_power hhi (le_refl n)
  rw [Nat.cast_sub hr] at hx
  push_cast at hx hy
  exact ⟨by omega, hd, hp, by linarith only [hx], by linarith only [hy]⟩

/-- Each row is (inputs, ceiling of the binary logarithm, layers, hundredths). -/
theorem column_examples :
    ColumnRow       1000 10  53  532 ∧
    ColumnRow      10000 14 102  768 ∧
    ColumnRow    1000000 20 205 1029 ∧
    ColumnRow  134217728 27 372 1378 ∧
    ColumnRow  268435456 28 399 1425 ∧
    ColumnRow 1000000000 30 458 1532 ∧
    ColumnRow 4294967296 32 520 1625 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply check_column_row <;> decide +kernel

/-- Below 1,000 the column budget is at most 53, and 985^196 ≥ 2^(1896+53). -/
theorem offset_196_from_985 (n : ℕ) (hn : 985 ≤ n) :
    Achieved n (196*Real.logb 2 n - 1896) := by
  by_cases h : 1000 ≤ n
  · exact offset_196_from_1000 n h
  refine ⟨column n,column_sorts n,?_⟩
  have hc : (column n).depth ≤ 53 := column_bound (b := 10) (by omega)
  have hp : ((column n).depth:ℝ) ≤ 53 := by exact_mod_cast hc
  have hx := log_lower_power (k := 1949) (r := 196) (by decide +kernel) hn
  norm_num at hx
  linarith

theorem minimum_196_from_985 (n : ℕ) (hn : 985 ≤ n) :
    (minimum n:ℝ) ≤ 196*Real.logb 2 n - 1896 := (offset_196_from_985 n hn).minimum

/-- Here 949^99 ≥ 2^(926+53). The upper cutoff from Frontier still applies. -/
theorem finite_99_from_949 (n : ℕ) (hn : 949 ≤ n) (hu : n ≤ 2^186) :
    Achieved n (99*Real.logb 2 n - 926) := by
  by_cases h : 1000 ≤ n
  · exact finite_99_926 n h hu
  refine ⟨column n,column_sorts n,?_⟩
  have hc : (column n).depth ≤ 53 := column_bound (b := 10) (by omega)
  have hp : ((column n).depth:ℝ) ≤ 53 := by exact_mod_cast hc
  have hx := log_lower_power (k := 979) (r := 99) (by decide +kernel) hn
  norm_num at hx
  linarith

theorem minimum_99_from_949 (n : ℕ) (hn : 949 ≤ n) (hu : n ≤ 2^186) :
    (minimum n:ℝ) ≤ 99*Real.logb 2 n - 926 := (finite_99_from_949 n hn hu).minimum

end AKS701

/-- info: 'AKS701.column_examples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.column_examples

/-- info: 'AKS701.offset_196_from_985' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.offset_196_from_985

/-- info: 'AKS701.minimum_196_from_985' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.minimum_196_from_985

/-- info: 'AKS701.finite_99_from_949' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.finite_99_from_949

/-- info: 'AKS701.minimum_99_from_949' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.minimum_99_from_949
