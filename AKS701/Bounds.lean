import AKS701.Column
import AKS.Bounds.Certificate
import Mathlib.Tactic

/-!
# From power bounds to arbitrary n

The endpoint reduction takes a family of power witnesses as an explicit
argument. `AKS701.remaining_proved` supplies it using `Tree.power` from Finish.
-/
namespace AKS701
open SortingDepth Filter
set_option exponentiation.threshold 512

def Achieved (n : ℕ) (r : ℝ) : Prop :=
  ∃ S : ComparatorNetwork n, ComparatorNetwork.Sorts.{0} S ∧ (S.depth : ℝ) ≤ r

variable {n : ℕ} {r s : ℝ}

theorem Achieved.minimum (h : Achieved n r) : (SortingDepth.minimum n : ℝ) ≤ r := by
  obtain ⟨S,hs,hd⟩ := h
  exact (Nat.cast_le.mpr (minimum_le S hs)).trans hd

theorem Achieved.weaken (h : Achieved n r) (hle : r ≤ s) : Achieved n s := by
  obtain ⟨S,hs,hd⟩ := h
  exact ⟨S,hs,hd.trans hle⟩

theorem log_lower {b k : ℕ} (hb : 1 < b) (he : b = 2^k) (hn : 1 < n) :
    (k : ℝ) * ((Nat.clog b n : ℝ) - 1) < Real.logb 2 n := by
  have hd := Nat.clog_pos hb hn
  let d := Nat.clog b n
  have hlt : b^(d-1) < n := Nat.pow_pred_clog_lt_self hb hn
  have h : (2:ℝ)^(k*(d-1)) < n := by
    have h' : 2^(k*(d-1)) < n := by rw [pow_mul, ← he]; exact hlt
    exact_mod_cast h'
  have hh := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity) h
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num), Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ d from hd), Nat.cast_one] at hh
  exact hh

/-- The same restriction argument is used for both tree sizes.
At exponent d, the depth is at most a*d-c, with c charged before rounding. -/
theorem lift_powers {b k a c d₀ : ℕ} (hb : 1 < b) (he : b = 2^k)
    (hk : 0 < k) (h : ∀ d, d₀ < d → ∃ S : ComparatorNetwork (b^d),
        ComparatorNetwork.Sorts.{0} S ∧ S.depth + c ≤ a*d)
    (hn : b^d₀ < n) :
    Achieved n ((a:ℝ)/k * Real.logb 2 n + a - c) := by
  have hn1 : 1 < n := lt_of_le_of_lt (Nat.one_le_pow _ _ (by omega)) hn
  let d := Nat.clog b n
  have hd : d₀ < d := lt_of_not_ge fun h' => hn.not_ge ((Nat.clog_le_iff_le_pow hb).mp h')
  have hle : n ≤ b^d := Nat.le_pow_clog hb n
  obtain ⟨S,hs,hD⟩ := h d hd
  let T := S.restrictWires n hle
  refine ⟨T, restrictWires_sorts _ _ _ (hs Bool), ?_⟩
  have hc : T.depth + c ≤ a*d := (Nat.add_le_add_right (restrictWires_depth_le _ _ _) _).trans hD
  have hr : (T.depth:ℝ) + c ≤ (a:ℝ)*d := by exact_mod_cast hc
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hg := mul_le_mul_of_nonneg_left (log_lower hb he hn1).le
    (show (0:ℝ) ≤ a/k by positivity)
  have hw : (a:ℝ)/k * ((k:ℝ) * ((d:ℝ)-1)) = a*((d:ℝ)-1) := by field_simp
  change (a:ℝ)/k * ((k:ℝ)*((d:ℝ)-1)) ≤ _ at hg
  rw [hw] at hg
  linarith

theorem finite_budget {b : ℕ} (hb : 2 ≤ b) (h : b ≤ 465) :
    3*A b ≤ 701*(b-1) := by
  rw [A_eq]
  have hquad : b*(b+1) + 930 ≤ 468*b := by nlinarith
  omega

set_option maxRecDepth 8000 in
theorem finite_budget_offset {b : ℕ} (hb : 28 ≤ b) (h : b ≤ 459) :
    3*(A b + 1491) ≤ 701*(b-1) := by
  rw [A_eq]
  have hquad : b*(b+1) + 28*459 ≤ 488*b := by nlinarith
  omega

theorem col_log {c : ℕ} (hn : 1 < n)
    (h : 3*(A (Nat.clog 2 n) + c) ≤ 701*(Nat.clog 2 n - 1)) :
    Achieved n (701/3 * Real.logb 2 n - c) := by
  refine ⟨column n,column_sorts n,?_⟩
  have h0 := Nat.clog_pos (by decide : 1 < 2) hn
  have hr : 3*((column n).depth + c) ≤ 701*(Nat.clog 2 n - 1) :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (column_depth_le_budget n) _)).trans h
  have hr' : 3*(((column n).depth:ℝ) + c) ≤ 701*(((Nat.clog 2 n - 1 : ℕ):ℝ)) :=
    by exact_mod_cast hr
  rw [Nat.cast_sub h0, Nat.cast_one] at hr'
  have hl := log_lower (k := 1) (by decide : 1 < 2) (by decide) hn
  norm_num at hl
  linarith

/-- Directly verified, without invoking any shuffle or tree. -/
theorem finite_network (hn : 0 < n) (hu : n ≤ 2^465) :
    Achieved n (701/3 * Real.logb 2 n) := by
  by_cases h : n ≤ 2
  · interval_cases n
    · refine ⟨column 1, column_sorts _, ?_⟩
      have hz : (column 1).depth ≤ 0 := column_bound (b := 0) (by decide)
      simp [Nat.eq_zero_of_le_zero hz, Real.logb]
    · refine ⟨column 2, column_sorts _, ?_⟩
      have hz : (column 2).depth ≤ 1 := column_bound (b := 1) (by decide)
      norm_num
      exact (Nat.cast_le.mpr hz).trans (by norm_num)
  · have hl : 2 ≤ Nat.clog 2 n := by
      by_contra! h'
      exact h ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (show Nat.clog 2 n ≤ 1 by omega))
    simpa using col_log (n := n) (c := 0) (by omega)
      (by simpa using finite_budget hl (Nat.clog_le_of_le_pow hu))

theorem finite_minimum (hn : 0 < n) (hu : n ≤ 2^465) :
    (minimum n : ℝ) ≤ 701/3 * Real.logb 2 n := (finite_network hn hu).minimum

theorem finite_offset (hn : 2^27 < n) (hu : n ≤ 2^459) :
    (minimum n : ℝ) ≤ 701/3 * Real.logb 2 n - 1491 := by
  have hl : 28 ≤ Nat.clog 2 n := by
    by_contra! h'
    exact hn.not_ge ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega))
  simpa using (col_log (n := n) (c := 1491) (by omega)
    (finite_budget_offset hl (Nat.clog_le_of_le_pow hu))).minimum

def PowerWitness (d : ℕ) : Prop :=
  ∃ S : ComparatorNetwork (8^d), ComparatorNetwork.Sorts.{0} S ∧ S.depth + 2192 ≤ 701*d

theorem finite_power {d : ℕ} (hl : 10 ≤ d) (hu : d ≤ 152) : PowerWitness d := by
  refine ⟨column _,column_sorts _,?_⟩
  have hm : 8^d ≤ 2^(3*d) := by rw [pow_mul]; norm_num
  have h := column_bound hm
  rw [A_eq] at h
  have hq : 3*d*(3*d+1) + 9*10*152 ≤ (9*(10+152)+3)*d := by nlinarith
  omega

/-- Infinite part of the reduction, discharged by `AKS701.remaining_proved`. -/
def Remaining := ∀ d, 153 ≤ d → PowerWitness d

theorem offset_of_remaining (h : Remaining) (hn : 2^27 < n) :
    Achieved n (701/3 * Real.logb 2 n - 1491) := by
  have hw (d : ℕ) (hd : 9 < d) : PowerWitness d := by
    by_cases hu : d ≤ 152
    · exact finite_power hd hu
    · exact h d (by omega)
  have hx := lift_powers (k := 3) (a := 701) (c := 2192) (d₀ := 9) (b := 8)
    (by decide) (by decide) (by decide) hw (n := n) hn
  refine hx.weaken ?_
  norm_num
  linarith

theorem all_of_remaining (h : Remaining) (hn : 0 < n) :
    (minimum n : ℝ) ≤ 701/3 * Real.logb 2 n := by
  by_cases hu : n ≤ 2^465
  · exact finite_minimum hn hu
  · exact (offset_of_remaining h (n := n) (by omega)).minimum.trans (by linarith)

noncomputable def candidateCertificate (h : Remaining) :
    UpperBoundCertificate (701/3) (-1491) where
  threshold := 2^27+1
  network n hn := by
    rw [← sub_eq_add_neg]
    exact offset_of_remaining h hn

theorem limsup_of_remaining (h : Remaining) :
    limsup (fun n : ℕ => (minimum n : ℝ) / Real.logb 2 n) atTop ≤ 701/3 :=
  (candidateCertificate h).limsup_bound

end AKS701
