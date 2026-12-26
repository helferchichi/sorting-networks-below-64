import AKS701.Progress

/-!
# Exact mixed-width downward sort

The 22-by-1024 downward sorter gives 133 and 318 as the directional
delays. The tree bound is converted to every positive size here. The
finite column calculation is used only below the tree's starting size.
-/
namespace AKS701
open SortingDepth Filter
universe u

theorem layers_power_584 (d : ℕ) (hd : 10 ≤ d) :
    ∃ K : List (List (Comparator (8^d))), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧ K.length + 2681 ≤ 584*d := by
  obtain ⟨S,hs,hD⟩ := Tree.power_mixed d hd
  obtain ⟨K,hk,hp,he⟩ := Layers.disjoint_sorter.{u} hs
  exact ⟨K,hp,he,by rwa [hk]⟩

theorem asymptotic_584 {n : ℕ} (hn : 2^27 < n) :
    Achieved n (584/3 * Real.logb 2 n - 2097) := by
  have hx := lift_powers (k := 3) (a := 584) (c := 2681) (d₀ := 9) (b := 8)
    (by decide) (by decide) (by decide) Tree.power_mixed (n := n) hn
  refine hx.weaken (le_of_eq ?_)
  push_cast
  ring

set_option maxRecDepth 8192 in
theorem offset_584 (n : ℕ) (hn : 2285 ≤ n) :
    Achieved n (584/3 * Real.logb 2 n - 2097) := by
  by_cases h : 2^27 < n
  · exact asymptotic_584 h
  refine ⟨column n,column_sorts n,?_⟩
  by_cases hs : n ≤ 2^12
  · have hc : (column n).depth ≤ 75 := column_bound (b := 12) hs
    have hp : ((column n).depth:ℝ) ≤ 75 := by exact_mod_cast hc
    have hx := log_lower_power (k := 212) (r := 19) (by decide +kernel) hn
    norm_num at hx
    linarith
  let b := Nat.clog 2 n
  have h1 : 12 < b :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (lt_of_not_ge hs)
  have h2 : b ≤ 27 := Nat.clog_le_of_le_pow (not_lt.mp h)
  have hd : (column n).depth ≤ A b := column_depth_le_budget n
  rw [A_eq] at hd
  have hq : b*(b+1) + 13*27 ≤ 41*b := by nlinarith
  have hr : 3*((column n).depth + 2097) ≤ 584*(b-1) := by omega
  have hw : 3*(((column n).depth:ℝ)+2097) ≤ 584*((b-1:ℕ):ℝ) := by exact_mod_cast hr
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one] at hw
  have hh := log_lower (k := 1) (by decide : 1 < 2) (by decide) (show 1 < n by omega)
  norm_num at hh
  unfold b at hw
  linarith

theorem achieved_584 (n : ℕ) (hn : 0 < n) :
    Achieved n (584/3 * Real.logb 2 n) := by
  by_cases h : 2285 ≤ n
  · exact (offset_584 n h).weaken (by linarith)
  refine ⟨column n,column_sorts n,?_⟩
  have ha := column_99 n hn (by omega)
  have hl : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  linarith

theorem minimum_584 (n : ℕ) (hn : 0 < n) :
    (minimum n : ℝ) ≤ 584/3 * Real.logb 2 n := (achieved_584 n hn).minimum

theorem minimum_offset_584 (n : ℕ) (hn : 2285 ≤ n) :
    (minimum n : ℝ) ≤ 584/3 * Real.logb 2 n - 2097 := (offset_584 n hn).minimum

noncomputable def certificate_584 : UpperBoundCertificate (584/3) (-2097) where
  threshold := 2285
  network n hn := by
    rw [← sub_eq_add_neg]
    exact offset_584 n hn

theorem limsup_584 :
    limsup (fun n : ℕ => (minimum n : ℝ) / Real.logb 2 n) atTop ≤ 584/3 :=
  certificate_584.limsup_bound

/-- Every comparator is an oriented pair of different wires, no two
pairs within a layer meet, and execution preserves the input multiset. -/
theorem verified_584 (n : ℕ) (hn : 0 < n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (584 : ℝ) / 3 * Real.logb 2 n ∧
      (∀ layer ∈ L, (∀ p ∈ layer, p.1 < p.2) ∧
        layer.Pairwise fun p q =>
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∀ (α : Type u) [LinearOrder α] (v : Fin n → α),
        let y := L.flatten.foldl (fun x p k =>
          if k = p.1 then min (x p.1) (x p.2)
          else if k = p.2 then max (x p.1) (x p.2)
          else x k) v
        (∀ i j, i ≤ j → y i ≤ y j) ∧
          ∃ π : Equiv.Perm (Fin n), ∀ i, y i = v (π i) := by
  exact (achieved_584 n hn).wires

end AKS701
