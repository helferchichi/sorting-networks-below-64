import AKS701.Ranges

/-!
# Reuniting the extreme pieces of every output column

The joined-packet bound of 691/3 is retained as a corollary. The
upgraded proof now uses separate shuffles and charges delays 135 and
318, with an additional reduction near the meeting. The main result
is verified_196. The coefficient is valid without an upper cutoff.
-/
namespace AKS701
open SortingDepth Filter
universe u

theorem power_691 (d : ℕ) (hd : 10 ≤ d) :
    ∃ S : ComparatorNetwork (8^d), ComparatorNetwork.Sorts.{u} S ∧
      S.depth + 2186 ≤ 691*d := by
  obtain ⟨S,hs,hD⟩ := Tree.power_joined d hd
  exact ⟨S,zero_one_principle _ (hs Bool),hD⟩

private theorem first_691 {n a : ℕ} (hs : n ≤ 2^7)
    (hl : (3:ℝ)*(27+a) ≤ 691 * Real.logb 2 n) :
    Achieved n ((691:ℝ)/3 * Real.logb 2 n - a) := by
  refine ⟨column n, column_sorts n, ?_⟩
  have hc : (column n).depth ≤ 27 := column_bound (b := 7) hs
  have hp : ((column n).depth:ℝ) ≤ 27 := by exact_mod_cast hc
  linarith

private theorem middle_691 {n : ℕ} (hl : 2^7 < n) (hu : n ≤ 2^27) :
    Achieved n (691/3 * Real.logb 2 n - 1495) := by
  refine ⟨column n, column_sorts n, ?_⟩
  let b := Nat.clog 2 n
  have hb : 8 ≤ b := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hl
  have hs : b ≤ 27 := Nat.clog_le_of_le_pow hu
  have hd : (column n).depth ≤ A b := column_depth_le_budget n
  have hq : b*(b+1) + 8*27 ≤ 36*b := by nlinarith
  rw [A_eq] at hd
  have hr : 3*((column n).depth + 1495) ≤ 691*(b-1) := by omega
  have hw : 3*(((column n).depth:ℝ)+1495) ≤ 691*((b-1:ℕ):ℝ) := by exact_mod_cast hr
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one] at hw
  have hh := log_lower (k := 1) (by decide : 1 < 2) (by decide) (show 1 < n by omega)
  norm_num at hh
  unfold b at hw
  linarith

/-- The infinite tree needs no finite table above 2^27. -/
theorem offset_691 (n : ℕ) (hn : 98 ≤ n) :
    Achieved n (691/3 * Real.logb 2 n - 1495) := by
  by_cases h : 2^27 < n
  · have hx := lift_powers (k := 3) (a := 691) (c := 2186) (d₀ := 9) (b := 8)
      (by decide) (by decide) (by decide) Tree.power_joined (n := n) h
    refine hx.weaken ?_
    norm_num
    linarith
  by_cases hs : n ≤ 2^7
  · have hx := log_lower_power (k := 119) (r := 18) (by decide +kernel) hn
    norm_num at hx
    simpa using first_691 (a := 1495) hs (by norm_num; linarith)
  · exact middle_691 (lt_of_not_ge hs) (not_lt.mp h)

theorem offset_691_from_97 (n : ℕ) (hn : 97 ≤ n) :
    Achieved n (691/3 * Real.logb 2 n - 1491) := by
  by_cases hs : n ≤ 2^7
  · have hx := log_lower_power (k := 145) (r := 22) (by decide +kernel) hn
    norm_num at hx
    simpa using first_691 (a := 1491) hs (by norm_num; linarith)
  · exact (offset_691 n (by omega)).weaken (by linarith)

theorem achieved_691 (n : ℕ) (hn : 0 < n) :
    Achieved n (691/3 * Real.logb 2 n) := by
  by_cases h : 98 ≤ n
  · exact (offset_691 n h).weaken (by linarith)
  · refine ⟨column n,column_sorts n,?_⟩
    have ha := column_99 n hn (by omega)
    have hl : 0 ≤ Real.logb 2 n :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    linarith

theorem network_691 (n : ℕ) (hn : 0 < n) :
    ∃ S : ComparatorNetwork n, ComparatorNetwork.Sorts.{u} S ∧
      (S.depth:ℝ) ≤ 691/3 * Real.logb 2 n := by
  obtain ⟨S,hs,hD⟩ := achieved_691 n hn
  exact ⟨S,zero_one_principle _ (hs Bool),hD⟩

theorem minimum_691 (n : ℕ) (hn : 0 < n) :
    (minimum n : ℝ) ≤ 691/3 * Real.logb 2 n := (achieved_691 n hn).minimum

theorem minimum_offset_691 (n : ℕ) (hn : 98 ≤ n) :
    (minimum n : ℝ) ≤ 691/3 * Real.logb 2 n - 1495 := (offset_691 n hn).minimum

theorem minimum_offset_691_from_97 (n : ℕ) (hn : 97 ≤ n) :
    (minimum n : ℝ) ≤ 691/3 * Real.logb 2 n - 1491 := (offset_691_from_97 n hn).minimum

noncomputable def certificate_691 : UpperBoundCertificate (691/3) (-1495) where
  threshold := 98
  network n hn := by
    rw [← sub_eq_add_neg]
    exact offset_691 n hn

theorem limsup_691 :
    limsup (fun n : ℕ => (minimum n : ℝ) / Real.logb 2 n) atTop ≤ 691/3 :=
  certificate_691.limsup_bound

theorem layers_691 (n : ℕ) (hn : 0 < n) :
    ∃ K : List (List (Comparator n)), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧
      (K.length:ℝ) ≤ 691/3 * Real.logb 2 n :=
  (achieved_691 n hn).layers

theorem layers_offset_691 (n : ℕ) (hn : 98 ≤ n) :
    ∃ K : List (List (Comparator n)), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧
      (K.length:ℝ) ≤ 691/3 * Real.logb 2 n - 1495 :=
  (offset_691 n hn).layers

/-- A fixed list of disjoint layers, with execution expressed by min and
max on wire indices. No comparator or sorting predicate is left opaque. -/
theorem verified_691 (n : ℕ) (hn : 0 < n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (691 : ℝ) / 3 * Real.logb 2 n ∧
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
  exact (achieved_691 n hn).wires

theorem layers_power_691 (d : ℕ) (hd : 10 ≤ d) :
    ∃ K : List (List (Comparator (8^d))), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧ K.length + 2186 ≤ 691*d := by
  obtain ⟨G,hs,hD⟩ := Tree.power_joined d hd
  obtain ⟨K,hk,hp,he⟩ := Layers.disjoint_sorter.{u} hs
  exact ⟨K,hp,he,by rwa [hk]⟩

/-! ## Separate shuffles: power, threshold and all-size bounds -/

theorem power_196 (d : ℕ) (hd : 10 ≤ d) :
    ∃ S : ComparatorNetwork (8^d), ComparatorNetwork.Sorts.{u} S ∧
      S.depth + 2711 ≤ 588*d := by
  obtain ⟨S,hs,hD⟩ := Tree.power_twin d hd
  exact ⟨S,zero_one_principle _ (hs Bool),hD⟩

theorem layers_power_196 (d : ℕ) (hd : 10 ≤ d) :
    ∃ K : List (List (Comparator (8^d))), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧ K.length + 2711 ≤ 588*d := by
  obtain ⟨G,hs,hD⟩ := Tree.power_twin d hd
  obtain ⟨K,hk,hp,he⟩ := Layers.disjoint_sorter.{u} hs
  exact ⟨K,hp,he,by rwa [hk]⟩

theorem asymptotic_196 {n : ℕ} (hn : 2^27 < n) :
    Achieved n (196 * Real.logb 2 n - 2123) := by
  have hx := lift_powers (k := 3) (a := 588) (c := 2711) (d₀ := 9) (b := 8)
    (by decide) (by decide) (by decide) Tree.power_twin (n := n) hn
  refine hx.weaken (le_of_eq ?_)
  push_cast
  ring

private theorem middle_196 {n a : ℕ} (hn : 1 < n) (hu : n ≤ 2^27)
    (hl : (2^8 < n ∧ a ≤ 1491) ∨ (2^10 < n ∧ a ≤ 1896) ∨ (2^12 < n ∧ a ≤ 2123)) :
    Achieved n (196 * Real.logb 2 n - a) := by
  refine ⟨column n,column_sorts n,?_⟩
  let b := Nat.clog 2 n
  have hb (k : ℕ) (h : 2^k < n) : k < b :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr h
  have hs : b ≤ 27 := Nat.clog_le_of_le_pow hu
  have hd : (column n).depth ≤ A b := column_depth_le_budget n
  have he : 1 ≤ b := Nat.clog_pos (by decide : 1 < 2) hn
  rw [A_eq] at hd
  have hr : (column n).depth + a ≤ 196*(b-1) := by
    rcases hl with ⟨h,ha⟩|⟨h,ha⟩|⟨h,ha⟩
    · have := hb 8 h
      have hq : b*(b+1) + 9*27 ≤ 37*b := by nlinarith
      omega
    · have := hb 10 h
      have hq : b*(b+1) + 11*27 ≤ 39*b := by nlinarith
      omega
    · have := hb 12 h
      have hq : b*(b+1) + 13*27 ≤ 41*b := by nlinarith
      omega
  have hw : ((column n).depth:ℝ)+a ≤ 196*((b-1:ℕ):ℝ) := by exact_mod_cast hr
  rw [Nat.cast_sub he,Nat.cast_one] at hw
  have hh := log_lower (k := 1) (by decide : 1 < 2) (by decide) hn
  norm_num at hh
  unfold b at hw
  linarith

/-- The full intercept after restriction, starting far below 2^27. -/
theorem offset_196 (n : ℕ) (hn : 2376 ≤ n) :
    Achieved n (196 * Real.logb 2 n - 2123) := by
  by_cases h : 2^27 < n
  · exact asymptotic_196 h
  by_cases hs : n ≤ 2^12
  · refine ⟨column n, column_sorts n, ?_⟩
    have hc : (column n).depth ≤ 75 := column_bound (b := 12) hs
    have hp : ((column n).depth:ℝ) ≤ 75 := by exact_mod_cast hc
    have hx := log_lower_power (k := 157) (r := 14) (by decide +kernel) hn
    norm_num at hx
    linarith
  simpa using middle_196 (a := 2123) (n := n) (by omega) (by omega)
    (Or.inr (Or.inr ⟨by omega,le_rfl⟩))

/-- This intercept holds even immediately after the 1024-to-1025 jump. -/
theorem offset_196_from_1000 (n : ℕ) (hn : 1000 ≤ n) :
    Achieved n (196 * Real.logb 2 n - 1896) := by
  by_cases h : 2^27 < n
  · exact (asymptotic_196 h).weaken (by linarith)
  by_cases hs : n ≤ 2^10
  · refine ⟨column n, column_sorts n, ?_⟩
    have hc : (column n).depth ≤ 53 := column_bound (b := 10) hs
    have hp : ((column n).depth:ℝ) ≤ 53 := by exact_mod_cast hc
    have hx := log_lower_power (k := 279) (r := 28) (by decide +kernel) hn
    norm_num at hx
    linarith
  simpa using middle_196 (a := 1896) (n := n) (by omega) (by omega)
    (Or.inr (Or.inl ⟨by omega,le_rfl⟩))

/-- Keep the original additive saving, but decrease the coefficient. -/
theorem offset_196_from_220 (n : ℕ) (hn : 220 ≤ n) :
    Achieved n (196 * Real.logb 2 n - 1491) := by
  by_cases h : 2^27 < n
  · exact (asymptotic_196 h).weaken (by linarith)
  by_cases hs : n ≤ 2^8
  · refine ⟨column n, column_sorts n, ?_⟩
    have hc : (column n).depth ≤ 34 := column_bound (b := 8) hs
    have hp : ((column n).depth:ℝ) ≤ 34 := by exact_mod_cast hc
    have hx := log_lower_power (k := 249) (r := 32) (by decide +kernel) hn
    norm_num at hx
    linarith
  simpa using middle_196 (a := 1491) (n := n) (by omega) (by omega)
    (Or.inl ⟨by omega,le_rfl⟩)

theorem achieved_196 (n : ℕ) (hn : 0 < n) : Achieved n (196 * Real.logb 2 n) := by
  by_cases h : 220 ≤ n
  · exact (offset_196_from_220 n h).weaken (by linarith)
  · refine ⟨column n,column_sorts n,?_⟩
    have ha := column_99 n hn (by omega)
    have hl : 0 ≤ Real.logb 2 n :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    linarith

theorem network_196 (n : ℕ) (hn : 0 < n) :
    ∃ S : ComparatorNetwork n, ComparatorNetwork.Sorts.{u} S ∧
      (S.depth:ℝ) ≤ 196 * Real.logb 2 n := by
  obtain ⟨S,hs,hD⟩ := achieved_196 n hn
  exact ⟨S,zero_one_principle _ (hs Bool),hD⟩

theorem minimum_196 (n : ℕ) (hn : 0 < n) :
    (minimum n : ℝ) ≤ 196 * Real.logb 2 n := (achieved_196 n hn).minimum

theorem minimum_offset_196 (n : ℕ) (hn : 2376 ≤ n) :
    (minimum n : ℝ) ≤ 196 * Real.logb 2 n - 2123 := (offset_196 n hn).minimum

theorem minimum_offset_196_from_1000 (n : ℕ) (hn : 1000 ≤ n) :
    (minimum n : ℝ) ≤ 196 * Real.logb 2 n - 1896 := (offset_196_from_1000 n hn).minimum

theorem minimum_offset_196_from_220 (n : ℕ) (hn : 220 ≤ n) :
    (minimum n : ℝ) ≤ 196 * Real.logb 2 n - 1491 := (offset_196_from_220 n hn).minimum

noncomputable def certificate_196 : UpperBoundCertificate 196 (-2123) where
  threshold := 2376
  network n hn := by
    rw [← sub_eq_add_neg]
    exact offset_196 n hn

theorem limsup_196 :
    limsup (fun n : ℕ => (minimum n : ℝ) / Real.logb 2 n) atTop ≤ 196 :=
  certificate_196.limsup_bound

theorem layers_196 (n : ℕ) (hn : 0 < n) :
    ∃ K : List (List (Comparator n)), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧
      (K.length:ℝ) ≤ 196 * Real.logb 2 n :=
  (achieved_196 n hn).layers

theorem layers_offset_196 (n : ℕ) (hn : 2376 ≤ n) :
    ∃ K : List (List (Comparator n)), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧
      (K.length:ℝ) ≤ 196 * Real.logb 2 n - 2123 :=
  (offset_196 n hn).layers

theorem layers_offset_196_from_1000 (n : ℕ) (hn : 1000 ≤ n) :
    ∃ K : List (List (Comparator n)), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧
      (K.length:ℝ) ≤ 196 * Real.logb 2 n - 1896 :=
  (offset_196_from_1000 n hn).layers

theorem layers_offset_196_from_220 (n : ℕ) (hn : 220 ≤ n) :
    ∃ K : List (List (Comparator n)), (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ ∧
      (K.length:ℝ) ≤ 196 * Real.logb 2 n - 1491 :=
  (offset_196_from_220 n hn).layers

/-- A fixed list of disjoint layers, with execution expressed by min and
max on wire indices. No comparator or sorting predicate is left opaque. -/
theorem verified_196 (n : ℕ) (hn : 0 < n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (196 : ℝ) * Real.logb 2 n ∧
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
  exact (achieved_196 n hn).wires

end AKS701
