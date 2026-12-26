import AKS701.GroupedBounds
import AKS701.GroupedEnvelope
import AKS701.CompressionLimits

/-!
# Seven-ninths compression: public audit

The direct statements give physical layers without a minimum
operator. The joint table covers all fourteen rational pairs, the parameterized
bound with positive slack, and the earlier range table. Its proof can
choose a minimum witness since the separate results already give
networks. All thresholds are inclusive.
-/
namespace AKS701.Grouped
open SortingDepth
universe u
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {n : ℕ}

/-- Keep the old sparse exponent, scalar test and ordering price. Even a
perfect certificate for that test would miss the new price by over 0.428037.
This comparison makes no assertion about optimal sorting depth. -/
theorem old_test_gap {θ : ℝ} (hθ : 0 ≤ θ) (hu : θ < 1) (ht : Law.Limits.OldTest θ) :
    coefficient + 428037/1000000 < 17/4*cost θ + 6*b := by
  have hh : (65666752:ℝ)/1000000 < 17/4*cost θ + 6*b :=
    Law.Limits.old_price_floor hθ hu ht
  linarith only [hh,coefficient_interval.2.2]

/-- With the new factors, the same scalar test and the same ordering
price, changing θ alone saves strictly less than 0.015126. -/
theorem new_test_gap {θ : ℝ} (hθ : 0 ≤ θ) (hu : θ < 1) (ht : Law.CompressionTest θ) :
    coefficient - (38/9*cost θ + 6*b) < 15126/1000000 := by
  have hh : (65223589:ℝ)/1000000 < 38/9*cost θ + 6*b :=
    Law.Limits.new_price_floor hθ hu ht
  linarith only [hh,coefficient_interval.2.2]

/-- One fixed list of disjoint min/max layers, with a constant intercept. -/
theorem verified_affine_66 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ 66*Real.logb 2 n+73306363 ∧
      (∀ layer ∈ L, (∀ p ∈ layer, p.1 < p.2) ∧
        layer.Pairwise fun p q =>
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∀ (α : Type u) [LinearOrder α] (v : Fin n → α),
        let y := L.flatten.foldl (fun x p k =>
          if k = p.1 then min (x p.1) (x p.2)
          else if k = p.2 then max (x p.1) (x p.2)
          else x k) v
        (∀ i j, i ≤ j → y i ≤ y j) ∧
          ∃ π : Equiv.Perm (Fin n), ∀ i, y i = v (π i) :=
  Achieved.wires.{u} (affine_66 hn)

/-- A different choice of the schedule absorbs the intercept. -/
theorem verified_depth_66 (hn : 2^383165098 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ 66*Real.logb 2 n ∧
      (∀ layer ∈ L, (∀ p ∈ layer, p.1 < p.2) ∧
        layer.Pairwise fun p q =>
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∀ (α : Type u) [LinearOrder α] (v : Fin n → α),
        let y := L.flatten.foldl (fun x p k =>
          if k = p.1 then min (x p.1) (x p.2)
          else if k = p.2 then max (x p.1) (x p.2)
          else x k) v
        (∀ i j, i ≤ j → y i ≤ y j) ∧
          ∃ π : Equiv.Perm (Fin n), ∀ i, y i = v (π i) :=
  Achieved.wires.{u} (depth_66 hn)

/-- The 65.24 row, for every positive integer n. -/
theorem verified_affine_65_24 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (1631:ℝ)/25*Real.logb 2 n+45474369206 ∧
      (∀ layer ∈ L, (∀ p ∈ layer, p.1 < p.2) ∧
        layer.Pairwise fun p q =>
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∀ (α : Type u) [LinearOrder α] (v : Fin n → α),
        let y := L.flatten.foldl (fun x p k =>
          if k = p.1 then min (x p.1) (x p.2)
          else if k = p.2 then max (x p.1) (x p.2)
          else x k) v
        (∀ i j, i ≤ j → y i ≤ y j) ∧
          ∃ π : Equiv.Perm (Fin n), ∀ i, y i = v (π i) :=
  Achieved.wires.{u} (affine_65_24 hn)

/-- The 65.24 row, with no additive term. -/
theorem verified_depth_65_24 (hn : 2^142366304814543 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (1631:ℝ)/25*Real.logb 2 n ∧
      (∀ layer ∈ L, (∀ p ∈ layer, p.1 < p.2) ∧
        layer.Pairwise fun p q =>
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∀ (α : Type u) [LinearOrder α] (v : Fin n → α),
        let y := L.flatten.foldl (fun x p k =>
          if k = p.1 then min (x p.1) (x p.2)
          else if k = p.2 then max (x p.1) (x p.2)
          else x k) v
        (∀ i j, i ≤ j → y i ≤ y j) ∧
          ∃ π : Equiv.Perm (Fin n), ∀ i, y i = v (π i) :=
  Achieved.wires.{u} (depth_65_24 hn)

/-- The finest fixed rational row, for every positive integer n. -/
theorem verified_affine_65_238714537012 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (16309678634253:ℝ)/250000000000*Real.logb 2 n+133650883999519243213 ∧
      (∀ layer ∈ L, (∀ p ∈ layer, p.1 < p.2) ∧
        layer.Pairwise fun p q =>
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∀ (α : Type u) [LinearOrder α] (v : Fin n → α),
        let y := L.flatten.foldl (fun x p k =>
          if k = p.1 then min (x p.1) (x p.2)
          else if k = p.2 then max (x p.1) (x p.2)
          else x k) v
        (∀ i j, i ≤ j → y i ≤ y j) ∧
          ∃ π : Equiv.Perm (Fin n), ∀ i, y i = v (π i) :=
  Achieved.wires.{u} (affine_65_238714537012 hn)

/-- The finest fixed rational row, with no additive term. -/
theorem verified_depth_65_238714537012 (hn : 2^1001549423058436042595652933506347 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (16309678634253:ℝ)/250000000000*Real.logb 2 n ∧
      (∀ layer ∈ L, (∀ p ∈ layer, p.1 < p.2) ∧
        layer.Pairwise fun p q =>
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∀ (α : Type u) [LinearOrder α] (v : Fin n → α),
        let y := L.flatten.foldl (fun x p k =>
          if k = p.1 then min (x p.1) (x p.2)
          else if k = p.2 then max (x p.1) (x p.2)
          else x k) v
        (∀ i j, i ≤ j → y i ≤ y j) ∧
          ∃ π : Equiv.Perm (Fin n), ∀ i, y i = v (π i) :=
  Achieved.wires.{u} (depth_65_238714537012 hn)

/-- A finite prefix independent of the large packet construction.
In particular, 8483/129 is below 66 but above the new analytic rate. -/
theorem prefix_130 (hn : 1 ≤ n) (hu : n ≤ 2^130) :
    (minimum n:ℝ) ≤ (8483/129)*Real.logb 2 n := by
  by_cases hs : n ≤ 2^128
  · have h := Range66.column_prefix hn 65 (by decide) hs
    have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    norm_num at h
    linarith only [h,hL]
  let k := Nat.clog 2 n
  have hb : 128 < k := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (not_le.mp hs)
  have hh : k ≤ 130 := Nat.clog_le_of_le_pow hu
  have ha : 129*A k ≤ 8483*(k-1) := by
    have ht : k = 129 ∨ k = 130 := by omega
    rcases ht with h|h
    · rw [h,A_eq]; decide
    · rw [h,A_eq]
  have hd : 129*(column n).depth ≤ 8483*(k-1) :=
    (Nat.mul_le_mul_left _ (column_depth_le_budget n)).trans ha
  have hr : 129*((column n).depth:ℝ) ≤ 8483*((k-1:ℕ):ℝ) := by exact_mod_cast hd
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at hr
  have hx := log_lower (k := 1) (by decide : 1 < 2) (by decide) (show 1 < n by omega)
  norm_num at hx
  change (k:ℝ)-1 < Real.logb 2 n at hx
  apply Achieved.minimum
  refine ⟨column n,column_sorts n,?_⟩
  linarith only [hr,hx]

theorem prefix_coefficient (hn : 1 ≤ n) (hu : n ≤ 2^128) :
    (minimum n:ℝ) ≤ coefficient*Real.logb 2 n := by
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hc := Range66.column_prefix hn 65 (by decide) hu
  norm_num at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (by linarith [coefficient_interval.1]) hL)

def Row (n : ℕ) (d c B : ℝ) (k : ℕ) : Prop :=
  d ≤ c*Real.logb 2 n+B ∧ (2^k ≤ n → d ≤ c*Real.logb 2 n)

def Table (n : ℕ) (d : ℝ) : Prop :=
  Range66.Table n d ∧
  (n ≤ 2^130 → d ≤ (8483/129)*Real.logb 2 n) ∧
  (n ≤ 2^128 → d ≤ coefficient*Real.logb 2 n) ∧
  (d ≤ coefficient*Real.logb 2 n +
    15200*Real.sqrt (Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/225))) ∧
  Row n d 70 13245941 10175887 ∧
  Row n d 68 21575596 29620016 ∧
  Row n d 67 32529519 71991940 ∧
  Row n d 66 73306363 383165098 ∧
  Row n d (6579809197/100000000) 100031998 710681876 ∧
  Row n d (263/4) 109000645 850247041 ∧
  Row n d (131/2) 213727466 3270206107 ∧
  Row n d (653/10) 917060692 60213969514 ∧
  Row n d (261/4) 5070049685 1806343041622 ∧
  Row n d (1631/25) 45474369206 142366304814543 ∧
  Row n d (65239/1000) 207852327467 2932680423354257 ∧
  Row n d (203871/3125) 11311950627654 8336432978377222854 ∧
  Row n d (3261935727/50000000) 22235641321044486 29939449980733758939753813 ∧
  Row n d (16309678634253/250000000000) 133650883999519243213 1001549423058436042595652933506347 ∧
  Row n d previous 100031998 710681876 ∧
  (∀ ε : ℝ, 0 < ε → d ≤ (coefficient+ε)*Real.logb 2 n+overhead ε) ∧
  (∀ ε : ℝ, 0 < ε → logCut ε ≤ Real.logb 2 n → d ≤ (coefficient+ε)*Real.logb 2 n)

theorem rows (hn : 1 ≤ n) {d : ℝ} (hd : d ≤ (minimum n:ℝ)) : Table n d :=
  ⟨Range66.rows hn hd,
   fun h => hd.trans (prefix_130 hn h),
   fun h => hd.trans (prefix_coefficient hn h),
   hd.trans (Envelope.bound hn).minimum,
   ⟨hd.trans (affine_70 hn).minimum,fun h => hd.trans (depth_70 h).minimum⟩,
   ⟨hd.trans (affine_68 hn).minimum,fun h => hd.trans (depth_68 h).minimum⟩,
   ⟨hd.trans (affine_67 hn).minimum,fun h => hd.trans (depth_67 h).minimum⟩,
   ⟨hd.trans (affine_66 hn).minimum,fun h => hd.trans (depth_66 h).minimum⟩,
   ⟨hd.trans (affine_65_79809197 hn).minimum,fun h => hd.trans (depth_65_79809197 h).minimum⟩,
   ⟨hd.trans (affine_65_75 hn).minimum,fun h => hd.trans (depth_65_75 h).minimum⟩,
   ⟨hd.trans (affine_65_5 hn).minimum,fun h => hd.trans (depth_65_5 h).minimum⟩,
   ⟨hd.trans (affine_65_3 hn).minimum,fun h => hd.trans (depth_65_3 h).minimum⟩,
   ⟨hd.trans (affine_65_25 hn).minimum,fun h => hd.trans (depth_65_25 h).minimum⟩,
   ⟨hd.trans (affine_65_24 hn).minimum,fun h => hd.trans (depth_65_24 h).minimum⟩,
   ⟨hd.trans (affine_65_239 hn).minimum,fun h => hd.trans (depth_65_239 h).minimum⟩,
   ⟨hd.trans (affine_65_23872 hn).minimum,fun h => hd.trans (depth_65_23872 h).minimum⟩,
   ⟨hd.trans (affine_65_23871454 hn).minimum,fun h => hd.trans (depth_65_23871454 h).minimum⟩,
   ⟨hd.trans (affine_65_238714537012 hn).minimum,fun h => hd.trans (depth_65_238714537012 h).minimum⟩,
   ⟨hd.trans (at_previous hn).1.minimum,fun h => hd.trans ((at_previous hn).2 h).minimum⟩,
   fun ε h => hd.trans (affine_above ε h hn).minimum,
   fun ε h k => hd.trans (epsilon_bound ε h k).minimum⟩

theorem all_rows (n : ℕ) (hn : 1 ≤ n) : Table n (minimum n:ℝ) := rows hn le_rfl

/-- For each width the network is selected before the ordered type
and the input. Its length meets all applicable clauses simultaneously. -/
theorem same_wiring (n : ℕ) (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      Table n (L.length : ℝ) ∧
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
  classical
  obtain ⟨S,hs,he⟩ := Nat.find_spec (exists_sorting_depth n)
  have hd : S.depth = minimum n := he
  have ha : Achieved n (minimum n : ℝ) := ⟨S,hs,by rw [hd]⟩
  obtain ⟨L,hl,disjoint,sorts⟩ := Achieved.wires.{u} ha
  exact ⟨L,rows hn hl,disjoint,sorts⟩

end
end AKS701.Grouped

/-! The joint theorems depend on every pair. The remaining guards also
audit the local, direct and asymptotic paths separately. -/

/-- info: 'AKS701.Law.Cert.compression_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Cert.compression_test

/-- info: 'AKS701.Law.Limits.old_price_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Limits.old_price_floor

/-- info: 'AKS701.Law.Limits.new_price_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Limits.new_price_floor

/-- info: 'AKS701.Grouped.old_test_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.old_test_gap

/-- info: 'AKS701.Grouped.new_test_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.new_test_gap

/-- info: 'AKS701.Law.contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.contract

/-- info: 'AKS701.Pulse.power_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Pulse.power_line

/-- info: 'AKS701.Pulse.fast_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Pulse.fast_cost

/-- info: 'AKS701.Grouped.gains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.gains

/-- info: 'AKS701.Grouped.coefficient_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.coefficient_interval

/-- info: 'AKS701.Grouped.Envelope.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.Envelope.bound

/-- info: 'AKS701.Grouped.Envelope.price_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.Envelope.price_floor

/-- info: 'AKS701.Grouped.Envelope.power_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.Envelope.power_floor

/-- info: 'AKS701.Grouped.Envelope.power_zero_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.Envelope.power_zero_66

/-- info: 'AKS701.Grouped.Envelope.power_offset_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.Envelope.power_offset_66

/-- info: 'AKS701.Grouped.Envelope.price_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.Envelope.price_upper

/-- info: 'AKS701.Grouped.Envelope.no_fixed_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.Envelope.no_fixed_price

/-- info: 'AKS701.Grouped.prefix_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.prefix_coefficient

/-- info: 'AKS701.Grouped.switched_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.switched_66

/-- info: 'AKS701.Grouped.power_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.power_66

/-- info: 'AKS701.Grouped.at_previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.at_previous

/-- info: 'AKS701.Grouped.verified_affine_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.verified_affine_66

/-- info: 'AKS701.Grouped.verified_depth_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.verified_depth_66

/-- info: 'AKS701.Grouped.verified_affine_65_24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.verified_affine_65_24

/-- info: 'AKS701.Grouped.verified_depth_65_24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.verified_depth_65_24

/-- info: 'AKS701.Grouped.verified_affine_65_238714537012' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.verified_affine_65_238714537012

/-- info: 'AKS701.Grouped.verified_depth_65_238714537012' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.verified_depth_65_238714537012

/-- info: 'AKS701.Grouped.affine_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.affine_above

/-- info: 'AKS701.Grouped.limsup_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.limsup_bound

/-- info: 'AKS701.Grouped.eventual_networks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.eventual_networks

/-- info: 'AKS701.Grouped.eventual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.eventual

/-- info: 'AKS701.Grouped.price_infimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.price_infimum

/-- info: 'AKS701.Grouped.all_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.all_rows

/-- info: 'AKS701.Grouped.same_wiring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Grouped.same_wiring
