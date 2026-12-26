import AKS701.TwoBounds
import AKS701.TwoEnvelope

/-!
# Two-step compression: fixed comparator networks and twelve depth bounds

The quantified result uses the analytic coefficient with a nonconstant
remainder, or any positive slack with fixed overhead. Each of the twelve
rational rows gives two separate proofs. The last theorem states the whole
table for one network per width, fixed before the input or ordered type.
-/
namespace AKS701.Second
open SortingDepth
universe u
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 12288
variable {n : ℕ}

open Spindle in
theorem tail_price_64 :
    tail64.x = 43156 ∧ tail64.slope = 2760030 ∧ tail64.fixed = 1728586113 ∧
    tail64.slope*886053+tail64.fixed+41 = 64*38238460121 ∧
    tail64.slope*886053+tail64.fixed+tail64.slope+1419 = 64*(tail64.x*886053) := by decide

open Spindle in
theorem power_64 (d : ℕ) (hd : 64 ≤ d) :
    ∃ G : ComparatorNetwork ((2^43156)^d), ComparatorNetwork.Sorts.{0} G ∧
      G.depth ≤ 2760030*d+1728586113 := by
  have he : tail64.b = 2^43156 := by rw [Param.b,tail_price_64.1]
  simpa only [he,tail_price_64.2.1,tail_price_64.2.2.1] using network_power tail64 hd

def cert66 : UpperBoundCertificate 66 34027323 where
  threshold := 1
  network _ hn := affine_66 hn

def cert65 : UpperBoundCertificate 65 69808348 where
  threshold := 1
  network _ hn := affine_65 hn

/-- At 65: fixed overhead for all positive widths. -/
theorem verified_affine_65 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ 65*Real.logb 2 n+69808348 ∧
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
  Achieved.wires.{u} (affine_65 hn)

/-- At 65: zero overhead for all widths in the stated tail. -/
theorem verified_depth_65 (hn : 2^253605245 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ 65*Real.logb 2 n ∧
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
  Achieved.wires.{u} (depth_65 hn)

def cert64 : UpperBoundCertificate 64 854086960 where
  threshold := 1
  network _ hn := affine_64 hn

/-- At 64: fixed overhead for all positive widths. -/
theorem verified_affine_64 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ 64*Real.logb 2 n+854086960 ∧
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
  Achieved.wires.{u} (affine_64 hn)

/-- At 64: zero overhead for all widths in the stated tail. -/
theorem verified_depth_64 (hn : 2^38238460121 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ 64*Real.logb 2 n ∧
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
  Achieved.wires.{u} (depth_64 hn)

def cert63_95 : UpperBoundCertificate ((1279:ℝ)/20) 1943822039 where
  threshold := 1
  network _ hn := affine_63_95 hn

/-- At 63.95: fixed overhead for all positive widths. -/
theorem verified_affine_63_95 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ ((1279:ℝ)/20)*Real.logb 2 n+1943822039 ∧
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
  Achieved.wires.{u} (affine_63_95 hn)

/-- At 63.95: zero overhead for all widths in the stated tail. -/
theorem verified_depth_63_95 (hn : 2^197431690624 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ ((1279:ℝ)/20)*Real.logb 2 n ∧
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
  Achieved.wires.{u} (depth_63_95 hn)

def finest : UpperBoundCertificate ((15977589081:ℝ)/250000000) 198559114546504915 where
  threshold := 1
  network _ hn := affine_63_910356324 hn

/-- At 63.910356324: fixed overhead for all positive widths. -/
theorem verified_affine_63_910356324 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ ((15977589081:ℝ)/250000000)*Real.logb 2 n+198559114546504915 ∧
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
  Achieved.wires.{u} (affine_63_910356324 hn)

/-- At 63.910356324: zero overhead for all widths in the stated tail. -/
theorem verified_depth_63_910356324 (hn : 2^1647746921430506278786832764 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ ((15977589081:ℝ)/250000000)*Real.logb 2 n ∧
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
  Achieved.wires.{u} (depth_63_910356324 hn)

/-- The exact expression, with a width-dependent remainder. -/
theorem verified_envelope (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ coefficient*Real.logb 2 n+
        16050*Real.sqrt (Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128)) ∧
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
  Achieved.wires.{u} (Envelope.bound hn)

/-- A different construction pays the exact coefficient on a finite prefix. -/
theorem prefix_126 (hn : 1 ≤ n) (hu : n ≤ 2^126) :
    (minimum n:ℝ) ≤ (7970/125)*Real.logb 2 n := by
  by_cases hs : n ≤ 2^124
  · have h := Range66.column_prefix hn 63 (by decide) hs
    have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    norm_num at h
    linarith only [h,hL]
  let k := Nat.clog 2 n
  have hb : 124 < k := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (not_le.mp hs)
  have hh : k ≤ 126 := Nat.clog_le_of_le_pow hu
  have ha : 125*A k ≤ 7970*(k-1) := by
    have ht : k = 125 ∨ k = 126 := by omega
    rcases ht with h|h
    · rw [h,A_eq]; decide
    · rw [h,A_eq]
  have hd : 125*(column n).depth ≤ 7970*(k-1) :=
    (Nat.mul_le_mul_left _ (column_depth_le_budget n)).trans ha
  have hr : 125*((column n).depth:ℝ) ≤ 7970*((k-1:ℕ):ℝ) := by exact_mod_cast hd
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at hr
  have hx := log_lower (k := 1) (by decide : 1 < 2) (by decide) (show 1 < n by omega)
  norm_num at hx
  change (k:ℝ)-1 < Real.logb 2 n at hx
  apply Achieved.minimum
  refine ⟨column n,column_sorts n,?_⟩
  linarith only [hr,hx]

theorem prefix_coefficient (hn : 1 ≤ n) (hu : n ≤ 2^126) :
    (minimum n:ℝ) ≤ coefficient*Real.logb 2 n := by
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  exact (prefix_126 hn hu).trans
    (mul_le_mul_of_nonneg_right (by linarith only [coefficient_interval.1]) hL)

def Row (n : ℕ) (d c B : ℝ) (k : ℕ) : Prop :=
  d ≤ c*Real.logb 2 n+B ∧ (2^k ≤ n → d ≤ c*Real.logb 2 n)

def Table (n : ℕ) (d : ℝ) : Prop :=
  Refined.Table n d ∧
  (n ≤ 2^126 → d ≤ coefficient*Real.logb 2 n) ∧
  (d ≤ coefficient*Real.logb 2 n +
    16050*Real.sqrt (Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128))) ∧
  Row n d 66 34027323 69224676 ∧
  Row n d 65 69808348 253605245 ∧
  Row n d (129/2) 128471328 866639968 ∧
  Row n d (641/10) 400779062 8481156040 ∧
  Row n d 64 854086960 38238460121 ∧
  Row n d (6399/100) 959511246 48490178038 ∧
  Row n d (1279/20) 1943822039 197431690624 ∧
  Row n d (1598/25) 8128068345 3397408175335 ∧
  Row n d (63911/1000) 126277665716 789830180307380 ∧
  Row n d (39944/625) 1928689846201 177453515280099678 ∧
  Row n d (1597759/25000) 23643487462501 25840779761008996677 ∧
  Row n d (15977589081/250000000) 198559114546504915 1647746921430506278786832764 ∧
  (∀ ε : ℝ, 0 < ε → d ≤ (coefficient+ε)*Real.logb 2 n+overhead ε) ∧
  (∀ ε : ℝ, 0 < ε → logCut ε ≤ Real.logb 2 n → d ≤ (coefficient+ε)*Real.logb 2 n)

theorem rows (hn : 1 ≤ n) {d : ℝ} (hd : d ≤ (minimum n:ℝ)) : Table n d :=
  ⟨Refined.rows hn hd,
   fun h => hd.trans (prefix_coefficient hn h),
   hd.trans (Envelope.bound hn).minimum,
   ⟨hd.trans (affine_66 hn).minimum,fun h => hd.trans (depth_66 h).minimum⟩,
   ⟨hd.trans (affine_65 hn).minimum,fun h => hd.trans (depth_65 h).minimum⟩,
   ⟨hd.trans (affine_64_5 hn).minimum,fun h => hd.trans (depth_64_5 h).minimum⟩,
   ⟨hd.trans (affine_64_1 hn).minimum,fun h => hd.trans (depth_64_1 h).minimum⟩,
   ⟨hd.trans (affine_64 hn).minimum,fun h => hd.trans (depth_64 h).minimum⟩,
   ⟨hd.trans (affine_63_99 hn).minimum,fun h => hd.trans (depth_63_99 h).minimum⟩,
   ⟨hd.trans (affine_63_95 hn).minimum,fun h => hd.trans (depth_63_95 h).minimum⟩,
   ⟨hd.trans (affine_63_92 hn).minimum,fun h => hd.trans (depth_63_92 h).minimum⟩,
   ⟨hd.trans (affine_63_911 hn).minimum,fun h => hd.trans (depth_63_911 h).minimum⟩,
   ⟨hd.trans (affine_63_9104 hn).minimum,fun h => hd.trans (depth_63_9104 h).minimum⟩,
   ⟨hd.trans (affine_63_91036 hn).minimum,fun h => hd.trans (depth_63_91036 h).minimum⟩,
   ⟨hd.trans (affine_63_910356324 hn).minimum,fun h => hd.trans (depth_63_910356324 h).minimum⟩,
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
end AKS701.Second

/-! Axiom guards at the main handoffs. VerifyTwo.lean covers more names. -/

/-- info: 'AKS701.Law.Two.branch_swaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.branch_swaps

/-- info: 'AKS701.Law.Two.Swaps.representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Swaps.representative

/-- info: 'AKS701.Law.Two.Swaps.piece_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Swaps.piece_bound

/-- info: 'AKS701.Law.Two.Swaps.choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Swaps.choose

/-- info: 'AKS701.Law.Two.Cert.checked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Cert.checked

/-- info: 'AKS701.Law.Two.Cert.compression_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Cert.compression_test

/-- info: 'AKS701.Law.Two.contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.contract

/-- info: 'AKS701.Law.Two.two_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.two_powers

/-- info: 'AKS701.Law.Two.contract_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.contract_two

/-- info: 'AKS701.Law.Two.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.packed

/-- info: 'AKS701.Spindle.fast_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Spindle.fast_cost

/-- info: 'AKS701.Spindle.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Spindle.prepare

/-- info: 'AKS701.Spindle.network_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Spindle.network_power

/-- info: 'AKS701.Spindle.at_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Spindle.at_log

/-- info: 'AKS701.Second.coefficient_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.coefficient_interval

/-- info: 'AKS701.Second.improvement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.improvement

/-- info: 'AKS701.Second.price_infimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.price_infimum

/-- info: 'AKS701.Second.limsup_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.limsup_bound

/-- info: 'AKS701.Second.affine_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.affine_above

/-- info: 'AKS701.Second.epsilon_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.epsilon_bound

/-- info: 'AKS701.Second.eventual_networks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.eventual_networks

/-- info: 'AKS701.Second.Envelope.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.Envelope.bound

/-- info: 'AKS701.Second.power_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.power_64

/-- info: 'AKS701.Second.verified_affine_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.verified_affine_64

/-- info: 'AKS701.Second.verified_depth_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.verified_depth_64

/-- info: 'AKS701.Second.verified_affine_63_95' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.verified_affine_63_95

/-- info: 'AKS701.Second.verified_depth_63_95' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.verified_depth_63_95

/-- info: 'AKS701.Second.verified_affine_63_910356324' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.verified_affine_63_910356324

/-- info: 'AKS701.Second.verified_depth_63_910356324' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.verified_depth_63_910356324

/-- info: 'AKS701.Second.verified_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.verified_envelope

/-- info: 'AKS701.Second.prefix_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.prefix_coefficient

/-- info: 'AKS701.Second.all_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.all_rows

/-- info: 'AKS701.Second.same_wiring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Second.same_wiring
