import AKS701.ChildAudit
import AKS701.FineBounds
import AKS701.FineEnvelope
import AKS701.Branch

/-!
# Four compression estimates: public statements and conditional obstruction

This audit adds fourteen paired bounds to the complete Charged.Table.
For each positive width the same list of layers meets every applicable
numerical bound. The disjoint comparator pairs are chosen before the
ordered type, the input and the values compared.

The Branch and Envelope obstructions restrict specific cost arguments;
neither is a lower bound for sorting networks.
-/
namespace AKS701.Refined
open SortingDepth
universe u
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 12288
variable {n : ℕ}

namespace Branch
open Law Real
open AKS701.Charged.Path (Admissible Short)

theorem actual : Admissible Fine.best θ₀ := by
  refine ⟨fun hp => Fine.best_lo hp,?_,?_⟩
  · intro p c hp hc hh
    simpa using Fine.best_noise hp (η := 0) (by norm_num) hc (by simpa using hh)
  · intro p d u v C hs hu hv hc hb hl hr
    simpa using Fine.contract_four Law.Cert.compression_test (η := 0)
      (by norm_num) hs hu hv hc (by simpa using hb) (by simpa using hl) (by simpa using hr)

theorem actual_short (Q : Loom.Param) : Short Fine.best θ₀ Q.h Q.fast := by
  intro p M c hp hm hc hv hs
  have he : Q.r0 = dy (8*Q.h) := by
    unfold Loom.Param.r0 Loom.Param.z; rw [← mul_assoc]; rfl
  have ha := Loom.fast_cost (Z := Q) hp hm hc (by rwa [he]) (by rwa [he])
  rwa [Loom.Param.thin,he] at ha

theorem actual_floor (Z : Loom.Param) :
    floorPrice < (2*(Z.fast:ℝ)+Z.full+3*Z.polar)/(8*Z.h-4) :=
  price_floor actual (by have := Z.base; omega) (actual_short Z) Z.card.full_ok Z.card.order_ok

/-- The adjacent exponents differ by 1/(214·4973). -/
theorem gap :
    coefficient - floorPrice = Grouped.a/532111 ∧
    19198579/1000000000000 < coefficient - floorPrice ∧
    coefficient - floorPrice < 19198580/1000000000000 := by
  unfold coefficient floorPrice γ
  refine ⟨by ring,?_,?_⟩ <;> linarith only [Grouped.comp_price.1,Grouped.comp_price.2]

/-- A restriction even if the potential need not be a power or a product.
This bound keeps the rates, the packet specification, the other two
precision tests, the radix and the number of uses of each height fixed. -/
theorem remaining {V : ℝ → ℝ → ℝ} {h f u w : ℕ} (ad : Admissible V θ₀)
    (hh : 1 ≤ h) (pay : Short V θ₀ h f)
    (full : θ₀^u ≤ dy (16*h+20)) (order : φ₀^w ≤ dy (16*h+18)) :
    coefficient-(2*(f:ℝ)+u+3*w)/(8*h-4) < 192/10000000 := by
  linarith only [price_floor ad hh pay full order,gap.2.2]

end Branch

/-- The 65 schedule with fixed overhead at every positive width. -/
theorem verified_affine_65 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ 65*Real.logb 2 n+2842408699 ∧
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

/-- The 65 schedule with zero overhead throughout the indicated tail. -/
theorem verified_depth_65 (hn : 2^454068575416 ≤ n) :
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

/-- The 64.99 schedule with fixed overhead at every positive width. -/
theorem verified_affine_64_99 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (6499:ℝ)/100*Real.logb 2 n+4784478342 ∧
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
  Achieved.wires.{u} (affine_64_99 hn)

/-- The 64.99 schedule with zero overhead throughout the indicated tail. -/
theorem verified_depth_64_99 (hn : 2^1175594833278 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (6499:ℝ)/100*Real.logb 2 n ∧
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
  Achieved.wires.{u} (depth_64_99 hn)

/-- The 64.975 schedule with fixed overhead at every positive width. -/
theorem verified_affine_64_975 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (2599:ℝ)/40*Real.logb 2 n+54999991819 ∧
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
  Achieved.wires.{u} (affine_64_975 hn)

/-- The 64.975 schedule with zero overhead throughout the indicated tail. -/
theorem verified_depth_64_975 (hn : 2^148606881120013 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (2599:ℝ)/40*Real.logb 2 n ∧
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
  Achieved.wires.{u} (depth_64_975 hn)

/-- The 64.97350748876284 schedule with fixed overhead at every positive width. -/
theorem verified_affine_64_97350748876284 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (1624337687219071:ℝ)/25000000000000*Real.logb 2 n+11959645968500023395474 ∧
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
  Achieved.wires.{u} (affine_64_97350748876284 hn)

/-- The 64.97350748876284 schedule with zero overhead throughout the indicated tail. -/
theorem verified_depth_64_97350748876284 (hn : 2^5183375741833357138242938587929131471 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (1624337687219071:ℝ)/25000000000000*Real.logb 2 n ∧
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
  Achieved.wires.{u} (depth_64_97350748876284 hn)

/-- Exact coefficient with a width-dependent remainder, not a fixed intercept. -/
theorem verified_envelope (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ coefficient*Real.logb 2 n+
        16730*Real.sqrt (Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128)) ∧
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

theorem prefix_coefficient (hn : 1 ≤ n) (hu : n ≤ 2^128) :
    (minimum n:ℝ) ≤ coefficient*Real.logb 2 n := by
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  exact (Charged.prefix_128 hn hu).trans
    (mul_le_mul_of_nonneg_right (by linarith only [coefficient_interval.1]) hL)

def Row (n : ℕ) (d c B : ℝ) (k : ℕ) : Prop :=
  d ≤ c*Real.logb 2 n+B ∧ (2^k ≤ n → d ≤ c*Real.logb 2 n)

def Table (n : ℕ) (d : ℝ) : Prop :=
  Charged.Table n d ∧
  (n ≤ 2^128 → d ≤ coefficient*Real.logb 2 n) ∧
  (d ≤ coefficient*Real.logb 2 n +
    16730*Real.sqrt (Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128))) ∧
  Row n d 65 2842408699 454068575416 ∧
  Row n d (6499/100) 4784478342 1175594833278 ∧
  Row n d (3249/50) 12389647378 7703200409180 ∧
  Row n d (8122/125) 32651811348 52864341516363 ∧
  Row n d (649753/10000) 45695374221 102782028760443 ∧
  Row n d (1299504247824317/20000000000000) 48083680137 113780235300317 ∧
  Row n d (2599/40) 54999991819 148606881120013 ∧
  Row n d (32487/500) 168567641190 1380877522725485 ∧
  Row n d (81217/1250) 919887147990 40096243871807343 ∧
  Row n d (6497351/100000) 35456752298796 56887494579706101117 ∧
  Row n d (16243377/250000) 177971171022174 1399027150248865628648 ∧
  Row n d (6497350749/100000000) 78769107759369136 256486524578029015445923743 ∧
  Row n d (64973507488763/1000000000000) 634364267160895439010 15082546280955785795146048840413902 ∧
  Row n d (1624337687219071/25000000000000) 11959645968500023395474 5183375741833357138242938587929131471 ∧
  Row n d Charged.coefficient 48083680137 113780235300317 ∧
  (∀ ε : ℝ, 0 < ε → d ≤ (coefficient+ε)*Real.logb 2 n+overhead ε) ∧
  (∀ ε : ℝ, 0 < ε → logCut ε ≤ Real.logb 2 n → d ≤ (coefficient+ε)*Real.logb 2 n)

theorem rows (hn : 1 ≤ n) {d : ℝ} (hd : d ≤ (minimum n:ℝ)) : Table n d :=
  ⟨Charged.rows hn hd,
   fun h => hd.trans (prefix_coefficient hn h),
   hd.trans (Envelope.bound hn).minimum,
   ⟨hd.trans (affine_65 hn).minimum,fun h => hd.trans (depth_65 h).minimum⟩,
   ⟨hd.trans (affine_64_99 hn).minimum,fun h => hd.trans (depth_64_99 h).minimum⟩,
   ⟨hd.trans (affine_64_98 hn).minimum,fun h => hd.trans (depth_64_98 h).minimum⟩,
   ⟨hd.trans (affine_64_976 hn).minimum,fun h => hd.trans (depth_64_976 h).minimum⟩,
   ⟨hd.trans (affine_64_9753 hn).minimum,fun h => hd.trans (depth_64_9753 h).minimum⟩,
   ⟨hd.trans (affine_64_97521239121585 hn).minimum,fun h => hd.trans (depth_64_97521239121585 h).minimum⟩,
   ⟨hd.trans (affine_64_975 hn).minimum,fun h => hd.trans (depth_64_975 h).minimum⟩,
   ⟨hd.trans (affine_64_974 hn).minimum,fun h => hd.trans (depth_64_974 h).minimum⟩,
   ⟨hd.trans (affine_64_9736 hn).minimum,fun h => hd.trans (depth_64_9736 h).minimum⟩,
   ⟨hd.trans (affine_64_97351 hn).minimum,fun h => hd.trans (depth_64_97351 h).minimum⟩,
   ⟨hd.trans (affine_64_973508 hn).minimum,fun h => hd.trans (depth_64_973508 h).minimum⟩,
   ⟨hd.trans (affine_64_97350749 hn).minimum,fun h => hd.trans (depth_64_97350749 h).minimum⟩,
   ⟨hd.trans (affine_64_973507488763 hn).minimum,fun h => hd.trans (depth_64_973507488763 h).minimum⟩,
   ⟨hd.trans (affine_64_97350748876284 hn).minimum,fun h => hd.trans (depth_64_97350748876284 h).minimum⟩,
   ⟨hd.trans (at_charged hn).1.minimum,fun h => hd.trans ((at_charged hn).2 h).minimum⟩,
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
end AKS701.Refined

/-! Check axiom reports on the analytic, packet, comparison,
arithmetic and obstruction paths. See VerifyFine.lean for the longer list. -/

/-- info: 'AKS701.Law.Fine.information' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Fine.information

/-- info: 'AKS701.Law.Fine.asymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Fine.asymmetric

/-- info: 'AKS701.Law.Fine.two_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Fine.two_powers

/-- info: 'AKS701.Law.Fine.contract_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Fine.contract_four

/-- info: 'AKS701.Law.Fine.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Fine.packed

/-- info: 'AKS701.Loom.fast_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Loom.fast_cost

/-- info: 'AKS701.Loom.network_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Loom.network_power

/-- info: 'AKS701.Loom.at_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Loom.at_log

/-- info: 'AKS701.Refined.coefficient_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.coefficient_interval

/-- info: 'AKS701.Refined.improvement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.improvement

/-- info: 'AKS701.Refined.price_infimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.price_infimum

/-- info: 'AKS701.Refined.limsup_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.limsup_bound

/-- info: 'AKS701.Refined.affine_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.affine_above

/-- info: 'AKS701.Refined.epsilon_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.epsilon_bound

/-- info: 'AKS701.Refined.eventual_networks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.eventual_networks

/-- info: 'AKS701.Refined.Envelope.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.Envelope.bound

/-- info: 'AKS701.Refined.Envelope.relaxed_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.Envelope.relaxed_floor

/-- info: 'AKS701.Refined.Branch.powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.Branch.powers

/-- info: 'AKS701.Refined.Branch.at_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.Branch.at_top

/-- info: 'AKS701.Refined.Branch.short_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.Branch.short_floor

/-- info: 'AKS701.Refined.Branch.price_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.Branch.price_floor

/-- info: 'AKS701.Refined.Branch.remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.Branch.remaining

/-- info: 'AKS701.Refined.Branch.actual_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.Branch.actual_floor

/-- info: 'AKS701.Refined.Branch.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.Branch.gap

/-- info: 'AKS701.Refined.switched_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.switched_65

/-- info: 'AKS701.Refined.power_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.power_65

/-- info: 'AKS701.Refined.verified_depth_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.verified_depth_65

/-- info: 'AKS701.Refined.verified_affine_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.verified_affine_65

/-- info: 'AKS701.Refined.verified_depth_64_975' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.verified_depth_64_975

/-- info: 'AKS701.Refined.verified_affine_64_975' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.verified_affine_64_975

/-- info: 'AKS701.Refined.verified_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.verified_envelope

/-- info: 'AKS701.Refined.all_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.all_rows

/-- info: 'AKS701.Refined.same_wiring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Refined.same_wiring
