import AKS701.ChildEnvelope
import AKS701.ChildPath
import AKS701.GroupedAudit
import AKS701.SparseBarrier

/-!
# Individual entropy charges: public claims about comparator networks

The short height uses the minimum of three independently justified
bounds. The network does not branch on data. This file spells out
physical lists of disjoint pairs and combines all 28 numerical rows,
the analytic limit with an explicit remainder, the finite prefix and
the previous table. Every threshold in the table is inclusive.

The one-product separation and the Weave clock floors are statements
about those specific analyses only. Neither is a lower bound for sorting.
-/
namespace AKS701.Charged
open SortingDepth
universe u
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 12288
variable {n : ℕ}

/-- Within the one-product test at this contraction and ordering cost,
no exponent can obtain the coefficient proved by the three estimates.
Even the leading law of the first factor need only hold at zero. -/
theorem product_separation {U Z : ℝ → ℝ} {α : ℝ}
    (ht : Law.SparseBarrier.Test U Z Law.θ₀) (hz : Law.SparseBarrier.Admissible Z)
    (he : Law.SparseBarrier.Exponent U α) :
    coefficient+10799/100000 < (5-α)*Grouped.a+6*Grouped.b := by
  rcases le_total (793/1000) α with ha|ha
  · have hh : 6531/100 < (5-α)*Grouped.a+6*Grouped.b :=
      Law.SparseBarrier.price_793 ht hz he (by norm_num [Law.θ₀]) (by norm_num [Law.θ₀]) ha
    linarith only [hh,coefficient_interval.2]
  have ha' := mul_le_mul_of_nonneg_right ha
    (by linarith only [Grouped.comp_price.1] : 0 ≤ Grouped.a)
  unfold coefficient
  linarith only [ha',Grouped.comp_price.1]

/-- The 66 schedule with fixed overhead at every positive width. -/
theorem verified_affine_66 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ 66*Real.logb 2 n+66436501 ∧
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

/-- The 66 schedule with zero overhead throughout the indicated tail. -/
theorem verified_depth_66 (hn : 2^258653853 ≤ n) :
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

/-- The 65 schedule with fixed overhead at every positive width. -/
theorem verified_affine_65 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ 65*Real.logb 2 n+2851120188 ∧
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
theorem verified_depth_65 (hn : 2^463068405597 ≤ n) :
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
      (L.length : ℝ) ≤ (6499:ℝ)/100*Real.logb 2 n+4792436904 ∧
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
theorem verified_depth_64_99 (hn : 2^1308607285569 ≤ n) :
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

/-- The 64.97521239121586 schedule with fixed overhead at every positive width. -/
theorem verified_affine_64_97521239121586 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (3248760619560793:ℝ)/50000000000000*Real.logb 2 n+44543400429240706352900 ∧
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
  Achieved.wires.{u} (affine_64_97521239121586 hn)

/-- The 64.97521239121586 schedule with zero overhead throughout the indicated tail. -/
theorem verified_depth_64_97521239121586 (hn : 2^76183843079229808833522758324232593021 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (3248760619560793:ℝ)/50000000000000*Real.logb 2 n ∧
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
  Achieved.wires.{u} (depth_64_97521239121586 hn)

/-- Exact coefficient with a width-dependent remainder, not a fixed intercept. -/
theorem verified_envelope (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ coefficient*Real.logb 2 n+
        16000*Real.sqrt (Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128)) ∧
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

/-- Independent column construction, with no large-width assumption. -/
theorem prefix_128 (hn : 1 ≤ n) (hu : n ≤ 2^128) :
    (minimum n:ℝ) ≤ (8224/127)*Real.logb 2 n := by
  by_cases hs : n ≤ 2^126
  · have h := Range66.column_prefix hn 64 (by decide) hs
    have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    norm_num at h
    linarith only [h,hL]
  let k := Nat.clog 2 n
  have hb : 126 < k := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (not_le.mp hs)
  have hh : k ≤ 128 := Nat.clog_le_of_le_pow hu
  have ha : 127*A k ≤ 8224*(k-1) := by
    have ht : k = 127 ∨ k = 128 := by omega
    rcases ht with h|h
    · rw [h,A_eq]; decide
    · rw [h,A_eq]
  have hd : 127*(column n).depth ≤ 8224*(k-1) :=
    (Nat.mul_le_mul_left _ (column_depth_le_budget n)).trans ha
  have hr : 127*((column n).depth:ℝ) ≤ 8224*((k-1:ℕ):ℝ) := by exact_mod_cast hd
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
  exact (prefix_128 hn hu).trans
    (mul_le_mul_of_nonneg_right (by linarith only [coefficient_interval.1]) hL)

def Row (n : ℕ) (d c B : ℝ) (k : ℕ) : Prop :=
  d ≤ c*Real.logb 2 n+B ∧ (2^k ≤ n → d ≤ c*Real.logb 2 n)

def Table (n : ℕ) (d : ℝ) : Prop :=
  Grouped.Table n d ∧
  (n ≤ 2^128 → d ≤ (8224/127)*Real.logb 2 n) ∧
  (n ≤ 2^128 → d ≤ coefficient*Real.logb 2 n) ∧
  (d ≤ coefficient*Real.logb 2 n +
    16000*Real.sqrt (Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128))) ∧
  Row n d 70 13245941 10175887 ∧
  Row n d 68 21575596 29100153 ∧
  Row n d 67 32529519 66375803 ∧
  Row n d 66 66436501 258653853 ∧
  Row n d (6579809197/100000000) 82790716 400733866 ∧
  Row n d (263/4) 89099301 452694076 ∧
  Row n d (131/2) 131064142 990251470 ∧
  Row n d (653/10) 211534403 2601214413 ∧
  Row n d (261/4) 248469927 3634672967 ∧
  Row n d (1631/25) 257778868 3912976992 ∧
  Row n d (65238714537011/1000000000000) 259439597 3951872675 ∧
  Row n d (326/5) 304080090 5437566335 ∧
  Row n d (1303/20) 394207507 9051580217 ∧
  Row n d (1628/25) 475767534 13206514322 ∧
  Row n d (32557/500) 497117757 14371218827 ∧
  Row n d (8139231882337/125000000000) 497117757 14401463851 ∧
  Row n d (651/10) 552780648 17799631567 ∧
  Row n d (1301/20) 927863327 49998969278 ∧
  Row n d 65 2851120188 463068405597 ∧
  Row n d (6499/100) 4792436904 1308607285569 ∧
  Row n d (3249/50) 15079037717 12720239843023 ∧
  Row n d (8122/125) 94299300729 483598089467930 ∧
  Row n d (649753/10000) 883082996728 40322178824323913 ∧
  Row n d (3248761/50000) 10480826410176 5520083576581697009 ∧
  Row n d (64975213/1000000) 134861010771125 893429212834656346417 ∧
  Row n d (162438031/2500000) 9937400053726329 4532177251803278562375158 ∧
  Row n d (4060950774451/62500000000) 696475193104909374900 19676245860985680198489226519550817 ∧
  Row n d (3248760619560793/50000000000000) 44543400429240706352900 76183843079229808833522758324232593021 ∧
  Row n d Grouped.previous 82790716 400733866 ∧
  Row n d Grouped.coefficient 259439597 3951872675 ∧
  Row n d Fused.coefficient 497117757 14401463851 ∧
  (∀ ε : ℝ, 0 < ε → d ≤ (coefficient+ε)*Real.logb 2 n+overhead ε) ∧
  (∀ ε : ℝ, 0 < ε → logCut ε ≤ Real.logb 2 n → d ≤ (coefficient+ε)*Real.logb 2 n)

theorem rows (hn : 1 ≤ n) {d : ℝ} (hd : d ≤ (minimum n:ℝ)) : Table n d :=
  ⟨Grouped.rows hn hd,
   fun h => hd.trans (prefix_128 hn h),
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
   ⟨hd.trans (affine_65_238714537011 hn).minimum,fun h => hd.trans (depth_65_238714537011 h).minimum⟩,
   ⟨hd.trans (affine_65_2 hn).minimum,fun h => hd.trans (depth_65_2 h).minimum⟩,
   ⟨hd.trans (affine_65_15 hn).minimum,fun h => hd.trans (depth_65_15 h).minimum⟩,
   ⟨hd.trans (affine_65_12 hn).minimum,fun h => hd.trans (depth_65_12 h).minimum⟩,
   ⟨hd.trans (affine_65_114 hn).minimum,fun h => hd.trans (depth_65_114 h).minimum⟩,
   ⟨hd.trans (affine_65_113855058696 hn).minimum,fun h => hd.trans (depth_65_113855058696 h).minimum⟩,
   ⟨hd.trans (affine_65_1 hn).minimum,fun h => hd.trans (depth_65_1 h).minimum⟩,
   ⟨hd.trans (affine_65_05 hn).minimum,fun h => hd.trans (depth_65_05 h).minimum⟩,
   ⟨hd.trans (affine_65 hn).minimum,fun h => hd.trans (depth_65 h).minimum⟩,
   ⟨hd.trans (affine_64_99 hn).minimum,fun h => hd.trans (depth_64_99 h).minimum⟩,
   ⟨hd.trans (affine_64_98 hn).minimum,fun h => hd.trans (depth_64_98 h).minimum⟩,
   ⟨hd.trans (affine_64_976 hn).minimum,fun h => hd.trans (depth_64_976 h).minimum⟩,
   ⟨hd.trans (affine_64_9753 hn).minimum,fun h => hd.trans (depth_64_9753 h).minimum⟩,
   ⟨hd.trans (affine_64_97522 hn).minimum,fun h => hd.trans (depth_64_97522 h).minimum⟩,
   ⟨hd.trans (affine_64_975213 hn).minimum,fun h => hd.trans (depth_64_975213 h).minimum⟩,
   ⟨hd.trans (affine_64_9752124 hn).minimum,fun h => hd.trans (depth_64_9752124 h).minimum⟩,
   ⟨hd.trans (affine_64_975212391216 hn).minimum,fun h => hd.trans (depth_64_975212391216 h).minimum⟩,
   ⟨hd.trans (affine_64_97521239121586 hn).minimum,fun h => hd.trans (depth_64_97521239121586 h).minimum⟩,
   ⟨hd.trans (at_previous hn).1.minimum,fun h => hd.trans ((at_previous hn).2 h).minimum⟩,
   ⟨hd.trans (at_grouped hn).1.minimum,fun h => hd.trans ((at_grouped hn).2 h).minimum⟩,
   ⟨hd.trans (at_fused hn).1.minimum,fun h => hd.trans ((at_fused hn).2 h).minimum⟩,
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
end AKS701.Charged

/-! The table depends on both proofs for each row. The guards also
expose the local and physical paths independently. -/

/-- info: 'AKS701.Law.Fusion.edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Fusion.edge

/-- info: 'AKS701.Law.Fusion.contract_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Fusion.contract_both

/-- info: 'AKS701.Fused.coefficient_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Fused.coefficient_interval

/-- info: 'AKS701.Fused.eventual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Fused.eventual

/-- info: 'AKS701.Law.Child.information' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Child.information

/-- info: 'AKS701.Law.Child.asymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Child.asymmetric

/-- info: 'AKS701.Law.Child.two_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Child.two_powers

/-- info: 'AKS701.Law.Child.dominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Child.dominates

/-- info: 'AKS701.Law.Child.contract_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Child.contract_three

/-- info: 'AKS701.Law.Child.Packed.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Child.Packed.next

/-- info: 'AKS701.Weave.child_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Weave.child_line

/-- info: 'AKS701.Weave.fast_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Weave.fast_cost

/-- info: 'AKS701.Weave.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Weave.prepare

/-- info: 'AKS701.Weave.network_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Weave.network_power

/-- info: 'AKS701.Weave.arbitrary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Weave.arbitrary

/-- info: 'AKS701.Charged.product_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.product_separation

/-- info: 'AKS701.Charged.coefficient_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.coefficient_interval

/-- info: 'AKS701.Charged.improvement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.improvement

/-- info: 'AKS701.Charged.Envelope.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Envelope.bound

/-- info: 'AKS701.Charged.Envelope.price_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Envelope.price_floor

/-- info: 'AKS701.Charged.Envelope.power_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Envelope.power_floor

/-- info: 'AKS701.Charged.Envelope.power_zero_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Envelope.power_zero_65

/-- info: 'AKS701.Charged.Envelope.power_zero_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Envelope.power_zero_66

/-- info: 'AKS701.Charged.Envelope.power_offset_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Envelope.power_offset_65

/-- info: 'AKS701.Charged.Envelope.power_offset_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Envelope.power_offset_66

/-- info: 'AKS701.Charged.Envelope.price_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Envelope.price_upper

/-- info: 'AKS701.Charged.Envelope.no_fixed_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Envelope.no_fixed_price

/-- info: 'AKS701.Charged.prefix_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.prefix_coefficient

/-- info: 'AKS701.Charged.switched_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.switched_66

/-- info: 'AKS701.Charged.power_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.power_66

/-- info: 'AKS701.Charged.power_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.power_65

/-- info: 'AKS701.Charged.at_previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.at_previous

/-- info: 'AKS701.Charged.at_grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.at_grouped

/-- info: 'AKS701.Charged.at_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.at_fused

/-- info: 'AKS701.Charged.verified_affine_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.verified_affine_66

/-- info: 'AKS701.Charged.verified_depth_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.verified_depth_66

/-- info: 'AKS701.Charged.verified_affine_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.verified_affine_65

/-- info: 'AKS701.Charged.verified_depth_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.verified_depth_65

/-- info: 'AKS701.Charged.verified_affine_64_99' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.verified_affine_64_99

/-- info: 'AKS701.Charged.verified_depth_64_99' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.verified_depth_64_99

/-- info: 'AKS701.Charged.verified_affine_64_97521239121586' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.verified_affine_64_97521239121586

/-- info: 'AKS701.Charged.verified_depth_64_97521239121586' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.verified_depth_64_97521239121586

/-- info: 'AKS701.Charged.verified_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.verified_envelope

/-- info: 'AKS701.Charged.affine_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.affine_above

/-- info: 'AKS701.Charged.limsup_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.limsup_bound

/-- info: 'AKS701.Charged.eventual_networks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.eventual_networks

/-- info: 'AKS701.Charged.eventual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.eventual

/-- info: 'AKS701.Charged.price_infimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.price_infimum

/-- info: 'AKS701.Charged.all_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.all_rows

/-- info: 'AKS701.Charged.same_wiring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.same_wiring

/-- info: 'AKS701.Charged.Path.actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Path.actual

/-- info: 'AKS701.Charged.Path.actual_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Path.actual_short

/-- info: 'AKS701.Charged.Path.forced_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Path.forced_decay

/-- info: 'AKS701.Charged.Path.short_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Path.short_floor

/-- info: 'AKS701.Charged.Path.price_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Path.price_floor

/-- info: 'AKS701.Charged.Path.actual_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Path.actual_floor

/-- info: 'AKS701.Charged.Path.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Charged.Path.gap
