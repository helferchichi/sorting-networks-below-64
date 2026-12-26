import AKS701.FaceBounds
import AKS701.FaceEnvelope

/-!
# Two-step compression with separate endpoint prices

At the analytic coefficient we give an explicit width-dependent remainder.
With any positive slack we have a fixed overhead and a zero-intercept tail.
All sixteen rational rows have both proofs with displayed integers.
One list of disjoint layers witnesses every applicable bound for a given width.
-/
namespace AKS701.Separated
open SortingDepth
universe u
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 12288
variable {n : ℕ}

open Shuttle in
theorem tail_price_64 :
    tail64.x = 29508 ∧ tail64.slope = 1886519 ∧ tail64.fixed = 1181739657 ∧
    tail64.slope*593892+tail64.fixed+59 = 64*17524535651 ∧
    tail64.slope*593892+tail64.fixed+tail64.slope+580 = 64*(tail64.x*593892) := by decide

open Shuttle in
theorem power_64 (d : ℕ) (hd : 64 ≤ d) :
    ∃ G : ComparatorNetwork ((2^29508)^d), ComparatorNetwork.Sorts.{0} G ∧
      G.depth ≤ 1886519*d+1181739657 := by
  have he : tail64.b = 2^29508 := by rw [Param.b,tail_price_64.1]
  simpa only [he,tail_price_64.2.1,tail_price_64.2.2.1] using network_power tail64 hd

open Shuttle in
theorem tail_price_63_9 :
    tail63_9.x = 121372 ∧ tail63_9.slope = 7753731 ∧ tail63_9.fixed = 4852142955 ∧
    10*(tail63_9.slope*2505360+tail63_9.fixed)+441 = 639*304080432569 ∧
    10*(tail63_9.slope*2505360+tail63_9.fixed+tail63_9.slope)+6420 =
      639*(tail63_9.x*2505360) := by decide

open Shuttle in
theorem power_63_9 (d : ℕ) (hd : 64 ≤ d) :
    ∃ G : ComparatorNetwork ((2^121372)^d), ComparatorNetwork.Sorts.{0} G ∧
      G.depth ≤ 7753731*d+4852142955 := by
  have he : tail63_9.b = 2^121372 := by rw [Param.b,tail_price_63_9.1]
  simpa only [he,tail_price_63_9.2.1,tail_price_63_9.2.2.1] using network_power tail63_9 hd

def cert66 : UpperBoundCertificate 66 33011750 where
  threshold := 1
  network _ hn := affine_66 hn

def cert65 : UpperBoundCertificate 65 67492567 where
  threshold := 1
  network _ hn := affine_65 hn

/-- At 65: fixed overhead for all positive widths. -/
theorem verified_affine_65 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ 65*Real.logb 2 n+67492567 ∧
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
theorem verified_depth_65 (hn : 2^234677748 ≤ n) :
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

def cert64 : UpperBoundCertificate 64 575445264 where
  threshold := 1
  network _ hn := affine_64 hn

/-- At 64: fixed overhead for all positive widths. -/
theorem verified_affine_64 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ 64*Real.logb 2 n+575445264 ∧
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
theorem verified_depth_64 (hn : 2^17524535651 ≤ n) :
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

def cert63_95 : UpperBoundCertificate ((1279:ℝ)/20) 931754879 where
  threshold := 1
  network _ hn := affine_63_95 hn

/-- At 63.95: fixed overhead for all positive widths. -/
theorem verified_affine_63_95 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ ((1279:ℝ)/20)*Real.logb 2 n+931754879 ∧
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
theorem verified_depth_63_95 (hn : 2^45728438918 ≤ n) :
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

def cert63_9 : UpperBoundCertificate ((639:ℝ)/10) 2411566171 where
  threshold := 1
  network _ hn := affine_63_9 hn

/-- At 63.9: fixed overhead for all positive widths. -/
theorem verified_affine_63_9 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ ((639:ℝ)/10)*Real.logb 2 n+2411566171 ∧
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
  Achieved.wires.{u} (affine_63_9 hn)

/-- At 63.9: zero overhead for all widths in the stated tail. -/
theorem verified_depth_63_9 (hn : 2^304080432569 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ ((639:ℝ)/10)*Real.logb 2 n ∧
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
  Achieved.wires.{u} (depth_63_9 hn)

def finest : UpperBoundCertificate ((63868072131:ℝ)/1000000000) 122124123729492189 where
  threshold := 1
  network _ hn := affine_63_868072131 hn

/-- At 63.868072131: fixed overhead for all positive widths. -/
theorem verified_affine_63_868072131 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ ((63868072131:ℝ)/1000000000)*Real.logb 2 n+122124123729492189 ∧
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
  Achieved.wires.{u} (affine_63_868072131 hn)

/-- At 63.868072131: zero overhead for all widths in the stated tail. -/
theorem verified_depth_63_868072131 (hn : 2^628409828521444853245510439 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ ((63868072131:ℝ)/1000000000)*Real.logb 2 n ∧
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
  Achieved.wires.{u} (depth_63_868072131 hn)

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

/-- Use a column sorter, not a radix schedule, on the small-width prefix. -/
theorem prefix_coefficient (hn : 1 ≤ n) (hu : n ≤ 2^126) :
    (minimum n:ℝ) ≤ coefficient*Real.logb 2 n := by
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  exact (Second.prefix_126 hn hu).trans
    (mul_le_mul_of_nonneg_right (by linarith only [coefficient_interval.1]) hL)

def Row (n : ℕ) (d c B : ℝ) (k : ℕ) : Prop :=
  d ≤ c*Real.logb 2 n+B ∧ (2^k ≤ n → d ≤ c*Real.logb 2 n)

def Table (n : ℕ) (d : ℝ) : Prop :=
  Second.Table n d ∧
  (n ≤ 2^126 → d ≤ coefficient*Real.logb 2 n) ∧
  (d ≤ coefficient*Real.logb 2 n +
    16050*Real.sqrt (Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128))) ∧
  Row n d 66 33011750 66421681 ∧
  Row n d 65 67492567 234677748 ∧
  Row n d (129/2) 120003699 753959340 ∧
  Row n d (641/10) 325876818 5628809210 ∧
  Row n d 64 575445264 17524535651 ∧
  Row n d (6399/100) 622125950 20514257416 ∧
  Row n d (1279/20) 931754879 45728438918 ∧
  Row n d (1598/25) 1479552676 114573900985 ∧
  Row n d (6391/100) 1832896458 176125022930 ∧
  Row n d (639/10) 2411566171 304080432569 ∧
  Row n d (1597/25) 6553193951 2213153757383 ∧
  Row n d (6387/100) 41360882482 86490907096415 ∧
  Row n d (63869/1000) 87017970688 378242181336368 ∧
  Row n d (638681/10000) 3037035501590 437958152721155173 ∧
  Row n d (63868073/1000000) 101422974489260 468818336269414375877 ∧
  Row n d (63868072131/1000000000) 122124123729492189 628409828521444853245510439 ∧
  (∀ ε : ℝ, 0 < ε → d ≤ (coefficient+ε)*Real.logb 2 n+overhead ε) ∧
  (∀ ε : ℝ, 0 < ε → logCut ε ≤ Real.logb 2 n → d ≤ (coefficient+ε)*Real.logb 2 n)

theorem rows (hn : 1 ≤ n) {d : ℝ} (hd : d ≤ (minimum n:ℝ)) : Table n d :=
  ⟨Second.rows hn hd,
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
   ⟨hd.trans (affine_63_91 hn).minimum,fun h => hd.trans (depth_63_91 h).minimum⟩,
   ⟨hd.trans (affine_63_9 hn).minimum,fun h => hd.trans (depth_63_9 h).minimum⟩,
   ⟨hd.trans (affine_63_88 hn).minimum,fun h => hd.trans (depth_63_88 h).minimum⟩,
   ⟨hd.trans (affine_63_87 hn).minimum,fun h => hd.trans (depth_63_87 h).minimum⟩,
   ⟨hd.trans (affine_63_869 hn).minimum,fun h => hd.trans (depth_63_869 h).minimum⟩,
   ⟨hd.trans (affine_63_8681 hn).minimum,fun h => hd.trans (depth_63_8681 h).minimum⟩,
   ⟨hd.trans (affine_63_868073 hn).minimum,fun h => hd.trans (depth_63_868073 h).minimum⟩,
   ⟨hd.trans (affine_63_868072131 hn).minimum,fun h => hd.trans (depth_63_868072131 h).minimum⟩,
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
end AKS701.Separated

/-! Axiom guards at the main handoffs. VerifyFace.lean covers more names. -/

/-- info: 'AKS701.Law.Two.Sharp.Cert.checked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Sharp.Cert.checked

/-- info: 'AKS701.Law.Two.Sharp.Cert.tangent_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Sharp.Cert.tangent_value

/-- info: 'AKS701.Law.Two.Sharp.Cert.rim_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Sharp.Cert.rim_bound

/-- info: 'AKS701.Law.Two.Sharp.Cert.Paid.interpolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Sharp.Cert.Paid.interpolate

/-- info: 'AKS701.Law.Two.Sharp.Cert.side_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Sharp.Cert.side_bound

/-- info: 'AKS701.Law.Two.Sharp.Cert.box_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Sharp.Cert.box_sound

/-- info: 'AKS701.Law.Two.Sharp.Cert.cover_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Sharp.Cert.cover_sound

/-- info: 'AKS701.Law.Two.Sharp.Cert.compression_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Sharp.Cert.compression_test

/-- info: 'AKS701.Law.Two.Sharp.contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Sharp.contract

/-- info: 'AKS701.Law.Two.Sharp.two_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Sharp.two_powers

/-- info: 'AKS701.Law.Two.Sharp.contract_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Two.Sharp.contract_two

/-- info: 'AKS701.Shuttle.fast_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Shuttle.fast_cost

/-- info: 'AKS701.Shuttle.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Shuttle.prepare

/-- info: 'AKS701.Shuttle.network_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Shuttle.network_power

/-- info: 'AKS701.Shuttle.at_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Shuttle.at_log

/-- info: 'AKS701.Separated.coefficient_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.coefficient_interval

/-- info: 'AKS701.Separated.improvement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.improvement

/-- info: 'AKS701.Separated.support_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.support_gain

/-- info: 'AKS701.Separated.price_infimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.price_infimum

/-- info: 'AKS701.Separated.limsup_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.limsup_bound

/-- info: 'AKS701.Separated.affine_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.affine_above

/-- info: 'AKS701.Separated.epsilon_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.epsilon_bound

/-- info: 'AKS701.Separated.eventual_networks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.eventual_networks

/-- info: 'AKS701.Separated.Envelope.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.Envelope.bound

/-- info: 'AKS701.Separated.power_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.power_64

/-- info: 'AKS701.Separated.power_63_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.power_63_9

/-- info: 'AKS701.Separated.verified_affine_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.verified_affine_64

/-- info: 'AKS701.Separated.verified_depth_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.verified_depth_64

/-- info: 'AKS701.Separated.verified_affine_63_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.verified_affine_63_9

/-- info: 'AKS701.Separated.verified_depth_63_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.verified_depth_63_9

/-- info: 'AKS701.Separated.verified_affine_63_868072131' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.verified_affine_63_868072131

/-- info: 'AKS701.Separated.verified_depth_63_868072131' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.verified_depth_63_868072131

/-- info: 'AKS701.Separated.verified_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.verified_envelope

/-- info: 'AKS701.Separated.prefix_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.prefix_coefficient

/-- info: 'AKS701.Separated.all_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.all_rows

/-- info: 'AKS701.Separated.same_wiring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Separated.same_wiring
