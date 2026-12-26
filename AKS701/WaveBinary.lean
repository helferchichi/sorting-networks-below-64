import AKS701.WaveReserve

/-! The remaining two-tree statement on binary vectors, in the
standard comparator-network type. No exceptional ports or downward
sparse guarantee occur in Core. -/
namespace AKS701.Wave
open Circuit Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {Z : Param} {m n j c F : ℕ}

abbrev Positions (m : ℕ) := Finset (Fin m)

def word (s : Positions m) (i : Fin m) : Bool := decide (i ∉ s)
def zeros (v : Fin m → Bool) : Positions m := univ.filter (fun i => v i = false)
def rotate (e : Equiv.Perm (Fin m)) (s : Positions m) : Positions m := univ.filter (fun i => e i ∈ s)
def pattern (S : ComparatorNetwork m) (e : Equiv.Perm (Fin m)) (s : Positions m) :=
  rotate e (zeros (S.exec (word s)))

/-- Positions in the marked set on the wrong side of its true prefix. -/
def wrong (s : Positions m) := #(s ∩ after m #s)
def pop (s : Positions m) := min #s (m-#s)

structure Approx (Z : Param) (c : ℕ) (f : Positions m → Positions m) : Prop where
  bulk : ∀ s, (wrong (f s):ℝ) ≤ Z.mu*c/4
  sparse : ∀ s, (pop s:ℝ) ≤ 2*(Z.mu*c) → (wrong (f s):ℝ) ≤ Z.eps*(Z.mu*c)

/-- The mathematical two-tree proof (before reserving any outputs)
is needed precisely here. The output permutation is fixed before s. -/
def Core (Z : Param) : Prop :=
  ∀ {m c : ℕ}, 2^(54*Z.z) ≤ m → m ≤ 2*c →
    ∃ (S : ComparatorNetwork m) (e : Equiv.Perm (Fin m)),
      S.depth ≤ 56*Z.z ∧ Approx Z c (pattern S e)

def fringeSet (m F : ℕ) := before m F ∪ after m (m-F)
def inner (m F : ℕ) := (fringeSet m F)ᶜ
def dual (f : Positions m → Positions m) (s : Positions m) := (f sᶜ)ᶜ

@[simp] theorem mem_rotate (e : Equiv.Perm (Fin m)) (s : Positions m) (i : Fin m) :
    i ∈ rotate e s ↔ e i ∈ s := by simp [rotate]

theorem card_rotate (e : Equiv.Perm (Fin m)) (s : Positions m) : #(rotate e s) = #s := by
  apply Finset.card_bij (fun i _ => e i)
  · exact fun _ h => (mem_rotate _ _ _).mp h
  · exact fun _ _ _ _ h => e.injective h
  · exact fun j h => ⟨e.symm j,by simpa using h,e.apply_symm_apply j⟩

@[simp] theorem mem_inner (i : Fin m) : i ∈ inner m F ↔ F ≤ i.val ∧ i.val < m-F := by
  simp [inner,fringeSet,before,after]; omega

@[simp] theorem rotate_compl (e : Equiv.Perm (Fin m)) (s : Positions m) :
    (rotate e s)ᶜ = rotate e sᶜ := by ext; simp

theorem mem_zeros (v : Fin m → Bool) (i : Fin m) : i ∈ zeros v ↔ v i = false := by simp [zeros]
theorem mem_pattern (S : ComparatorNetwork m) (e : Equiv.Perm (Fin m)) (s : Positions m) (i : Fin m) :
    i ∈ pattern S e s ↔ S.exec (word s) (e i) = false := by rw [pattern,mem_rotate,mem_zeros]

theorem exec_mono (S : ComparatorNetwork m) (v w : Fin m → Bool) (h : v ≤ w) : S.exec v ≤ S.exec w := by
  unfold ComparatorNetwork.exec
  induction S.comparators generalizing v w with
  | nil => exact h
  | cons a l ih =>
    simp only [List.foldl_cons]; apply ih
    intro i
    unfold Comparator.apply
    split_ifs
    · exact min_le_min (h _) (h _)
    · exact max_le_max (h _) (h _)
    · exact h _

theorem monotone_pattern (S : ComparatorNetwork m) (e : Equiv.Perm (Fin m)) :
    Monotone (pattern S e) := by
  intro s t h i hi
  rw [mem_pattern] at hi ⊢
  have hw : word t ≤ word s := by
    intro j
    simp only [word,Bool.le_iff_imp,decide_eq_true_eq]
    exact fun ht hs => ht (h hs)
  exact le_antisymm ((exec_mono S _ _ hw (e i)).trans_eq hi) (by cases S.exec (word t) (e i) <;> decide)

private theorem permutes (cs : List (Comparator n)) {α : Type} [LinearOrder α]
    (v : Fin n → α) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, cs.foldl (fun x c => c.apply x) v i = v (π i) := by
  induction cs generalizing v with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | cons c cs ih =>
    rw [List.foldl_cons]
    obtain ⟨π, hπ⟩ := ih (c.apply v)
    rcases le_or_gt (v c.i) (v c.j) with h | h
    · exact ⟨π, fun i => (hπ i).trans (congrFun (c.apply_eq_of_le v h) _)⟩
    · exact ⟨π.trans (Equiv.swap c.i c.j), fun i => (hπ i).trans (c.apply_eq_swap v h _)⟩

theorem pattern_card (S : ComparatorNetwork m) (e : Equiv.Perm (Fin m)) (s : Positions m) :
    #(pattern S e s) = #s := by
  obtain ⟨π,h⟩ := permutes S.comparators (word s)
  have he : zeros (S.exec (word s)) = rotate π s := by
    ext i
    rw [mem_zeros,ComparatorNetwork.exec,h,mem_rotate]
    simp [word]
  rw [pattern,he,card_rotate,card_rotate]

theorem dual_mono {f : Positions m → Positions m} (h : Monotone f) : Monotone (dual f) := by
  intro s t hs
  exact compl_le_compl (h (compl_le_compl hs))

theorem card_sides (m j : ℕ) (hj : j ≤ m) : #(after m j) = m-j := by
  have he := before_after (fun _ : Fin m => (1:ℕ)) j
  simp only [sum_const,smul_eq_mul,mul_one,before_card hj,card_univ,Fintype.card_fin] at he
  omega

theorem fringe_card (hF : 2*F ≤ m) : #(fringeSet m F) = 2*F := by
  have hd : Disjoint (before m F) (after m (m-F)) := by
    apply disjoint_left.mpr
    intro i h k; simp [before,after] at h k; omega
  rw [fringeSet,card_union_of_disjoint hd,before_card (by omega : F ≤ m),card_sides _ _ (by omega)]
  omega

theorem equal_errors (s : Positions m) : #(sᶜ ∩ before m #s) = wrong s := by
  have h := card_le_univ s; rw [Fintype.card_fin] at h
  have hh : sᶜ ∩ before m #s = before m #s \ s := by ext; simp [and_comm]
  have ht : s ∩ after m #s = s \ before m #s := by ext; simp [after,before]
  rw [wrong,hh,ht]; exact card_sdiff_eq_card_sdiff_iff.mpr (before_card h)

theorem eps_le (Z : Param) : Z.eps ≤ 1/16 := by
  have hr : (1:ℝ) ≤ Z.r := by exact_mod_cast Z.r_pos
  rw [Param.eps]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
end
end AKS701.Wave
