import AKS701.Tails

/-! Both sides of every sibling cut, including both exterior cuts. An
odd index uses the guards of the *upcoming* visit to the level. -/
namespace AKS701.Tree
open Circuit Finset Cut
noncomputable section
variable {n d t g r a b : ℕ} {f : State n} {o : Outputs n} {x : Node}

def family (d : ℕ) (f : State n) (x : Node) (r : ℕ) (i : Digit) := tail d f r (i::x)

def Tests (d t g r : ℕ) (f : State n) (x : Node) : Prop :=
  ∀ (p : Input n) (j : ℕ), j ≤ 8 →
    (low p (border d g x j) (rightSum (family d f x r) j):ℝ) ≤ μ*cap d t (x.length+1)*ρ^r ∧
    (high p (border d g x j) (leftSum (family d f x r) j):ℝ) ≤ μ*cap d t (x.length+1)*ρ^r

structure Sharp (d t : ℕ) (f : State n) : Prop where
  even : ∀ x : Node, Active d t (x.length+1) → ∀ r, Tests d t t (2*r) f x
  odd : Step d t → ∀ x : Node, Active d (t+1) (x.length+1) → ∀ r, Tests d t (t+1) (2*r+1) f x

theorem low_mono (p : Input n) (M : Data n) (h : a ≤ b) : low p a M ≤ low p b M := by
  induction M using Multiset.induction_on with
  | empty => exact le_rfl
  | cons x M ih =>
    rw [← Multiset.singleton_add,low_add,low_add,low_single,low_single]
    split_ifs <;> omega

theorem high_anti (p : Input n) (M : Data n) (h : a ≤ b) : high p b M ≤ high p a M := by
  have h₁ := low_high p a M
  have h₂ := low_high p b M
  have := low_mono p M h
  omega

theorem Tests.zero (he : ∀ i, family d f x r i = 0) : Tests d t g r f x := by
  intro p j _
  simp only [leftSum,rightSum,he,sum_const_zero,low_zero,high_zero,Nat.cast_zero,and_self]
  exact mul_nonneg (mul_nonneg mu_pos.le (Nat.cast_nonneg _)) (pow_nonneg rho_pos.le _)

theorem Tests.shift (h : Window d t) (h' : Window d (t+2)) (ha : Active d t (x.length+1))
    (hb : Active d (t+2) (x.length+1)) (ht : Tests d t t r f x) : Tests d t (t+2) r f x := by
  have hl := edge_decrease (x := 0::x) h h' ha hb 0 (Or.inl rfl)
  have hu := edge_decrease (x := 7::x) h h' ha hb 7 (Or.inr rfl)
  intro p j hj
  obtain ⟨hu',hv'⟩ := ht p j hj
  constructor
  · apply le_trans _ hu'
    by_cases he : j = 8
    · simp [he,rightSum]
    apply Nat.cast_le.mpr
    apply low_mono
    simp only [border,if_neg he]
    split <;> omega
  · apply le_trans _ hv'
    by_cases he : j = 0
    · simp [he,leftSum]
    apply Nat.cast_le.mpr
    apply high_anti
    simp only [border,if_neg he]
    split <;> omega

theorem Play.raise (q : Play d t f o) (st : Stock d t f) (h : Step d t)
    (hp : t%2 = (x.length+1+r)%2) (hc : cap d t (x.length+1) = 4*cap d (t+1) (x.length+1))
    (ha : Tests d t g r f x) (hz : Tests d t g (r+2) f x) :
    Tests d (t+1) g (r+1) (move o) x := by
  intro p j hj
  obtain ⟨hl,hu⟩ := ha p j hj
  obtain ⟨hl',hu'⟩ := hz p j hj
  exact ⟨q.group_tail st h hp hc (after 8 j) false p _ hl hl',
    q.group_tail st h hp hc (before 8 j) true p _ hu hu'⟩

theorem Play.positive_even (q : Play d t f o) (st : Stock d t f) (h : Step d t)
    (sh : Sharp d t f) (ha : Active d (t+1) (x.length+1)) (r : ℕ) :
    Tests d (t+1) (t+1) (2*(r+1)) (move o) x := by
  have hh := sh.odd h x ha
  rw [show 2*(r+1) = 2*r+1+1 by omega]
  exact q.raise st h (by unfold Active at ha; omega) (next_cap ha) (hh r)
    (by rw [show 2*r+1+2 = 2*(r+1)+1 by omega]; exact hh _)

theorem Play.odd (q : Play d t f o) (st : Stock d t f) (h : Step d t)
    (sh : Sharp d t f) (h' : Step d (t+1)) (x : Node) (ha : Active d (t+2) (x.length+1))
    (r : ℕ) : Tests d (t+1) (t+2) (2*r+1) (move o) x := by
  have hold (k : ℕ) : Tests d t (t+2) (2*k) f x := by
    by_cases hb : Active d t (x.length+1)
    · exact Tests.shift h.toWindow h'.next hb ha (sh.even x hb k)
    have he := new_level_empty d t _ h.start ha hb
    exact Tests.zero fun i => st.support.empty_tail (x := i::x) (by rw [List.length_cons]; omega) _
  exact q.raise st h (by unfold Active at ha; omega) (odd_cap ha) (hold r)
    (by rw [show 2*r+2 = 2*(r+1) by omega]; exact hold _)

theorem Sharp.pending (sh : Sharp d t f) (st : Stock d t f) (h : Step d t)
    (ha : Active d (t+1) (x.length+1)) (p : Input n) (j : ℕ) (hj : j ≤ 8) :
    (low p (border d (t+1) x j) (rightSum (family d f x 0) j):ℝ) ≤ μ*cap d t (x.length+1)*ρ ∧
    (high p (border d (t+1) x j) (leftSum (family d f x 0) j):ℝ) ≤ μ*cap d t (x.length+1)*ρ := by
  have he : family d f x 1 = family d f x 0 := by
    funext i
    exact (inactive_tail st h.toWindow (x := i::x)
      (by rw [List.length_cons]; unfold Active at *; omega)).symm
  simpa only [mul_zero,zero_add,he,pow_one] using sh.odd h x ha 0 p j hj

theorem Play.quiet (q : Play d t f o) (st : Stock d t f) (h : Step d t)
    (sh : Sharp d t f) (ha : Active d (t+1) (x.length+1)) (hn : ¬Splits d t x.length) :
    Tests d (t+1) (t+1) 0 (move o) x := by
  intro p j hj
  obtain ⟨hl,hu⟩ := sh.pending st h ha p j hj
  have hc := next_cap ha
  rw [hc,Nat.cast_mul,Nat.cast_ofNat] at hl hu
  have he (s : Finset Digit) (rev : Bool) :
      mark rev p (border d (t+1) x j) (∑ i ∈ s, family d (move o) x 0 i) =
      mark rev p (border d (t+1) x j) (∑ i ∈ s, family d f x 0 i) := by
    have hh := q.enter_group st h (x := x) (by unfold Active at ha; omega) s rev p (border d (t+1) x j)
    rw [sum_eq_zero (f := (o x).dn) (fun i _ => (q x).shut hn i),mark_zero,add_zero] at hh
    exact hh
  have hk : μ*(4*cap d (t+1) (x.length+1))*ρ ≤ μ*(cap d (t+1) (x.length+1):ℝ) := by
    unfold μ ρ; linarith [Nat.cast_nonneg (α := ℝ) (cap d (t+1) (x.length+1))]
  rw [pow_zero,mul_one]
  have h1 : low p (border d (t+1) x j) (rightSum (family d (move o) x 0) j) =
      low p (border d (t+1) x j) (rightSum (family d f x 0) j) := he (after 8 j) false
  have h2 : high p (border d (t+1) x j) (leftSum (family d (move o) x 0) j) =
      high p (border d (t+1) x j) (leftSum (family d f x 0) j) := he (before 8 j) true
  rw [h1,h2]
  exact ⟨hl.trans hk,hu.trans hk⟩

end
end AKS701.Tree
