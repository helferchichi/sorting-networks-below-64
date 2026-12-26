import AKS701.WaveTails

/-! Both sums of every sibling cut, including both exterior cuts. An
odd index uses the guards of the *upcoming* visit to the level. -/
namespace AKS701.Wave
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Param}
variable {n d t g r a b : ℕ} {f : State Z n} {o : Outputs Z n} {x : Node Z}

def family (d : ℕ) (f : State Z n) (x : Node Z) (r : ℕ) (i : Fin Z.b) := tail d f r (i::x)

def Tests (d t g r : ℕ) (f : State Z n) (x : Node Z) : Prop :=
  ∀ (p : Input n) (j : ℕ), j ≤ Z.b →
    (low p (border d g x j) (east (family d f x r) j):ℝ) ≤ Z.mu*cap Z d t (x.length+1)*Z.rho^r ∧
    (high p (border d g x j) (west (family d f x r) j):ℝ) ≤ Z.mu*cap Z d t (x.length+1)*Z.rho^r

structure Sharp (d t : ℕ) (f : State Z n) : Prop where
  even : ∀ x : Node Z, On Z d t (x.length+1) → ∀ r, Tests d t t (2*r) f x
  odd : Step Z d t → ∀ x : Node Z, On Z d (t+1) (x.length+1) → ∀ r, Tests d t (t+1) (2*r+1) f x

theorem Tests.zero (he : ∀ i, family d f x r i = 0) : Tests d t g r f x := by
  intro p j _
  simp only [west,east,he,sum_const_zero,low_zero,high_zero,Nat.cast_zero,and_self]
  exact mul_nonneg (mul_nonneg Z.mu_pos.le (Nat.cast_nonneg _)) (pow_nonneg Z.rho_pos.le _)

theorem Tests.shift (h : Window Z d t) (h' : Window Z d (t+2)) (ha : On Z d t (x.length+1))
    (hb : On Z d (t+2) (x.length+1)) (ht : Tests d t t r f x) : Tests d t (t+2) r f x := by
  have hl := edge_decrease (x := 0::x) h h' ha hb 0 (Or.inl rfl)
  have hu := edge_decrease (x := Z.hi::x) h h' ha hb Z.hi (Or.inr rfl)
  intro p j hj
  obtain ⟨hu',hv'⟩ := ht p j hj
  constructor
  · apply le_trans _ hu'
    by_cases he : j = Z.b
    · simp [he,east]
    apply Nat.cast_le.mpr
    apply Tree.low_mono
    simp only [border,if_neg he]
    split <;> omega
  · apply le_trans _ hv'
    by_cases he : j = 0
    · simp [he,west]
    apply Nat.cast_le.mpr
    apply Tree.high_anti
    simp only [border,if_neg he]
    split <;> omega

theorem Play.raise (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (hp : t%2 = (x.length+1+r)%2) (hc : cap Z d t (x.length+1) = Z.r*cap Z d (t+1) (x.length+1))
    (ha : Tests d t g r f x) (hz : Tests d t g (r+2) f x) :
    Tests d (t+1) g (r+1) (move o) x := by
  intro p j hj
  obtain ⟨hl,hu⟩ := ha p j hj
  obtain ⟨hl',hu'⟩ := hz p j hj
  exact ⟨q.group_tail st h hp hc (after Z.b j) false p _ hl hl',
    q.group_tail st h hp hc (before Z.b j) true p _ hu hu'⟩

theorem Play.positive_even (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (sh : Sharp d t f) (ha : On Z d (t+1) (x.length+1)) (r : ℕ) :
    Tests d (t+1) (t+1) (2*(r+1)) (move o) x := by
  have hh := sh.odd h x ha
  rw [show 2*(r+1) = 2*r+1+1 by omega]
  exact q.raise st h (by unfold On at ha; omega) (next_cap ha) (hh r)
    (by rw [show 2*r+1+2 = 2*(r+1)+1 by omega]; exact hh _)

theorem Play.odd (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (sh : Sharp d t f) (h' : Step Z d (t+1)) (x : Node Z) (ha : On Z d (t+2) (x.length+1))
    (r : ℕ) : Tests d (t+1) (t+2) (2*r+1) (move o) x := by
  have hold (k : ℕ) : Tests d t (t+2) (2*k) f x := by
    by_cases hb : On Z d t (x.length+1)
    · exact Tests.shift h.toWindow h'.next hb ha (sh.even x hb k)
    have he := new_level_empty h.start ha hb
    exact Tests.zero fun i => st.support.empty_tail (x := i::x) (by rw [List.length_cons]; omega) _
  exact q.raise st h (by unfold On at ha; omega) (odd_cap ha) (hold r)
    (by rw [show 2*r+2 = 2*(r+1) by omega]; exact hold _)

theorem Sharp.pending (sh : Sharp d t f) (st : Stock d t f) (h : Step Z d t)
    (ha : On Z d (t+1) (x.length+1)) (p : Input n) (j : ℕ) (hj : j ≤ Z.b) :
    (low p (border d (t+1) x j) (east (family d f x 0) j):ℝ) ≤ Z.mu*cap Z d t (x.length+1)*Z.rho ∧
    (high p (border d (t+1) x j) (west (family d f x 0) j):ℝ) ≤ Z.mu*cap Z d t (x.length+1)*Z.rho := by
  have he : family d f x 1 = family d f x 0 := by
    funext i
    exact (inactive_tail st h.toWindow (x := i::x)
      (by rw [List.length_cons]; unfold On at *; omega)).symm
  simpa only [mul_zero,zero_add,he,pow_one] using sh.odd h x ha 0 p j hj

theorem Play.quiet (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (sh : Sharp d t f) (ha : On Z d (t+1) (x.length+1)) (hn : ¬Splits Z d t x.length) :
    Tests d (t+1) (t+1) 0 (move o) x := by
  intro p j hj
  obtain ⟨hl,hu⟩ := sh.pending st h ha p j hj
  have hc := next_cap ha
  rw [hc,Nat.cast_mul] at hl hu
  have he (s : Finset (Fin Z.b)) (rev : Bool) :
      Tree.mark rev p (border d (t+1) x j) (∑ i ∈ s, family d (move o) x 0 i) =
      Tree.mark rev p (border d (t+1) x j) (∑ i ∈ s, family d f x 0 i) := by
    have hh := q.enter_group st h (x := x) (by unfold On at ha; omega) s rev p (border d (t+1) x j)
    rw [sum_eq_zero (f := (o x).dn) (fun i _ => (q x).shut hn i),Tree.mark_zero,add_zero] at hh
    exact hh
  have hk : Z.mu*((Z.r:ℝ)*cap Z d (t+1) (x.length+1))*Z.rho ≤ Z.mu*(cap Z d (t+1) (x.length+1):ℝ) := by
    exact Z.quiet _ (Nat.cast_nonneg _)
  rw [pow_zero,mul_one]
  have h1 : low p (border d (t+1) x j) (east (family d (move o) x 0) j) =
      low p (border d (t+1) x j) (east (family d f x 0) j) := he (after Z.b j) false
  have h2 : high p (border d (t+1) x j) (west (family d (move o) x 0) j) =
      high p (border d (t+1) x j) (west (family d f x 0) j) := he (before Z.b j) true
  rw [h1,h2]
  exact ⟨hl.trans hk,hu.trans hk⟩

end
end AKS701.Wave
