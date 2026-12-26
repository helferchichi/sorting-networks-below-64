import AKS701.Storage

/-! Rank counts on entire subtrees. A positive tail level is obtained by
peeling one generation. The fringe inequality is needed only at the
boundary of the tail and is applied before summation over the senders. -/
namespace AKS701.Tree
open Circuit Finset Cut
noncomputable section
variable {n d t b r : ℕ} {f : State n} {o : Outputs n} {x : Node}

def mark (rev : Bool) (p : Input n) (b : ℕ) : Data n → ℕ :=
  if rev then high p b else low p b

variable (rev : Bool) (p : Input n) (b : ℕ)
@[simp] theorem mark_zero : mark rev p b 0 = 0 := by cases rev <;> rfl
theorem mark_add (U V : Data n) : mark rev p b (U+V) = mark rev p b U + mark rev p b V := by
  cases rev
  · exact low_add _ _ _ _
  · exact high_add _ _ _ _
theorem mark_sum {ι : Type} (s : Finset ι) (U : ι → Data n) :
    mark rev p b (∑ i ∈ s, U i) = ∑ i ∈ s, mark rev p b (U i) := by
  cases rev
  · exact low_sum _ _ _ _
  · exact high_sum _ _ _ _

theorem mark_mono {U V : Data n} (h : U ≤ V) : mark rev p b U ≤ mark rev p b V := by
  obtain ⟨W,rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [mark_add]; omega

theorem mark_equal {A B : Bag n} (h : Build A B) :
    mark rev p b (erase A) = mark rev p b (erase B) := by
  cases rev
  · exact h.erase_low p b
  · exact h.erase_high p b

variable {rev p b}

theorem Play.node (q : Play d t f o) (x : Node) (rev : Bool) (p : Input n) (b : ℕ) :
    mark rev p b (f x).live = mark rev p b (o x).all := by
  simpa only [localBag,Cell.erase_times,erase_stamp] using mark_equal rev p b (q x).build

theorem Play.mark_enter (q : Play d t f o) (st : Stock d t f) (h : Step d t)
    (ho : ¬Active d t x.length) (rev : Bool) (p : Input n) (b : ℕ) :
    mark rev p b (heap d (move o) x) = mark rev p b (heap d f x) + mark rev p b (incoming o x) := by
  have he := mark_equal rev p b (q.subbuild st h x)
  rw [erase_add,erase_add,erase_bank,erase_bank,erase_stamp,erase_stamp,q.up_off st ho,
    add_zero,mark_add] at he
  exact he.symm

theorem Play.enter_group (q : Play d t f o) (st : Stock d t f) (h : Step d t)
    (hp : t%2 = x.length%2) (s : Finset Digit) (rev : Bool) (p : Input n) (b : ℕ) :
    mark rev p b (∑ i ∈ s, heap d (move o) (i::x)) =
      mark rev p b (∑ i ∈ s, heap d f (i::x)) + mark rev p b (∑ i ∈ s, (o x).dn i) := by
  rw [mark_sum,mark_sum,mark_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => q.mark_enter st h
    (by unfold Active; rw [List.length_cons]; omega) rev p b

theorem inactive_tail (st : Stock d t f) (h : Window d t) (ho : ¬Active d t x.length) :
    heap d f x = tail d f 1 x := by
  rw [heap_eq h st.support,st.support _ ho,Cell.nil_live,zero_add]; rfl

theorem Play.escape (q : Play d t f o) (hx : 0 < x.length)
    (rev : Bool) (p : Input n) (b : ℕ) :
    Sender (cap d t x.length) (mark rev p b (f x).live) (mark rev p b (o x).down) := by
  rw [q.node x rev p b]
  by_cases hs : Splits d t x.length
  · by_cases hf : fringe d t x.length = 0
    · refine Or.inr (Or.inl ⟨by exact_mod_cast fringe_zero hs.1 hx hf,?_⟩)
      rw [Out.all,mark_add]; omega
    · have he := ((q x).split hs).escape p b
      rw [limit,if_neg hf] at he
      right; right
      cases rev
      · exact he.1
      · exact he.2
  · left
    rw [Out.down,sum_eq_zero (fun i _ => (q x).shut hs i),mark_zero]

/-- The middle value is the deeper old tail, not a second copy of the
entire old group. -/
def Transfer (c : ℝ) (a z w : ℕ) : Prop := (a:ℝ) ≤ μ*c → (w:ℝ) ≤ z + ε*a

theorem transfer_sum {c : ℝ} {ι : Type} (s : Finset ι) {a z w : ι → ℕ}
    (h : ∀ i, Transfer c (a i) (z i) (w i)) :
    Transfer c (∑ i ∈ s, a i) (∑ i ∈ s, z i) (∑ i ∈ s, w i) := by
  intro ha
  have he (i) (hi : i ∈ s) : (w i:ℝ) ≤ z i + ε*a i := by
    apply h
    exact (Nat.cast_le.mpr (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi)).trans ha
  rw [Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum he

theorem Play.transfer (q : Play d t f o) (st : Stock d t f) (h : Step d t)
    (hx : 0 < x.length) (hp : t%2 = (x.length+r)%2)
    (rev : Bool) (p : Input n) (b : ℕ) :
    Transfer (cap d t x.length) (mark rev p b (tail d f r x))
      (mark rev p b (tail d f (r+2) x)) (mark rev p b (tail d (move o) (r+1) x)) := by
  induction r generalizing x with
  | zero =>
    have he := q.enter_group st h (x := x) (by omega) univ rev p b
    have hc (i : Digit) := inactive_tail (x := i::x) st h.toWindow
      (by unfold Active; rw [List.length_cons]; omega)
    rw [show (∑ i : Digit, heap d f (i::x)) = tail d f 2 x by
      rw [tail]; exact sum_congr rfl fun i _ => hc i] at he
    intro ha
    have hl : mark rev p b (f x).live ≤ mark rev p b (tail d f 0 x) := by
      rw [tail,heap_eq h.toWindow st.support,mark_add]; omega
    have hv := (q.escape hx rev p b).apply ((Nat.cast_le.mpr hl).trans ha)
    have hw : mark rev p b (tail d (move o) 1 x) =
        mark rev p b (tail d f 2 x) + mark rev p b (o x).down := he
    rw [hw,Nat.cast_add]
    exact add_le_add le_rfl (hv.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) eps_pos.le))
  | succ r ih =>
    rw [tail,tail,tail,mark_sum,mark_sum,mark_sum]
    apply transfer_sum
    intro i ha
    apply ih (x := i::x) (by simp) (by rw [List.length_cons]; omega)
    exact ha.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (cap_mono d t (by simp : x.length ≤ (i::x).length))) mu_pos.le)

theorem Transfer.bound {a z w : ℕ} {c : ℝ} (ht : Transfer c a z w)
    (hc : 0 ≤ c) (ha : (a:ℝ) ≤ μ*c*ρ^r) (hz : (z:ℝ) ≤ μ*c*ρ^(r+2)) :
    (w:ℝ) ≤ μ*(c/4)*ρ^(r+1) := by
  have hmc := mul_nonneg mu_pos.le hc
  have hr := pow_le_one₀ rho_pos.le (show ρ ≤ 1 by norm_num [ρ]) (n := r)
  calc
    (w:ℝ) ≤ (z:ℝ) + ε*a := ht (ha.trans (mul_le_of_le_one_right hmc hr))
    _ ≤ μ*c*ρ^(r+2) + ε*(μ*c*ρ^r) := add_le_add hz (mul_le_mul_of_nonneg_left ha eps_pos.le)
    _ = μ*c*ρ^r * (ρ^2+ε) := by rw [pow_add]; ring
    _ ≤ μ*c*ρ^r * (ρ/4) := mul_le_mul_of_nonneg_left contraction (mul_nonneg hmc (pow_nonneg rho_pos.le _))
    _ = μ*(c/4)*ρ^(r+1) := by rw [pow_succ]; ring

theorem Play.group_tail (q : Play d t f o) (st : Stock d t f) (h : Step d t)
    (hp : t%2 = (x.length+1+r)%2) (hc : cap d t (x.length+1) = 4*cap d (t+1) (x.length+1))
    (s : Finset Digit) (rev : Bool) (p : Input n) (b : ℕ)
    (ha : (mark rev p b (∑ i ∈ s, tail d f r (i::x)):ℝ) ≤ μ*cap d t (x.length+1)*ρ^r)
    (hz : (mark rev p b (∑ i ∈ s, tail d f (r+2) (i::x)):ℝ) ≤ μ*cap d t (x.length+1)*ρ^(r+2)) :
    (mark rev p b (∑ i ∈ s, tail d (move o) (r+1) (i::x)):ℝ) ≤
      μ*cap d (t+1) (x.length+1)*ρ^(r+1) := by
  rw [mark_sum] at ha hz ⊢
  have he : Transfer (cap d t (x.length+1))
      (∑ i ∈ s, mark rev p b (tail d f r (i::x)))
      (∑ i ∈ s, mark rev p b (tail d f (r+2) (i::x)))
      (∑ i ∈ s, mark rev p b (tail d (move o) (r+1) (i::x))) :=
    transfer_sum s (fun i => q.transfer st h (x := i::x) (by simp) hp rev p b)
  have hh := he.bound (by positivity) ha hz
  rwa [hc,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at hh

end
end AKS701.Tree
