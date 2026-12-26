import AKS701.WaveStorage

/-! Rank counts on entire subtrees. A positive tail level is obtained by
peeling one generation. The fringe inequality is needed only at the
boundary of the tail and is applied before summation over the senders. -/
namespace AKS701.Wave
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Param}
variable {n d t b r : ℕ} {f : State Z n} {o : Outputs Z n} {x : Node Z}

theorem Play.node (q : Play d t f o) (x : Node Z) (rev : Bool) (p : Input n) (b : ℕ) :
    Tree.mark rev p b (f x).live = Tree.mark rev p b (o x).all := by
  simpa only [localBag,Cell.erase_times,erase_stamp] using Tree.mark_equal rev p b (q x).build

theorem Play.mark_enter (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (ho : ¬On Z d t x.length) (rev : Bool) (p : Input n) (b : ℕ) :
    Tree.mark rev p b (heap d (move o) x) = Tree.mark rev p b (heap d f x) + Tree.mark rev p b (incoming o x) := by
  have he := Tree.mark_equal rev p b (q.subbuild st h x)
  rw [erase_add,erase_add,erase_bank,erase_bank,erase_stamp,erase_stamp,q.up_off st ho,
    add_zero,Tree.mark_add] at he
  exact he.symm

theorem Play.enter_group (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (hp : t%2 = x.length%2) (s : Finset (Fin Z.b)) (rev : Bool) (p : Input n) (b : ℕ) :
    Tree.mark rev p b (∑ i ∈ s, heap d (move o) (i::x)) =
      Tree.mark rev p b (∑ i ∈ s, heap d f (i::x)) + Tree.mark rev p b (∑ i ∈ s, (o x).dn i) := by
  rw [Tree.mark_sum,Tree.mark_sum,Tree.mark_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => q.mark_enter st h
    (by unfold On; rw [List.length_cons]; omega) rev p b

theorem inactive_tail (st : Stock d t f) (h : Window Z d t) (ho : ¬On Z d t x.length) :
    heap d f x = tail d f 1 x := by
  rw [heap_eq h st.support,st.support _ ho,Cell.nil_live,zero_add]; rfl

theorem Play.escape (q : Play d t f o) (hx : 0 < x.length)
    (rev : Bool) (p : Input n) (b : ℕ) :
    (Tree.mark rev p b (f x).live:ℝ) ≤ Z.mu*cap Z d t x.length →
    (Tree.mark rev p b (o x).down:ℝ) ≤ Z.eps*Tree.mark rev p b (f x).live := by
  rw [q.node x rev p b]
  intro hm
  have := Z.eps_pos
  by_cases hs : Splits Z d t x.length
  · by_cases hf : fringe Z d t x.length = 0
    · have he := Z.tiny (fringe_zero hs.1 hx hf) hm
      rw [Out.all,Tree.mark_add] at he
      rw [show Tree.mark rev p b (o x).down = 0 by omega, Nat.cast_zero]
      positivity
    · have he := ((q x).split hs).escape (Nat.pos_of_ne_zero hf) p b
      cases rev
      · exact he.1 hm
      · exact he.2 hm
  · rw [Out.down,sum_eq_zero (fun i _ => (q x).shut hs i),Tree.mark_zero,Nat.cast_zero]
    positivity

/-- The middle value is the deeper old tail, not a second copy of the
entire old group. -/
def Transfer (Z : Param) (c : ℝ) (a z w : ℕ) : Prop := (a:ℝ) ≤ Z.mu*c → (w:ℝ) ≤ z + Z.eps*a

theorem transfer_sum {c : ℝ} {ι : Type} (s : Finset ι) {a z w : ι → ℕ}
    (h : ∀ i, Transfer Z c (a i) (z i) (w i)) :
    Transfer Z c (∑ i ∈ s, a i) (∑ i ∈ s, z i) (∑ i ∈ s, w i) := by
  intro ha
  have he (i) (hi : i ∈ s) : (w i:ℝ) ≤ z i + Z.eps*a i := by
    apply h
    exact (Nat.cast_le.mpr (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi)).trans ha
  rw [Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum he

theorem Play.transfer (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (hx : 0 < x.length) (hp : t%2 = (x.length+r)%2)
    (rev : Bool) (p : Input n) (b : ℕ) :
    Transfer Z (cap Z d t x.length) (Tree.mark rev p b (tail d f r x))
      (Tree.mark rev p b (tail d f (r+2) x)) (Tree.mark rev p b (tail d (move o) (r+1) x)) := by
  induction r generalizing x with
  | zero =>
    have he := q.enter_group st h (x := x) (by omega) univ rev p b
    have hc (i : Fin Z.b) := inactive_tail (x := i::x) st h.toWindow
      (by unfold On; rw [List.length_cons]; omega)
    rw [show (∑ i : Fin Z.b, heap d f (i::x)) = tail d f 2 x by
      rw [tail]; exact sum_congr rfl fun i _ => hc i] at he
    intro ha
    have hl : Tree.mark rev p b (f x).live ≤ Tree.mark rev p b (tail d f 0 x) := by
      rw [tail,heap_eq h.toWindow st.support,Tree.mark_add]; omega
    have hv := q.escape hx rev p b ((Nat.cast_le.mpr hl).trans ha)
    have hw : Tree.mark rev p b (tail d (move o) 1 x) =
        Tree.mark rev p b (tail d f 2 x) + Tree.mark rev p b (o x).down := he
    rw [hw,Nat.cast_add]
    exact add_le_add le_rfl (hv.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) Z.eps_pos.le))
  | succ r ih =>
    rw [tail,tail,tail,Tree.mark_sum,Tree.mark_sum,Tree.mark_sum]
    apply transfer_sum
    intro i ha
    apply ih (x := i::x) (by simp) (by rw [List.length_cons]; omega)
    exact ha.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (cap_mono Z d t (by simp : x.length ≤ (i::x).length))) Z.mu_pos.le)

theorem Transfer.bound {a z w : ℕ} {c : ℝ} (ht : Transfer Z c a z w)
    (hc : 0 ≤ c) (ha : (a:ℝ) ≤ Z.mu*c*Z.rho^r) (hz : (z:ℝ) ≤ Z.mu*c*Z.rho^(r+2)) :
    (w:ℝ) ≤ Z.mu*(c/Z.r)*Z.rho^(r+1) := by
  have hmc := mul_nonneg Z.mu_pos.le hc
  have hr := pow_le_one₀ Z.rho_pos.le Z.rho_le (n := r)
  calc
    (w:ℝ) ≤ (z:ℝ) + Z.eps*a := ht (ha.trans (mul_le_of_le_one_right hmc hr))
    _ ≤ Z.mu*c*Z.rho^(r+2) + Z.eps*(Z.mu*c*Z.rho^r) := add_le_add hz (mul_le_mul_of_nonneg_left ha Z.eps_pos.le)
    _ = Z.mu*c*Z.rho^r * (Z.rho^2+Z.eps) := by rw [pow_add]; ring
    _ ≤ Z.mu*c*Z.rho^r * (Z.rho/Z.r) := mul_le_mul_of_nonneg_left Z.contraction (mul_nonneg hmc (pow_nonneg Z.rho_pos.le _))
    _ = Z.mu*(c/Z.r)*Z.rho^(r+1) := by rw [pow_succ]; ring

theorem Play.group_tail (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (hp : t%2 = (x.length+1+r)%2) (hc : cap Z d t (x.length+1) = Z.r*cap Z d (t+1) (x.length+1))
    (s : Finset (Fin Z.b)) (rev : Bool) (p : Input n) (b : ℕ)
    (ha : (Tree.mark rev p b (∑ i ∈ s, tail d f r (i::x)):ℝ) ≤ Z.mu*cap Z d t (x.length+1)*Z.rho^r)
    (hz : (Tree.mark rev p b (∑ i ∈ s, tail d f (r+2) (i::x)):ℝ) ≤ Z.mu*cap Z d t (x.length+1)*Z.rho^(r+2)) :
    (Tree.mark rev p b (∑ i ∈ s, tail d (move o) (r+1) (i::x)):ℝ) ≤
      Z.mu*cap Z d (t+1) (x.length+1)*Z.rho^(r+1) := by
  rw [Tree.mark_sum] at ha hz ⊢
  have he : Transfer Z (cap Z d t (x.length+1))
      (∑ i ∈ s, Tree.mark rev p b (tail d f r (i::x)))
      (∑ i ∈ s, Tree.mark rev p b (tail d f (r+2) (i::x)))
      (∑ i ∈ s, Tree.mark rev p b (tail d (move o) (r+1) (i::x))) :=
    transfer_sum s (fun i => q.transfer st h (x := i::x) (by simp) hp rev p b)
  have hh := he.bound (by positivity) ha hz
  rwa [hc,Nat.cast_mul,mul_div_cancel_left₀ _ Z.real_r.ne'] at hh

end
end AKS701.Wave
