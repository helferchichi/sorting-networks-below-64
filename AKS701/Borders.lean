import AKS701.Tests

/-! Endpoints, rank Lipschitz bounds, and the exact cut identity. -/
namespace AKS701.Tree
open Circuit Finset Cut
noncomputable section
variable {n d t a b j : ℕ} {f : State n} {o : Outputs n} {x : Node}

theorem border_lower (d t : ℕ) (x : Node) (i : Digit) :
    border d t x i.val = lower d t (i::x) := by
  have hi : i.val ≠ 8 := by omega
  rw [border,lower,base,if_neg hi,Nat.sub_zero]
  by_cases h : i = 0
  · subst i; simp
  · rw [if_neg (by exact fun h' => h (Fin.ext h')),edge,if_neg (by tauto)]

theorem border_upper (d t : ℕ) (x : Node) (i : Digit) :
    border d t x (i.val+1) = upper d t (i::x) := by
  rw [border,upper,base,List.length_cons,if_neg (by omega),Nat.add_zero,Nat.succ_mul,← Nat.add_assoc]
  by_cases h : i = 7
  · subst i; simp
  · have hi : i.val+1 ≠ 8 := by
      intro he; apply h; apply Fin.ext; change i.val = 7; omega
    rw [if_neg hi,edge,if_neg (by tauto)]

theorem Launched.low_root (hb : Launched d t f) (p : Input n) (b : ℕ) :
    low p b (heap d f []) = min b n := by
  have he := Build.erase_low hb p b
  rw [erase_stamp,erase_bank,input_low] at he; exact he.symm

theorem Launched.unique (hb : Launched d t f) (st : Stock d t f) (h : Window d t)
    (x : Node) (p : Input n) (ha : a ≤ b) :
    low p b (heap d f x) ≤ low p a (heap d f x) + (b-a) ∧
    high p a (heap d f x) ≤ high p b (heap d f x) + (b-a) := by
  obtain ⟨M,hm⟩ := Multiset.le_iff_exists_add.mp (heap_le h st.support x)
  have hl := hb.low_root p a
  have hu := hb.low_root p b
  rw [hm,low_add] at hl hu
  have he := low_mono p M ha
  have hl' := low_high p a (heap d f x)
  have hu' := low_high p b (heap d f x)
  omega

theorem right_contains (X : Digit → Data n) (i : Digit) :
    X i ≤ rightSum X i.val :=
  single_le_sum (f := X) (fun _ _ => Multiset.zero_le _)
    (show i ∈ after 8 i.val by simp [after])
theorem left_contains (X : Digit → Data n) (i : Digit) :
    X i ≤ leftSum X (i.val+1) :=
  single_le_sum (f := X) (fun _ _ => Multiset.zero_le _)
    (show i ∈ before 8 (i.val+1) by simp [before])

theorem Sharp.outside (sh : Sharp d t f) (ha : Active d t x.length) (p : Input n) :
    (low p (lower d t x) (heap d f x):ℝ) ≤ μ*cap d t x.length ∧
    (high p (upper d t x) (heap d f x):ℝ) ≤ μ*cap d t x.length ∨ x = [] := by
  cases x with
  | nil => exact Or.inr rfl
  | cons i x =>
    left
    have ht := sh.even x ha 0 p
    have hl := (ht i.val i.isLt.le).1
    have hu := (ht (i.val+1) i.isLt).2
    rw [mul_zero,pow_zero,mul_one,border_lower] at hl
    rw [mul_zero,pow_zero,mul_one,border_upper] at hu
    exact ⟨(Nat.cast_le.mpr (mark_mono false p _ (right_contains _ i))).trans hl,
      (Nat.cast_le.mpr (mark_mono true p _ (left_contains _ i))).trans hu⟩

theorem Sharp.exterior {F : State (8^d)} (sh : Sharp d t F)
    (ha : Active d t x.length) (p : Input (8^d)) :
    (low p (lower d t x) (heap d F x):ℝ) ≤ μ*cap d t x.length ∧
    (high p (upper d t x) (heap d F x):ℝ) ≤ μ*cap d t x.length := by
  rcases sh.outside ha p with e|rfl
  · exact e
  have hl : low p 0 (heap d F []) = 0 := Multiset.countP_eq_zero.mpr (fun _ _ => Nat.not_lt_zero _)
  have hu : high p (8^d) (heap d F []) = 0 :=
    Multiset.countP_eq_zero.mpr (fun a _ => (a p).isLt.not_ge)
  have hr : upper d t [] = 8^d := by simp [upper,base,edge,span]
  rw [hr,show lower d t [] = 0 from rfl,hl,hu,Nat.cast_zero]
  exact ⟨mul_nonneg mu_pos.le (Nat.cast_nonneg _),mul_nonneg mu_pos.le (Nat.cast_nonneg _)⟩

theorem Stock.length (st : Stock d t f) (ha : Active d t x.length) :
    lower d t x + (heap d f x).card = upper d t x := by
  have he := st.cover x ha
  unfold gap at he
  unfold lower upper
  omega

theorem Play.geometry (q : Play d t f o) (st : Stock d t f) (h : Step d t)
    (hs : Splits d t x.length) (hj : j ≤ 8) :
    lower d t x + (fringe d t x.length + (leftSum (o x).dn j).card)
      + (leftSum (family d f x 0) j).card = border d (t+1) x j := by
  have he (i : Digit) : (family d f x 0 i).card + ((o x).dn i).card + gap d (t+1) (i::x) =
      span d (x.length+1) := by
    rw [((q x).split hs).size]; exact st.fill h hs i
  have hv := sum_congr (s₁ := before 8 j) rfl (fun i _ => he i)
  rw [sum_add_distrib,sum_add_distrib,sum_const,before_card hj,smul_eq_mul,
    ← Multiset.card_sum,← Multiset.card_sum] at hv
  have hg := gap_prefix hs.1 hj
  unfold leftSum at hg ⊢
  rw [hg] at hv
  rw [border,lower,edge_send hs.1,edge_send hs.1,if_pos rfl,if_pos rfl]
  split_ifs at * <;> omega

theorem heap_decomp (st : Stock d t f) (h : Window d t) (x : Node) (j : ℕ) :
    heap d f x = (f x).live + (leftSum (family d f x 0) j + rightSum (family d f x 0) j) := by
  rw [sides,heap_eq h st.support x]; rfl

theorem Play.blocks (q : Play d t f o) (hs : Splits d t x.length) (j : ℕ) :
    fringe d t x.length + (leftSum (o x).dn j).card +
      (fringe d t x.length + (rightSum (o x).dn j).card) = (f x).live.card := by
  rw [← q.size x,Out.all,Multiset.card_add,((q x).split hs).upSize,Out.down,← sides (o x).dn j,
    Multiset.card_add]
  omega

end
end AKS701.Tree
