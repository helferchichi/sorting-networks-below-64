import AKS701.LawCounts

/-! A conditional-expectation comparison for a uniform shuffle.
The majorant need only dominate the cost at the prescribed weight.
All spaces here are finite, including those of permutations. -/
namespace AKS701.Law
open Finset Real
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {A B : Type} [Fintype A] [Fintype B]
set_option linter.unusedSectionVars false

@[simp] theorem mem_marks (x : Bits A) (i : A) : i ∈ marks x ↔ x i = true := by simp [marks]

def badge (A : Type) [Fintype A] : Bits A ≃ Finset A where
  toFun := marks
  invFun := fun s i => decide (i ∈ s)
  left_inv x := by ext; simp
  right_inv s := by ext; simp

theorem weight_card [DecidableEq A] (k : ℕ) : #{x : Bits A | num x = k} = (Fintype.card A).choose k := by
  rw [← card_univ,← card_powersetCard]
  apply card_equiv (badge A)
  intro x
  simp [badge,num,mem_powersetCard]

def bitMap (e : B ≃ A) : Bits A ≃ Bits B where
  toFun := fun x => x ∘ e
  invFun := fun y => y ∘ e.symm
  left_inv x := by ext; simp
  right_inv x := by ext; simp

theorem num_sum (x : Bits A) : (num x:ℝ) = ∑ i, if x i then (1:ℝ) else 0 := by
  simp [num,marks]

theorem num_map (x : Bits A) (e : B ≃ A) : num (x ∘ e) = num x := by
  apply Nat.cast_injective (R := ℝ)
  rw [num_sum,num_sum]
  exact Equiv.sum_comp e (fun i => if x i then (1:ℝ) else 0)

theorem dens_map (x : Bits A) (e : B ≃ A) : dens (x ∘ e) = dens x := by
  rw [dens,dens,num_map,N,N,Fintype.card_congr e]

theorem exists_perm {x y : Bits A} (h : num x = num y) : ∃ e : Equiv.Perm A, x ∘ e = y := by
  have hc : Fintype.card {i // i ∈ marks y} = Fintype.card {i // i ∈ marks x} := by
    simp only [Fintype.card_coe]; exact h.symm
  let e := Fintype.equivOfCardEq hc
  refine ⟨e.extendSubtype,?_⟩
  funext i
  by_cases hi : i ∈ marks y
  · exact ((mem_marks _ _).mp (e.extendSubtype_mem _ hi)).trans ((mem_marks _ _).mp hi).symm
  · have hy := e.extendSubtype_not_mem _ hi
    simp only [mem_marks,Bool.not_eq_true] at hi hy
    exact hy.trans hi.symm

theorem uniform [DecidableEq A] {x y : Bits A} (h : num x = num y) (f : Bits A → ℝ) :
    (𝔼 e : Equiv.Perm A, f (x ∘ e)) = 𝔼 e : Equiv.Perm A, f (y ∘ e) := by
  obtain ⟨u,rfl⟩ := exists_perm h
  symm
  exact Fintype.expect_equiv (Equiv.mulLeft u) _ _ (fun _ => rfl)

theorem exp_h {k : ℕ} {t r : ℝ} (ht : 0 < t) (he : t*r = k) :
    exp (-(t*h r)) = r^k := by
  rcases k.eq_zero_or_pos with h0|h0
  · subst k
    rw [Nat.cast_zero] at he
    rw [(mul_eq_zero.mp he).resolve_left ht.ne']; simp [h]
  have hr : 0 < r := pos_of_mul_pos_right (he.symm ▸ (show (0:ℝ) < k by positivity)) ht.le
  rw [show -(t*h r) = (k:ℝ)*log r by rw [← he,h]; ring,exp_nat_mul,exp_log hr]

theorem prob_dens [Nonempty A] (x : Bits A) :
    prob (dens x) x = exp (-(N A * H (dens x))) := by
  have he : N A * (1-dens x) = (↑(Fintype.card A-num x):ℝ) := by
    rw [Nat.cast_sub (num_le x),mul_sub,mul_one,dens_eq]; rfl
  rw [prob_factor,H,mul_add,neg_add,exp_add,exp_h (Npos A) (dens_eq x),exp_h (Npos A) he]

theorem shuffle_le [DecidableEq A] (x : Bits A) (f g : Bits A → ℝ) (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y)
    (h : ∀ y, num y = num x → prob (dens x) y * f y ≤ g y) :
    (𝔼 e : Equiv.Perm A, f (x ∘ e)) ≤ (N A+1)*∑ y, g y := by
  let S := univ.filter (fun y : Bits A => num y = num x)
  have hs : 1 ≤ (N A+1)*((#S:ℝ) * prob (dens x) x) := by
    dsimp only [S]
    rw [weight_card,prob_factor,← mul_assoc]
    simpa only [term,N,mul_assoc] using mode_bound (num_le x) (dens_valid x) (dens_eq x)
  have he (e : Equiv.Perm A) : ∑ y ∈ S, prob (dens x) x * f (y ∘ e) ≤ ∑ y, g y := by
    calc
      _ ≤ ∑ y ∈ S, g (y ∘ e) := by
        apply sum_le_sum; intro y hy
        have h' := (mem_filter.mp hy).2
        have hw := (num_map y e).trans h'
        convert h (y ∘ e) hw using 2
        rw [prob_factor,prob_factor,hw]
      _ ≤ ∑ y, g (y ∘ e) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hg _)
      _ = _ := Equiv.sum_comp (bitMap e) g
  have hsum := expect_le univ_nonempty (fun e _ => he e)
  rw [expect_sum_comm] at hsum
  have ha : (𝔼 e : Equiv.Perm A, f (x ∘ e)) ≤
      ((N A+1)*((#S:ℝ)*prob (dens x) x))*(𝔼 e : Equiv.Perm A, f (x ∘ e)) :=
    le_mul_of_one_le_left (expect_nonneg (fun _ _ => hf _)) hs
  apply ha.trans
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith [Nnonneg A])
  apply le_trans _ hsum
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum; intro y hy
  rw [← mul_expect,uniform (show num y = num x from (mem_filter.mp hy).2) f]

theorem shuffle_prob [DecidableEq A] (x : Bits A) (f : Bits A → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (𝔼 e : Equiv.Perm A, f (x ∘ e)) ≤ (N A+1)*av (dens x) f :=
  shuffle_le _ _ _ hf (fun y => mul_nonneg (prob_nonneg (dens_valid x) _) (hf y)) (by intros; rfl)

/-- The optimal product law depends on the type. One unit of total
mass per type suffices, with no dependence on the alphabet size here. -/
theorem type_bound (tag : A → B) (f : A → ℝ)
    (h : ∀ x, ∃ g : A → ℝ, (∀ y, 0 ≤ g y) ∧ (∑ y, g y) = 1 ∧ ∀ y, tag y = tag x → f y = g y) :
    ∑ y, f y ≤ N B := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := tag) (fun _ _ => mem_univ _)]
  apply le_trans (b := ∑ _ : B, (1:ℝ))
  · apply sum_le_sum; intro b _
    by_cases hh : ∃ x, tag x = b
    · obtain ⟨x,rfl⟩ := hh
      obtain ⟨g,hg,he,ha⟩ := h x
      rw [sum_congr rfl (g := g) (fun y hy => ha y (mem_filter.mp hy).2),← he]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hg _)
    · push Not at hh; simp [hh]
  · simp [N]

def wt (x : Bits A) : Fin (Fintype.card A+1) := ⟨num x,Nat.lt_succ_of_le (num_le x)⟩

theorem mass_leaf [DecidableEq A] [Nonempty A] :
    ∑ x : Bits A, exp (-(N A*H (dens x))) ≤ N A+1 := by
  have h := type_bound (wt (A := A)) (fun x => exp (-(N A*H (dens x)))) (by
    intro x
    refine ⟨prob (dens x),prob_nonneg (dens_valid x),prob_total _,?_⟩
    intro y hy
    have hw : num y = num x := congrArg Fin.val hy
    dsimp only
    rw [← prob_dens,show dens y = dens x by rw [dens,dens,hw]])
  simpa [N] using h
end
end AKS701.Law
