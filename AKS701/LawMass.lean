import AKS701.LawPairs

/-! Bottom-up construction. Sum exp(n(C-H)) over *all* input words.
At each node choose two fixed shuffles that preserve a small total
mass. The mixed orientations are charged once per subtree, not at
every layer on the same path. -/
namespace AKS701.Law
open Finset Real
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
def mass (C : Bits A → ℝ) := ∑ x, exp (N A * (C x - H (dens x)))
def branch (C : Bits A → ℝ) (u v : Equiv.Perm A) (x : Duo A) : ℝ :=
  I (dens x) (spread x) + (C (lo x ∘ u)+C (hi x ∘ v))/2

theorem moment_shuffled (C : Bits A → ℝ) (x : Bits A) :
    (𝔼 u : Equiv.Perm A, exp (N A*C (x ∘ u))) ≤ (N A+1)*mass C := by
  apply shuffle_le x (fun y => exp (N A*C y)) _ (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
  intro y hy
  rw [show dens x = dens y by rw [dens,dens,hy],prob_dens,← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem factor (C : Bits A → ℝ) (u v : Equiv.Perm A) (x : Duo A) :
    exp (N (Bool × A)*(branch C u v x-H (dens x))) =
    exp (-(N A * J (dens x) (spread x))) *
      (exp (N A*C (lo x ∘ u)) * exp (N A*C (hi x ∘ v))) := by
  rw [Ntwo,branch,I,← exp_add,← exp_add]
  congr 1; ring

theorem mass_expect (C : Bits A → ℝ) :
    (𝔼 u : Equiv.Perm A, 𝔼 v : Equiv.Perm A, mass (branch C u v)) ≤
      (N A+1)^4*(mass C)^2 := by
  have he (x : Duo A) :
      (𝔼 u : Equiv.Perm A, 𝔼 v : Equiv.Perm A,
        exp (N (Bool × A)*(branch C u v x-H (dens x)))) ≤
      exp (-(N A*J (dens x) (spread x)))*((N A+1)*mass C)^2 := by
    simp_rw [factor,← mul_expect]
    rw [← expect_mul, sq]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact mul_le_mul (moment_shuffled C _) (moment_shuffled C _)
      (expect_nonneg (fun _ _ => (exp_pos _).le))
      (le_trans (expect_nonneg (fun _ _ => (exp_pos _).le)) (moment_shuffled C (lo x)))
  unfold mass at *
  simp_rw [expect_sum_comm]
  apply (sum_le_sum (s := univ) (fun x _ => he x)).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right mass_pairs (sq_nonneg _)).trans
  exact le_of_eq (by ring)

theorem min_expect {T : Type} [Fintype T] [Nonempty T] (f : T → ℝ) : ∃ t, f t ≤ 𝔼 i, f i := by
  obtain ⟨t,_,ht⟩ := exists_min_image univ f univ_nonempty
  exact ⟨t,le_expect univ_nonempty ht⟩

def Budget (C : Bits A → ℝ) (R η : ℝ) := mass C ≤ exp (N A*η-4*log (R+1))

theorem leaf_budget {R η : ℝ} (hn : N A ≤ R) (h : 5*log (R+1) ≤ N A*η) :
    Budget (A := A) (fun _ => 0) R η := by
  have hr := (Npos A).trans_le hn
  unfold Budget mass
  simp only [zero_sub,mul_neg]
  apply mass_leaf.trans
  apply (add_le_add_left hn 1).trans
  rw [← exp_log (show 0 < R+1 by positivity)] -- only use the base on the left
  rw [log_exp]
  apply exp_le_exp.mpr; linarith

theorem next_budget (C : Bits A → ℝ) {R η : ℝ} (hn : N A ≤ R) (h : Budget C R η) :
    ∃ u v : Equiv.Perm A, Budget (branch C u v) R η := by
  have hr := (Npos A).trans_le hn
  have hc : 0 ≤ mass C := sum_nonneg (fun _ _ => (exp_pos _).le)
  obtain ⟨u,hu⟩ := min_expect (fun u => 𝔼 v, mass (branch C u v))
  obtain ⟨v,hv⟩ := min_expect (fun v => mass (branch C u v))
  refine ⟨u,v,(hv.trans (hu.trans (mass_expect C))).trans ?_⟩
  have hb : N A+1 ≤ exp (log (R+1)) := by rw [exp_log (by positivity)]; linarith
  change mass C ≤ _ at h
  refine (mul_le_mul (pow_le_pow_left₀ (by linarith [Npos A]) hb 4)
    (pow_le_pow_left₀ hc h 2) (sq_nonneg _) (by positivity)).trans ?_
  rw [Ntwo,← exp_nat_mul,← exp_nat_mul,← exp_add]
  exact le_of_eq (congrArg exp (by push_cast; ring))

abbrev Mixed (x : Duo A) := {i // i ∈ marks (diff x)}
def orient (x : Duo A) (z : Bits (Mixed x)) : Duo A := fun i =>
  if h : i.2 ∈ marks (diff x) then
    if i.1 then !(z ⟨i.2,h⟩) else z ⟨i.2,h⟩
  else x i

theorem orient_inj (x : Duo A) : Function.Injective (orient x) := by
  intro f g h
  funext i
  have he := congrFun h (false,i.val)
  simpa [orient,i.property] using he

theorem orient_pair (x : Duo A) (z : Bits (Mixed x)) :
    lo (orient x z) = lo x ∧ hi (orient x z) = hi x := by
  suffices h : ∀ i, lo (orient x z) i = lo x i ∧ hi (orient x z) i = hi x i from
    ⟨funext (fun i => (h i).1),funext (fun i => (h i).2)⟩
  intro i
  by_cases h : i ∈ marks (diff x)
  · have he : x (false,i) ≠ x (true,i) := by simpa [diff] using (mem_marks (diff x) i).mp h
    simp only [lo,hi,orient,dif_pos h,Bool.false_eq_true,↓reduceIte]
    rcases Bool.eq_false_or_eq_true (x (false,i)) with h₁|h₁ <;>
      rcases Bool.eq_false_or_eq_true (x (true,i)) with h₂|h₂ <;>
      cases z ⟨i,h⟩ <;> simp_all
  · simp only [lo,hi,orient,dif_neg h,and_self]

theorem first_multiplicity (C : Bits A → ℝ) (u v : Equiv.Perm A) (x : Duo A) :
    exp (N (Bool × A)*(branch C u v x + spread x*log 2 - H (dens x))) ≤ mass (branch C u v) := by
  let f (y : Duo A) := exp (N (Bool × A)*(branch C u v y-H (dens y)))
  have h (z : Bits (Mixed x)) : f (orient x z) = f x := by
    obtain ⟨hl,hu⟩ := orient_pair x z
    obtain ⟨hp,hd⟩ := density_congr (congrArg num hl) (congrArg num hu)
    simp only [f,branch,hp,hd,hl,hu]
  have hs : (∑ z, f (orient x z)) ≤ mass (branch C u v) := by
    rw [← sum_image (orient_inj x).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)
  simp only [h,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat] at hs
  apply le_trans _ hs
  have he : exp (↑(num (diff x))*log 2) = 2^(num (diff x)) := by
    rw [exp_nat_mul,exp_log (by norm_num)]
  change _ ≤ 2^(num (diff x))*f x
  rw [← he]; dsimp only [f]; rw [← exp_add,Ntwo]
  exact le_of_eq (congrArg exp (by linear_combination log 2 * diff_dens x))

theorem entropy_budget {C : Bits A → ℝ} {u v : Equiv.Perm A} {R η : ℝ} (hr : 0 ≤ R)
    (h : Budget (branch C u v) R η) (x : Duo A) :
    branch C u v x + spread x*log 2 ≤ H (dens x)+η := by
  have hw := exp_le_exp.mp ((first_multiplicity C u v x).trans h)
  have hl : 0 ≤ log (R+1) := log_nonneg (by linarith)
  apply le_of_mul_le_mul_left _ (Npos (Bool × A))
  linarith
end
end AKS701.Law
