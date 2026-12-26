import AKS701.TwoCanonical
import AKS701.TwoShare

/-! A joint first moment for the ordinary and the canonical tilted mass.
One pair of fixed permutations is selected for all inputs, for both
estimates at once. -/
namespace AKS701.Law.Two
open Finset Real
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable {C E : Bits A → ℝ} {bad : Bool → Bits A → Finset A}

theorem sel_factor (C E : Bits A → ℝ) (bad : Bool → Bits A → Finset A)
    (u v : Equiv.Perm A) (x : Duo A) :
    selected C E bad u v x = exp (-(N A*J (dens x) (spread x))) *
      (piece C E bad false (lo x) (hi x) (price (1-dens x) (spread x)) u *
       piece C E bad true (hi x) (lo x) (price (dens x) (spread x)) v) := by
  by_cases hl : held bad false (lo x) (hi x) u
  · by_cases hr : held bad true (hi x) (lo x) v
    · simp only [selected,canonical,hl,hr,and_self,if_true,wtC,lifted,charge,piece,lock,boost,
        mul_one,Ntwo,branch,I,← exp_add]
      congr 1; ring
    simp [selected,canonical,hr,piece,lock]
  simp [selected,canonical,hl,piece,lock]

theorem Swaps.tilted_expect (S : Swaps C E bad) :
    (𝔼 u : Equiv.Perm A, 𝔼 v : Equiv.Perm A, tilted C E bad u v) ≤
      (N A+1)^6*(mass C)^2 := by
  have he (x : Duo A) :
      (𝔼 u : Equiv.Perm A, 𝔼 v : Equiv.Perm A, selected C E bad u v x) ≤
      exp (-(N A*J (dens x) (spread x)))*((N A+1)^2*mass C)^2 := by
    simp_rw [sel_factor,← mul_expect]
    rw [← expect_mul,sq (_ * mass C)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hl := S.piece_bound false _ _ (lower_price x)
    have hr := S.piece_bound true _ _ (upper_price x)
    exact mul_le_mul hl hr
      (expect_nonneg (fun _ _ => piece_nn _ _ _ _ _ _ _ _))
      (le_trans (expect_nonneg (fun _ _ => piece_nn _ _ _ _ _ _ _ _)) hl)
  unfold tilted
  simp_rw [expect_sum_comm]
  apply (sum_le_sum (s := univ) (fun x _ => he x)).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right mass_pairs (sq_nonneg _)).trans
  exact le_of_eq (by ring)

def Reserve (C : Bits A → ℝ) (R η : ℝ) := mass C ≤ exp (N A*η-7*log (R+1))
theorem initial {R η : ℝ} (hn : N A ≤ R) (h : 8*log (R+1) ≤ N A*η) :
    Reserve (A := A) (fun _ => 0) R η := by
  have hr := (Npos A).trans_le hn
  unfold Reserve mass
  simp only [zero_sub,mul_neg]
  apply mass_leaf.trans
  apply (add_le_add_left hn 1).trans
  rw [← exp_log (show 0 < R+1 by positivity),log_exp]
  apply exp_le_exp.mpr; linarith

theorem Swaps.choose {R η : ℝ} (S : Swaps C E bad) (hn : N A ≤ R) (h : Reserve C R η) :
    ∃ u v : Equiv.Perm A, Reserve (branch C u v) R η ∧
      ∀ x, lifted C E u v x + spread x*log 2 ≤ H (dens x)+η := by
  let F (u v : Equiv.Perm A) := mass (branch C u v)+tilted C E bad u v
  have hr := (Npos A).trans_le hn
  have he : (𝔼 u, 𝔼 v, F u v) ≤ (N A+1)^7*(mass C)^2 := by
    simp only [F,expect_add_distrib]
    apply (add_le_add (mass_expect C) S.tilted_expect).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h₁ : (N A+1)^4 ≤ (N A+1)^6 :=
      pow_le_pow_right₀ (by linarith [Npos A]) (by decide)
    rw [pow_succ _ 6]
    linarith only [h₁,mul_le_mul_of_nonneg_left (None A) (by positivity : 0 ≤ (N A+1)^6)]
  obtain ⟨u,hu⟩ := min_expect (fun u => 𝔼 v, F u v)
  obtain ⟨v,hv⟩ := min_expect (F u)
  have hc : 0 ≤ mass C := sum_nonneg (fun _ _ => (exp_pos _).le)
  have hh : N A+1 ≤ exp (log (R+1)) := by rw [exp_log (by positivity)]; linarith
  have Huv : F u v ≤ exp (N (Bool × A)*η-7*log (R+1)) := by
    apply (hv.trans (hu.trans he)).trans
    change mass C ≤ _ at h
    refine (mul_le_mul (pow_le_pow_left₀ (by linarith [Npos A]) hh 7)
      (pow_le_pow_left₀ hc h 2) (sq_nonneg _) (by positivity)).trans ?_
    rw [Ntwo,← exp_nat_mul,← exp_nat_mul,← exp_add]
    exact le_of_eq (congrArg exp (by push_cast; ring))
  refine ⟨u,v,?_,?_⟩
  · apply le_trans _ Huv
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro x _
    unfold selected wtC; split <;> positivity
  intro x
  have hm : 0 ≤ mass (branch C u v) := sum_nonneg (fun _ _ => (exp_pos _).le)
  have hw := exp_le_exp.mp ((S.multiplicity u v x).trans ((le_add_of_nonneg_left hm).trans Huv))
  have hl : 0 ≤ log (R+1) := log_nonneg (by linarith)
  apply le_of_mul_le_mul_left _ (Npos (Bool × A))
  linarith
end
end AKS701.Law.Two
