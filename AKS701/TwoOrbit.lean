import AKS701.TwoSwaps
import AKS701.TwoLaw
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Conditioning on a shuffled word. Given its b positions, the protected
subset is a uniform shuffle there. We pay a single polynomial factor to
bound the probability of forcing a set of inversions by an independent
Bernoulli law, including at the two degenerate densities. -/
namespace AKS701.Law.Two
open Real Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {A : Type} [Fintype A] [DecidableEq A]
variable {C E : Bits A → ℝ} {bad : Bool → Bits A → Finset A}

def matchAll (S : Finset A) (x : Bits A) : ℝ :=
  ∏ i ∈ S, if x i then (1:ℝ) else 0

theorem all_nn (S : Finset A) (x : Bits A) : 0 ≤ matchAll S x :=
  prod_nonneg (fun _ _ => by split <;> norm_num)
theorem all_prob (S : Finset A) (p : ℝ) : av p (matchAll S) = p^#S := by
  let F (i : A) (b : Bool) := atom p b * (if i ∈ S then if b then (1:ℝ) else 0 else 1)
  have hx (x : Bits A) : prob p x * matchAll S x = ∏ i, F i (x i) := by
    unfold prob matchAll F
    rw [prod_mul_distrib,← prod_filter]
    simp
  have hf (i : A) : (∑ b, F i b) = if i ∈ S then p else 1 := by
    by_cases hi : i ∈ S <;> simp [F,atom,hi]
  unfold av
  simp_rw [hx]
  rw [← Fintype.prod_sum F]
  simp_rw [hf]
  rw [← prod_filter]; simp

abbrev Pins (b : Bool) (x : Bits A) := {i // x i = b}
def paint (b : Bool) (x y : Bits A) : Bits (Pins b x) := fun i => decide (y i.1 = b)
def frac (b : Bool) (x y : Bits A) := dens (paint b x y)
def held (bad : Bool → Bits A → Finset A) (b : Bool) (x y : Bits A) (u : Equiv.Perm A) :=
  ∀ i ∈ bad b (x ∘ u), y (u i) = b
def lock (bad : Bool → Bits A → Finset A) (b : Bool) (x y : Bits A) (u : Equiv.Perm A) : ℝ :=
  if held bad b x y u then 1 else 0
def piece (C E : Bits A → ℝ) (bad : Bool → Bits A → Finset A)
    (b : Bool) (x y : Bits A) (q : ℝ) (u : Equiv.Perm A) : ℝ :=
  exp (N A*C (x ∘ u)) * boost E q (x ∘ u) * lock bad b x y u

theorem lock_nn (bad : Bool → Bits A → Finset A) (b : Bool) (x y : Bits A) (u : Equiv.Perm A) :
    0 ≤ lock bad b x y u := by unfold lock; split <;> norm_num
theorem piece_nn (C E : Bits A → ℝ) (bad : Bool → Bits A → Finset A) (b : Bool)
    (x y : Bits A) (q : ℝ) (u : Equiv.Perm A) : 0 ≤ piece C E bad b x y q u :=
  mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (lock_nn _ _ _ _ _)

theorem fixed_pins (b : Bool) (x : Bits A) (u : Equiv.Perm A)
    (v : Equiv.Perm (Pins b x)) : x ∘ (v.extendSubtype * u) = x ∘ u := by
  funext i
  change x (v.extendSubtype (u i)) = x (u i)
  by_cases h : x (u i) = b
  · exact (v.extendSubtype_mem _ h).trans h.symm
  have hh := v.extendSubtype_not_mem _ h
  cases b <;> simp_all

variable [Nonempty A]
theorem Swaps.locked (S : Swaps C E bad) (b : Bool) (x y : Bits A) (u : Equiv.Perm A) :
    (𝔼 v : Equiv.Perm (Pins b x), lock bad b x y (v.extendSubtype * u)) ≤
    (N A+1) * (frac b x y)^#(bad b (x ∘ u)) := by
  let F (i : {i // i ∈ bad b (x ∘ u)}) : Pins b x :=
    ⟨u i.1,S.label b (x ∘ u) i.1 i.2⟩
  let D := univ.image F
  have hd : #D = #(bad b (x ∘ u)) := by
    have hf : Function.Injective F := fun _ _ h =>
      Subtype.ext (u.injective (congrArg Subtype.val h))
    simp [D,card_image_of_injective _ hf]
  have hp : N (Pins b x) ≤ N A := by
    unfold N; exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have ht (v : Equiv.Perm (Pins b x)) :
      lock bad b x y (v.extendSubtype * u) ≤ matchAll D (paint b x y ∘ v) := by
    unfold lock
    split
    next hh =>
      unfold held at hh
      rw [fixed_pins] at hh
      apply ge_of_eq; apply prod_eq_one
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      have hm : y (v.extendSubtype (u i.1)) = b := hh i.1 i.2
      have pin : x (u i.1) = b := S.label b (x ∘ u) i.1 i.2
      rw [v.extendSubtype_apply_of_mem _ pin] at hm
      change (if decide (y (v (F i)).1 = b) then (1:ℝ) else 0) = 1
      exact if_pos (decide_eq_true hm)
    exact all_nn _ _
  apply (expect_le_expect (s := univ) (fun v _ => ht v)).trans
  apply (shuffle_prob (paint b x y) _ (all_nn D)).trans
  rw [all_prob,hd]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (dens_valid _).1 _)

theorem Swaps.tilt_moment (S : Swaps C E bad) (b : Bool) (x : Bits A)
    {r q : ℝ} (hr : 0 ≤ r) (hq : q ≤ factorLog r) :
    (𝔼 u : Equiv.Perm A, exp (N A*C (x ∘ u)) * boost E q (x ∘ u) * r^#(bad b (x ∘ u))) ≤
      (N A+1)*mass C := by
  rw [← S.tilt b r hr]
  apply shuffle_le x (fun z => exp (N A*C z)*boost E q z*r^#(bad b z)) _
    (fun _ => mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (by positivity))
    (fun _ => mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (by positivity))
  intro z hz
  have ht : prob (dens x) z * exp (N A*C z) = wtC C z := by
    rw [show dens x = dens z by rw [dens,dens,hz],prob_dens,← exp_add,wtC]
    congr 1; ring
  rw [← mul_assoc,← mul_assoc,ht]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hq (mul_nonneg (Nnonneg A) (S.nonneg z)))) (exp_pos _).le

theorem Swaps.piece_bound (S : Swaps C E bad) (b : Bool) (x y : Bits A)
    {q : ℝ} (hq : q ≤ factorLog (frac b x y)) :
    (𝔼 u, piece C E bad b x y q u) ≤ (N A+1)^2*mass C := by
  let f := piece C E bad b x y q
  have hq' : 0 ≤ frac b x y := (dens_valid _).1
  have he : (𝔼 u, f u) = 𝔼 u : Equiv.Perm A, 𝔼 v : Equiv.Perm (Pins b x),
      f (v.extendSubtype * u) := by
    rw [expect_comm]
    have hx (v : Equiv.Perm (Pins b x)) : (𝔼 u, f (v.extendSubtype * u)) = 𝔼 u, f u :=
      Fintype.expect_equiv (Equiv.mulLeft v.extendSubtype) _ _ (fun _ => rfl)
    simp_rw [hx]
    rw [Fintype.expect_const]
  have hm (u : Equiv.Perm A) :
      (𝔼 v : Equiv.Perm (Pins b x), f (v.extendSubtype * u)) ≤
      (N A+1)*(exp (N A*C (x ∘ u))*boost E q (x ∘ u)*frac b x y ^ #(bad b (x ∘ u))) := by
    simp only [f,piece,fixed_pins,← mul_expect]
    apply (mul_le_mul_of_nonneg_left (S.locked b x y u)
      (mul_nonneg (exp_pos _).le (exp_pos _).le)).trans_eq
    unfold boost
    ring
  apply he.le.trans
  apply (expect_le_expect (s := univ) (fun u _ => hm u)).trans
  rw [← mul_expect,sq,mul_assoc (N A+1)]
  exact mul_le_mul_of_nonneg_left (S.tilt_moment b x hq' hq) (by linarith [Npos A])
end
end AKS701.Law.Two
