import AKS701.LawOrbit

/-! A layer of disjoint comparisons. A type is determined by the
numbers of lower and upper ones. Its ordered-pair likelihood has
two separate mixed atoms, both of probability d. -/
namespace AKS701.Law
open Finset Real
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1400000

variable {A : Type} [Fintype A]
abbrev Duo (A : Type) := Bits (Bool × A)
def side (x : Duo A) (b : Bool) : Bits A := fun i => x (b,i)
def join (x y : Bits A) : Duo A := fun i => if i.1 then y i.2 else x i.2
def halves (A : Type) : Duo A ≃ Bits A × Bits A where
  toFun x := (side x false,side x true)
  invFun p := join p.1 p.2
  left_inv x := by funext ⟨b,i⟩; cases b <;> rfl
  right_inv p := by rfl

def lo (x : Duo A) : Bits A := fun i => min (x (false,i)) (x (true,i))
def hi (x : Duo A) : Bits A := fun i => max (x (false,i)) (x (true,i))
def diff (x : Duo A) : Bits A := fun i => decide (x (false,i) ≠ x (true,i))
def pair (x : Duo A) : Duo A := join (lo x) (hi x)
def spread (x : Duo A) : ℝ := dens (diff x)/2
def J (p d : ℝ) : ℝ := h (p-d) + 2*h d + h (1-(p+d))
def I (p d : ℝ) : ℝ := H p - J p d/2
def B₀ (p d : ℝ) : ℝ := J p d - 2*d*log 2
def Split (p d : ℝ) : Prop := 0 ≤ d ∧ d ≤ p ∧ d ≤ 1-p

theorem sum_two {M : Type} [AddCommMonoid M] (f : Bool × A → M) :
    ∑ i, f i = (∑ i, f (false,i)) + ∑ i, f (true,i) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm]

theorem num_join (x y : Bits A) : (num (join x y):ℝ) = num x + (num y:ℝ) := by
  rw [num_sum,num_sum,num_sum,sum_two]; rfl

theorem side_count (x : Duo A) : (num x:ℝ) = num (lo x) + (num (hi x):ℝ) := by
  rw [num_sum,num_sum,num_sum,sum_two,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl; intro i _
  simp only [lo,hi]
  rcases Bool.eq_false_or_eq_true (x (false,i)) with h|h <;>
    rcases Bool.eq_false_or_eq_true (x (true,i)) with k|k <;> norm_num [h,k]

theorem diff_count (x : Duo A) : (num (hi x):ℝ) = num (lo x) + (num (diff x):ℝ) := by
  rw [num_sum,num_sum,num_sum,← sum_add_distrib]
  apply sum_congr rfl; intro i _
  simp only [lo,hi,diff]
  rcases Bool.eq_false_or_eq_true (x (false,i)) with h|h <;>
    rcases Bool.eq_false_or_eq_true (x (true,i)) with k|k <;> norm_num [h,k]

theorem diff_dens (x : Duo A) : N A * (2 * spread x) = num (diff x) := by
  rw [spread,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),dens_eq]

theorem side_dens [Nonempty A] (x : Duo A) :
    dens (lo x) = dens x-spread x ∧ dens (hi x) = dens x+spread x := by
  have h := dens_eq x
  rw [Ntwo,side_count] at h
  have h' := diff_count x
  constructor <;> apply mul_left_cancel₀ (Npos A).ne' <;>
    linarith [diff_dens x,dens_eq (lo x),dens_eq (hi x)]

theorem split_ok [Nonempty A] (x : Duo A) : Split (dens x) (spread x) := by
  obtain ⟨hl,hu⟩ := side_dens x
  exact ⟨div_nonneg (dens_valid (diff x)).1 (by norm_num),by linarith [(dens_valid (lo x)).1],
    by linarith [(dens_valid (hi x)).2]⟩

theorem Split.valid {p d : ℝ} (hd : Split p d) : valid p :=
  ⟨hd.1.trans hd.2.1,by linarith [hd.1,hd.2.2]⟩

def joint (p d : ℝ) (v : Bool × Bool) : ℝ :=
  (if min v.1 v.2 then p-d else 1)*(if decide (v.1 ≠ v.2) then d else 1)*
    (if max v.1 v.2 then 1 else 1-(p+d))
def jointProb (p d : ℝ) (x : Duo A) : ℝ := ∏ i, joint p d (x (false,i),x (true,i))
def pairEquiv (A : Type) : Duo A ≃ (A → Bool × Bool) where
  toFun x i := (x (false,i),x (true,i))
  invFun f i := if i.1 then (f i.2).2 else (f i.2).1
  left_inv x := by funext ⟨b,i⟩; cases b <;> rfl
  right_inv x := rfl

theorem joint_nonneg {p d : ℝ} (hd : Split p d) (x : Duo A) : 0 ≤ jointProb p d x := by
  apply prod_nonneg; intro i _
  simp only [joint]
  have h₁ := hd.1; have h₂ := hd.2.1; have h₃ := hd.2.2
  have h₅ : 0 ≤ p-d := by linarith
  have h₄ : 0 ≤ 1-(p+d) := by linarith
  split_ifs <;> positivity

theorem joint_total [DecidableEq A] (p d : ℝ) : ∑ x : Duo A, jointProb p d x = 1 := by
  have hs : ∑ v, joint p d v = 1 := by
    rw [Fintype.sum_prod_type]; norm_num [joint]; ring
  have e := Equiv.sum_comp (pairEquiv A) (fun x => ∏ i, joint p d (x i))
  change ∑ x : Duo A, jointProb p d x = ∑ x : A → Bool × Bool, ∏ i, joint p d (x i) at e
  rw [e,← Fintype.prod_sum (fun (_ : A) (u : Bool × Bool) => joint p d u)]
  simp [hs]

theorem joint_factor (p d : ℝ) (x : Duo A) :
    jointProb p d x = (p-d)^(num (lo x))*d^(num (diff x))*(1-(p+d))^(Fintype.card A-num (hi x)) := by
  have hc := card_filter_add_card_filter_not (s := (univ:Finset A)) (fun i => hi x i = true)
  rw [card_univ] at hc
  change (∏ i, (if lo x i then p-d else 1)*(if diff x i then d else 1)*
    (if hi x i then 1 else 1-(p+d))) = _
  rw [prod_mul_distrib,prod_mul_distrib,prod_ite,prod_ite,prod_ite]
  simp only [prod_const,one_pow,one_mul,mul_one,num,marks]
  rw [show Fintype.card A - #{i | hi x i = true} = #{i | ¬ hi x i = true} by omega]

theorem joint_exp [Nonempty A] (x : Duo A) :
    jointProb (dens x) (spread x) x = exp (-(N A * J (dens x) (spread x))) := by
  have hl : N A*(dens x-spread x) = num (lo x) := by rw [← (side_dens x).1,dens_eq]
  have hu : N A*(1-(dens x+spread x)) = (↑(Fintype.card A-num (hi x)):ℝ) := by
    rw [← (side_dens x).2,Nat.cast_sub (num_le _),mul_sub,mul_one,dens_eq]; rfl
  have hd : (2*N A)*spread x = num (diff x) := by linarith [diff_dens x]
  rw [joint_factor,J,mul_add,mul_add,neg_add,neg_add,exp_add,exp_add,
    show N A*(2*h (spread x)) = 2*N A*h (spread x) by ring,
    exp_h (Npos A) hl,exp_h (by linarith [Npos A]) hd,exp_h (Npos A) hu]

theorem density_congr [Nonempty A] {x y : Duo A}
    (hl : num (lo x) = num (lo y)) (hu : num (hi x) = num (hi y)) :
    dens x = dens y ∧ spread x = spread y := by
  have l : dens (lo x) = dens (lo y) := by rw [dens,dens,hl]
  have u : dens (hi x) = dens (hi y) := by rw [dens,dens,hu]
  rw [(side_dens x).1,(side_dens y).1] at l
  rw [(side_dens x).2,(side_dens y).2] at u
  constructor <;> linarith

theorem mass_pairs [DecidableEq A] [Nonempty A] :
    ∑ x : Duo A, exp (-(N A*J (dens x) (spread x))) ≤ (N A+1)^2 := by
  have h := type_bound (fun x : Duo A => (wt (lo x),wt (hi x)))
    (fun x => exp (-(N A*J (dens x) (spread x)))) (by
    intro x
    refine ⟨jointProb (dens x) (spread x),joint_nonneg (split_ok x),joint_total _ _,?_⟩
    intro y hy
    obtain ⟨hl,hu⟩ := Prod.mk.inj hy
    obtain ⟨hp,hd⟩ := density_congr (x := y) (y := x) (congrArg Fin.val hl) (congrArg Fin.val hu)
    dsimp only
    rw [← joint_exp,hp,hd])
  simpa [N,Fintype.card_prod,sq] using h
end
end AKS701.Law
