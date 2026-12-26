import AKS701.LawGate

/-! Direct finite products: independence of disjoint subcubes and
one-coordinate marginals. -/
namespace AKS701.Law
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {p : ℝ}

def val (b : Bool) : ℝ := if b then 1 else 0
theorem val_min (a b : Bool) : val (min a b) = val a*val b := by
  cases a <;> cases b <;> norm_num [val]
theorem val_max (a b : Bool) : val (max a b) = val a+val b-val a*val b := by
  cases a <;> cases b <;> simp [val]

theorem prob_map (p : ℝ) (e : B ≃ A) (x : Bits A) : prob p (x ∘ e) = prob p x :=
  Equiv.prod_comp e (fun i => atom p (x i))
theorem av_map (p : ℝ) (e : B ≃ A) (f : Bits B → ℝ) :
    av p (fun x : Bits A => f (x ∘ e)) = av p f := by
  unfold av
  rw [← Equiv.sum_comp (bitMap e) (fun x => prob p x*f x)]
  apply sum_congr rfl; intro x _
  simp only [bitMap,Equiv.coe_fn_mk,prob_map]

theorem av_const (p t : ℝ) : av (A := A) p (fun _ => t) = t := by
  rw [av,← sum_mul,prob_total,one_mul]
theorem av_add (p : ℝ) (f g : Bits A → ℝ) :
    av p (fun x => f x+g x) = av p f+av p g := by simp [av,mul_add,sum_add_distrib]
theorem av_sub (p : ℝ) (f g : Bits A → ℝ) :
    av p (fun x => f x-g x) = av p f-av p g := by simp [av,mul_sub,sum_sub_distrib]
theorem av_sum (p : ℝ) (f : B → Bits A → ℝ) :
    av p (fun x => ∑ i, f i x) = ∑ i, av p (f i) := by
  simp only [av,mul_sum]; rw [sum_comm]

theorem av_mono (hp : valid p) {f g : Bits A → ℝ} (h : ∀ x, f x ≤ g x) : av p f ≤ av p g :=
  sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (prob_nonneg hp x))

theorem av_val (p : ℝ) (i : A) : av p (fun x : Bits A => val (x i)) = p := by
  let g (j : A) (b : Bool) := atom p b * (if j = i then val b else 1)
  have he (x : Bits A) : prob p x * val (x i) = ∏ j, g j (x j) := by
    unfold g; rw [prod_mul_distrib,Fintype.prod_ite_eq' i (fun j => val (x j))]; rfl
  have hs (j : A) : ∑ b, g j b = if j = i then p else 1 := by
    by_cases hj : j = i <;> simp [g,hj,atom,val]
  rw [av]
  simp only [he]
  rw [← Fintype.prod_sum g]
  simp only [hs]; exact Fintype.prod_ite_eq' i (fun _ => p)

theorem prob_join (p : ℝ) (x y : Bits A) : prob p (join x y) = prob p x * prob p y := by
  rw [prob,Fintype.prod_prod_type,Fintype.prod_bool,mul_comm]; rfl

theorem av_prod (p : ℝ) (f g : Bits A → ℝ) :
    av p (fun x : Duo A => f (side x false)*g (side x true)) = av p f * av p g := by
  unfold av
  rw [← Equiv.sum_comp (halves A).symm
    (fun x => prob p x * (f (side x false)*g (side x true))),Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl; intro x _
  rw [mul_sum]; apply sum_congr rfl; intro y _
  change prob p (join x y)*(f x*g y) = _
  rw [prob_join]; ring

theorem av_left (p : ℝ) (f : Bits A → ℝ) : av p (fun x : Duo A => f (side x false)) = av p f :=
  by simpa only [mul_one,av_const] using av_prod p f (fun _ => 1)
theorem av_right (p : ℝ) (f : Bits A → ℝ) : av p (fun x : Duo A => f (side x true)) = av p f :=
  by simpa only [one_mul,av_const] using av_prod p (fun _ => 1) f

theorem av_min (p : ℝ) (f : Bits A → Bool) :
    av p (fun x : Duo A => val (min (f (side x false)) (f (side x true)))) =
      av p (fun x => val (f x)) * av p (fun x => val (f x)) := by
  simp only [val_min]; exact av_prod p (fun x => val (f x)) (fun x => val (f x))
theorem av_max (p : ℝ) (f : Bits A → Bool) :
    av p (fun x : Duo A => val (max (f (side x false)) (f (side x true)))) =
    2*av p (fun x => val (f x)) - av p (fun x => val (f x))*av p (fun x => val (f x)) := by
  simp only [val_max]
  rw [av_sub,av_add,av_left p (fun x => val (f x)),av_right p (fun x => val (f x)),
    av_prod p (fun x => val (f x)) (fun x => val (f x))]
  ring

theorem av_delta (p : ℝ) (f : Bits A → Bool) :
    av p (fun x => delta (f x) (decide (1/2 ≤ av p (fun y => val (f y))))) =
      rare (av p (fun x => val (f x))) := by
  unfold rare
  by_cases h : 1/2 ≤ av p (fun y => val (f y))
  · have he (b : Bool) : delta b true = 1-val b := by cases b <;> norm_num [val,delta]
    simp only [decide_eq_true h,he]
    rw [av_sub,av_const,min_eq_right (by linarith)]
  · have he (b : Bool) : delta b false = val b := by cases b <;> norm_num [val,delta]
    simp only [decide_eq_false h,he]
    rw [min_eq_left (by linarith)]

end
end AKS701.Law
