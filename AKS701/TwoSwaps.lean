import AKS701.LawMass

/-!
# Free orientations at the next layer

For each input mark the positions of its inverted MIXED child comparisons.
Sorting any one inversion changes neither the cost nor the spread. Averaging
over all orientations gives an exact tilted-mass identity. No probabilistic
independence between layers is assumed.
-/
namespace AKS701.Law.Two
open Real Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

def wtC (C : Bits A → ℝ) (x : Bits A) := exp (N A*(C x-H (dens x)))
def boost (E : Bits A → ℝ) (q : ℝ) (x : Bits A) := exp (N A*E x*q)
def factorLog (r : ℝ) := log (2/(1+r))

/-- Both labels of a bad comparator are marked. Only one of those two
marked sets is used when a given word is shuffled into a parent. -/
structure Swaps (C E : Bits A → ℝ) (bad : Bool → Bits A → Finset A) : Prop where
  nonneg : ∀ x, 0 ≤ E x
  label : ∀ b x i, i ∈ bad b x → x i = b
  step : ∀ b x i, i ∈ bad b x → ∃ y, num y = num x ∧ C y = C x ∧ E y = E x ∧
    #(bad b y) < #(bad b x) ∧ ∀ j, j ≠ i → x j = b → y j = b
  tilt : ∀ (b : Bool) (r : ℝ), 0 ≤ r →
    (∑ x, wtC C x * boost E (factorLog r) x * r^(#(bad b x))) = mass C

theorem leaf_swaps : Swaps (A := A) (fun _ => 0) (fun _ => 0) (fun _ _ => ∅) := by
  refine ⟨fun _ => le_rfl,by simp,by simp,?_⟩
  intro b r _
  simp [mass,wtC,boost]

def invs (x : Duo A) : Finset A :=
  univ.filter (fun i => x (false,i) = true ∧ x (true,i) = false)
def flags (b : Bool) (x : Duo A) := (invs x).image (fun i => (!b,i))

theorem flags_card (b : Bool) (x : Duo A) : #(flags b x) = #(invs x) :=
  card_image_of_injective _ (by intro i j h; exact (Prod.mk.inj h).2)

def turn (s : Bits A) (x : Duo A) : Duo A :=
  fun i => if s i.2 then x (!i.1,i.2) else x i
def turning (s : Bits A) : Equiv.Perm (Duo A) where
  toFun := turn s
  invFun := turn s
  left_inv x := by funext ⟨b,i⟩; cases h : s i <;> simp [turn,h]
  right_inv x := by funext ⟨b,i⟩; cases h : s i <;> simp [turn,h]

theorem turn_pair (s : Bits A) (x : Duo A) :
    lo (turn s x) = lo x ∧ hi (turn s x) = hi x := by
  constructor <;> funext i <;> cases h : s i <;> simp [lo,hi,turn,h,min_comm,max_comm]

theorem turn_eq (s : Bits A) (x : Duo A) (C : Bits A → ℝ) (u v : Equiv.Perm A) :
    dens (turn s x) = dens x ∧ spread (turn s x) = spread x ∧
    branch C u v (turn s x) = branch C u v x := by
  obtain ⟨hl,hu⟩ := turn_pair s x
  obtain ⟨hp,hd⟩ := density_congr (congrArg num hl) (congrArg num hu)
  exact ⟨hp,hd,by rw [branch,branch,hp,hd,hl,hu]⟩

theorem one_step (b : Bool) (x : Duo A) (i : Bool × A) (hi : i ∈ flags b x)
    (C : Bits A → ℝ) (u v : Equiv.Perm A) :
    ∃ y, num y = num x ∧ branch C u v y = branch C u v x ∧ spread y = spread x ∧
      #(flags b y) < #(flags b x) ∧ ∀ j, j ≠ i → x j = b → y j = b := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  let s : Bits A := fun j => decide (j = k)
  obtain ⟨hp,hd,hc⟩ := turn_eq s x C u v
  have hk' := (mem_filter.mp hk).2
  refine ⟨turn s x,?_,hc,hd,?_,?_⟩
  · apply Nat.cast_injective (R := ℝ)
    rw [← dens_eq,← dens_eq,hp]
  · rw [flags_card,flags_card]
    apply card_lt_card
    refine ⟨?_,fun h => ?_⟩
    · intro j hj
      by_cases h : j = k
      · subst j; simp [invs,turn,s,hk'.1,hk'.2] at hj
      simpa [invs,turn,s,h] using hj
    · have := h hk; simp [invs,turn,s,hk'.1,hk'.2] at this
  · rintro ⟨a,j⟩ hn he
    by_cases hj : j = k
    · subst j
      cases b <;> cases a <;> simp_all [turn,s]
    simpa [turn,s,hj] using he

/-- Exact weighted sum over independent swaps of the disjoint pairs. -/
theorem turn_sum (x : Duo A) {r : ℝ} (hr : 0 ≤ r) :
    boost spread (factorLog r) x * (∑ s : Bits A, r^(#(invs (turn s x)))) =
      (2:ℝ)^Fintype.card A := by
  let F (i : A) (b : Bool) : ℝ :=
    if (if b then x (true,i) else x (false,i)) = true ∧
       (if b then x (false,i) else x (true,i)) = false then r else 1
  let G (i : A) : ℝ := if diff x i then 2/(1+r) else 1
  have hu (s : Bits A) : r^(#(invs (turn s x))) = ∏ i, F i (s i) := by
    unfold invs
    simp only [turn,Bool.not_false,Bool.not_true]
    rw [← prod_const,prod_filter]
  have hv : boost spread (factorLog r) x = ∏ i, G i := by
    have he : N (Bool × A)*spread x = (num (diff x):ℝ) := by
      rw [Ntwo]; linarith only [diff_dens x]
    rw [boost,he,exp_nat_mul,factorLog,exp_log (by positivity)]
    unfold num marks; rw [← prod_const,prod_filter]
  have hm (i : A) : G i * (∑ b, F i b) = 2 := by
    have ht : 1+r ≠ 0 := by positivity
    rw [Fintype.sum_bool]
    rcases Bool.eq_false_or_eq_true (x (false,i)) with h|h <;>
      rcases Bool.eq_false_or_eq_true (x (true,i)) with k|k <;>
      norm_num [F,G,diff,h,k] <;> field_simp <;> ring
  simp_rw [hu]
  rw [hv,← Fintype.prod_sum F,← prod_mul_distrib]
  simp only [hm,prod_const,card_univ]

theorem branch_tilt (C : Bits A → ℝ) (u v : Equiv.Perm A) (b : Bool) {r : ℝ} (hr : 0 ≤ r) :
    (∑ x, wtC (branch C u v) x * boost spread (factorLog r) x * r^(#(flags b x))) =
      mass (branch C u v) := by
  let F (x : Duo A) := wtC (branch C u v) x * boost spread (factorLog r) x * r^(#(flags b x))
  have h (x : Duo A) (s : Bits A) :
      F (turn s x) = wtC (branch C u v) x * boost spread (factorLog r) x *
        r^(#(invs (turn s x))) := by
    obtain ⟨hp,hd,hc⟩ := turn_eq s x C u v
    simp only [F,wtC,boost,hp,hd,hc,flags_card]
  have hk (x : Duo A) : (∑ s : Bits A, F (turn s x)) =
      (2:ℝ)^Fintype.card A * wtC (branch C u v) x := by
    simp_rw [h]
    rw [← mul_sum,mul_assoc,turn_sum x hr,mul_comm]
  have hw (s : Bits A) : (∑ x : Duo A, F (turn s x)) = ∑ x, F x :=
    Equiv.sum_comp (turning s) F
  have hx := sum_congr (s₁ := univ) rfl (fun x _ => hk x)
  rw [sum_comm,← mul_sum] at hx
  simp only [hw,sum_const,nsmul_eq_mul,card_univ,Bits,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat] at hx
  exact mul_left_cancel₀ (by positivity : (2:ℝ)^Fintype.card A ≠ 0) hx

theorem branch_swaps (C : Bits A → ℝ) (u v : Equiv.Perm A) :
    Swaps (branch C u v) spread flags := by
  refine ⟨fun x => (split_ok x).1,?_,fun b x i h => one_step b x i h C u v,
    fun b r hr => branch_tilt C u v b hr⟩
  intro b x i h
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  cases b
  · exact (mem_filter.mp hk).2.2
  · exact (mem_filter.mp hk).2.1
end
end AKS701.Law.Two
