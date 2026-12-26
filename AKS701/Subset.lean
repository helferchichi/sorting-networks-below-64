import AKS701.Sampling
import AKS701.Payoff
import AKS.Sub800.NegAssoc
import AKS.Sub800.RowMgf
import AKS.Sub800.Pushforward

/-! Negative association and the within-pair comparison in expectation form.
    The probability space at a row is an actual uniform permutation. -/

namespace AKS701.Shuffle
open Finset Walk
open scoped BigOperators
noncomputable section
variable {w q : ℕ}

abbrev Row (w : ℕ) := Equiv.Perm (Fin w)
abbrev Test (w : ℕ) := Finset (Fin w)

def density (S : Test w) := (S.card:ℝ)/w
def choices (S : Test w) := (univ : Test w).powersetCard S.card
def hit (S : Test w) (j : Fin w) : ℝ := if j ∈ S then 1 else 0

theorem card_bound (S : Test w) : S.card ≤ w := by simpa using S.card_le_univ

theorem prob (S : Test w) : Prob (density S) := by
  unfold density
  by_cases h : w = 0
  · simp [h,Prob]
  exact ⟨by positivity,(div_le_one (by positivity : (0:ℝ) < w)).mpr
    (by exact_mod_cast card_bound S)⟩

theorem choices_ne (S : Test w) : (choices S).Nonempty :=
  ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩

theorem hit_mono (j : Fin w) : Monotone (fun S : Test w => hit S j) := by
  intro s t h
  by_cases hj : j ∈ s
  · simp [hit,hj,h hj]
  · simp only [hit,if_neg hj]; split <;> norm_num

theorem push (S : Test w) (f : Test w → ℝ) :
    (𝔼 π : Row w, f (Push.rowSet π S)) = 𝔼 X ∈ choices S, f X := by
  have h := Push.sum_perm_rowSet S (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  have hc : (0:ℝ) < (univ : Finset (Row w)).card := by
    exact_mod_cast (card_pos.mpr univ_nonempty : 0 < (univ : Finset (Row w)).card)
  apply mul_left_cancel₀ hc.ne'
  rw [card_mul_expect,Push.sum_perm_rowSet,h,mul_assoc,choices,card_mul_expect]

theorem expect_hit (S : Test w) (j : Fin w) :
    (𝔼 X ∈ choices S, hit X j) = density S := by
  have h := RowMgf.sum_bit w S.card j (Fin.pos j) (fun b => if b then 1 else 0)
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one,zero_add,decide_eq_true_eq] at h
  have hc : (0:ℝ) < (choices S).card := by exact_mod_cast card_pos.mpr (choices_ne S)
  apply mul_left_cancel₀ hc.ne'
  rw [card_mul_expect]
  simpa only [hit,density,choices,card_powersetCard,card_univ,Fintype.card_fin] using h

def Local (A : Test w) (f : Test w → ℝ) : Prop := ∀ X, f (X ∩ A) = f X

theorem cov (S A B : Test w) (hd : Disjoint A B) {f g : Test w → ℝ}
    (hf : Monotone f) (hg : Monotone g) (lf : Local A f) (lg : Local B g) :
    (𝔼 X ∈ choices S, f X * g X) ≤ (𝔼 X ∈ choices S, f X) * (𝔼 X ∈ choices S, g X) := by
  have hb : B ⊆ univ \ A := fun _ hx =>
    mem_sdiff.mpr ⟨mem_univ _,fun hy => disjoint_left.mp hd hy hx⟩
  have h := NegAssoc.neg_assoc_row univ A B (subset_univ A) hb S.card f g
    (fun _ _ h _ => hf h) (fun _ _ h _ => hg h)
  unfold Local at lf lg
  simp only [lf,lg] at h
  have hc : (0:ℝ) < (choices S).card := by exact_mod_cast card_pos.mpr (choices_ne S)
  apply le_of_mul_le_mul_left _ hc
  apply le_of_mul_le_mul_left _ hc
  rw [card_mul_expect,show ∀ a b c : ℝ, a*(a*(b*c)) = (a*b)*(a*c) by intros; ring,
    card_mul_expect,card_mul_expect]
  exact h

theorem cov_bits (S : Test w) {i j : Fin w} (hne : i ≠ j) :
    (𝔼 X ∈ choices S, hit X i * hit X j) ≤ density S * density S := by
  have h (i : Fin w) : Local {i} (fun X => hit X i) := fun X => by simp [hit]
  simpa only [expect_hit] using
    cov S {i} {j} (by simp [hne]) (hit_mono i) (hit_mono j) (h i) (h j)

theorem prod_le (S : Test w) (A : Fin q → Test w) (f : Fin q → Test w → ℝ)
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hm : ∀ i, Monotone (f i)) (hn : ∀ i X, 0 ≤ f i X) (hl : ∀ i, Local (A i) (f i))
    (J : Finset (Fin q)) :
    (𝔼 X ∈ choices S, ∏ i ∈ J, f i X) ≤ ∏ i ∈ J, 𝔼 X ∈ choices S, f i X := by
  induction J using Finset.induction_on with
  | empty => simp [expect_const (choices_ne S)]
  | @insert i J hi ih =>
    let B := J.biUnion A
    let g (X : Test w) := ∏ j ∈ J, f j X
    have hd : Disjoint (A i) B := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx'
      exact disjoint_left.mp (hA i j (by rintro rfl; contradiction)) hx hxj
    have hg : Monotone g := fun _ _ h =>
      prod_le_prod (fun j _ => hn j _) (fun j _ => hm j h)
    have loc : Local B g := by
      intro X
      refine prod_congr rfl fun j hj => ?_
      have hj' : A j ⊆ B := subset_biUnion_of_mem A hj
      rw [← hl j (X ∩ B),inter_assoc,inter_eq_right.mpr hj',hl]
    simp only [prod_insert hi]
    exact (cov S _ _ hd (hm i) hg (hl i) loc).trans
      (mul_le_mul_of_nonneg_left ih (expect_nonneg fun X _ => hn i X))

/-- No within-pair independence is assumed. The xy coefficient is nonnegative
    and the expectation of xy is at most the product of the means. -/
theorem two (S : Test w) {i j : Fin w} (hne : i ≠ j)
    (F : ℝ → ℝ → ℝ) (h : F 1 0 + F 0 1 ≤ F 0 0 + F 1 1) :
    (𝔼 X ∈ choices S, F (hit X i) (hit X j)) ≤
      (1-density S)*((1-density S)*F 0 0 + density S*F 1 0) +
      density S*((1-density S)*F 0 1 + density S*F 1 1) := by
  let d := F 0 0 + F 1 1 - (F 1 0 + F 0 1)
  have hd : 0 ≤ d := sub_nonneg.mpr h
  have poly (X : Test w) : F (hit X i) (hit X j) =
      F 0 0 + hit X i*(F 1 0-F 0 0) + hit X j*(F 0 1-F 0 0) +
        (hit X i*hit X j)*d := by
    unfold hit d
    split <;> split <;> ring
  simp only [poly,expect_add_distrib,← expect_mul,expect_const (choices_ne S),expect_hit]
  linarith only [mul_le_mul_of_nonneg_right (cov_bits S hne) hd]

end
end AKS701.Shuffle
