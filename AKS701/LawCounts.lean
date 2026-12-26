import AKS701.WaveBinary

/-! Finite laws for the two trees. All weighted sums are over actual
binary strings. The conditional probability at the mean is bounded
from below without any Stirling approximation. -/
namespace AKS701.Law
open Finset Real
noncomputable section
set_option maxHeartbeats 1300000

abbrev Bits (A : Type) := A → Bool
def N (A : Type) [Fintype A] : ℝ := Fintype.card A
theorem Npos (A : Type) [Fintype A] [Nonempty A] : 0 < N A :=
  by unfold N; exact_mod_cast Fintype.card_pos
theorem Nnonneg (A : Type) [Fintype A] : 0 ≤ N A := by unfold N; positivity
theorem None (A : Type) [Fintype A] [Nonempty A] : 1 ≤ N A :=
  by unfold N; exact_mod_cast Fintype.card_pos
theorem Ntwo (A : Type) [Fintype A] : N (Bool × A) = 2*N A := by simp [N,Fintype.card_prod]

def atom (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
def h (p : ℝ) := -p*Real.log p
def H (p : ℝ) := h p + h (1-p)
def valid (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1
def rare (p : ℝ) := min p (1-p)
def X (p : ℝ) := p*(1-p)
def term (n j : ℕ) (p : ℝ) := (n.choose j:ℝ)*p^j*(1-p)^(n-j)

theorem term_nonneg (n j : ℕ) {p : ℝ} (hp : valid p) : 0 ≤ term n j p := by
  have := sub_nonneg.mpr hp.2; have := hp.1
  unfold term; positivity

theorem adjacent {n j : ℕ} (hj : j < n) (p : ℝ) :
    term n (j+1) p * ((j:ℝ)+1) * (1-p) = term n j p * (n-j:ℝ)*p := by
  have hq : (n.choose (j+1):ℝ) * ((j:ℝ)+1) = n.choose j * ((n:ℝ)-j) := by
    exact_mod_cast (show (n.choose (j+1):ℝ) * ((j:ℝ)+1) =
      (n.choose j:ℝ) * ((n:ℝ)-j) by
      have := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n j)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hj.le] at this
      exact this)
  unfold term
  rw [pow_succ,show n-j = n-(j+1)+1 by omega,pow_succ (1-p)]
  linear_combination p^j*(1-p)^(n-(j+1))*p*(1-p)*hq

theorem mode_max {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp : valid p) (he : (n:ℝ)*p = k)
    {j : ℕ} (hj : j ≤ n) : term n j p ≤ term n k p := by
  rcases le_total j k with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj' ih =>
      apply le_trans _ (ih (by omega))
      apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)-j)*p by
        have hn : (j:ℝ) < k := by exact_mod_cast hj'
        have hh : (k:ℝ) ≤ n := by exact_mod_cast hk
        have hz : 0 < p := pos_of_mul_pos_right (he.symm ▸ (show (0:ℝ) < k by
          exact_mod_cast (by omega : 0 < k))) (Nat.cast_nonneg n)
        exact mul_pos (by linarith) hz)
      rw [← mul_assoc,← adjacent (by omega : j < n),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (term_nonneg _ _ hp)
      have hjr : (j:ℝ)+1 ≤ k := by exact_mod_cast hj'
      nlinarith [hp.1]
  · induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj' ih =>
      apply le_trans _ (ih (by omega))
      have hkn : (k:ℝ) < n := by exact_mod_cast (by omega : k < n)
      have ht : p < 1 := by
        by_contra! hh; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*(1-p) from mul_pos (by positivity) (by linarith))
      rw [← mul_assoc,adjacent (by omega : j < n),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (term_nonneg _ _ hp)
      have hjr : (k:ℝ) ≤ j := by exact_mod_cast hj'
      nlinarith [hp.2]

theorem mode_bound {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp : valid p) (he : (n:ℝ)*p = k) :
    1 ≤ ((n:ℝ)+1)*term n k p := by
  have ht (j : ℕ) : p^j*(1-p)^(n-j)*(n.choose j:ℝ) = term n j p := by unfold term; ring
  have hh := sum_le_sum (s := range (n+1)) (fun j hj => mode_max hk hp he
    (Nat.le_of_lt_succ (mem_range.mp hj)))
  have hs := add_pow p (1-p) n
  simp only [ht,show p+(1-p) = 1 by ring,one_pow] at hs
  rw [← hs,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
  exact hh

variable {A B : Type} [Fintype A] [Fintype B]

def marks (x : Bits A) : Finset A := univ.filter (fun i => x i = true)
def num (x : Bits A) := #(marks x)
def dens (x : Bits A) : ℝ := (num x:ℝ)/N A
def prob (p : ℝ) (x : Bits A) : ℝ := ∏ i, atom p (x i)
def av [DecidableEq A] (p : ℝ) (f : Bits A → ℝ) := ∑ x : Bits A, prob p x * f x

theorem num_le (x : Bits A) : num x ≤ Fintype.card A := card_le_univ _
theorem dens_eq (x : Bits A) : N A*dens x = num x := by
  by_cases ha : N A = 0
  · have h : Fintype.card A = 0 := by unfold N at ha; exact_mod_cast ha
    have hx := num_le x
    rw [ha,zero_mul,show num x = 0 by omega,Nat.cast_zero]
  · rw [dens,mul_div_cancel₀ _ ha]

theorem dens_valid (x : Bits A) : valid (dens x) := by
  have hn := Nnonneg A
  unfold valid dens
  exact ⟨by positivity,div_le_one_of_le₀ (by unfold N; exact_mod_cast num_le x) hn⟩

theorem atom_nonneg {p : ℝ} (hp : valid p) (b : Bool) : 0 ≤ atom p b := by
  cases b; exact sub_nonneg.mpr hp.2; exact hp.1

theorem prob_nonneg {p : ℝ} (hp : valid p) (x : Bits A) : 0 ≤ prob p x :=
  prod_nonneg fun _ _ => atom_nonneg hp _

theorem prob_factor (p : ℝ) (x : Bits A) : prob p x = p^(num x)*(1-p)^(Fintype.card A-num x) := by
  unfold prob atom
  rw [prod_ite,prod_const,prod_const]
  have hc := card_filter_add_card_filter_not (s := (univ:Finset A)) (fun i => x i = true)
  rw [card_univ] at hc
  unfold num marks
  rw [show Fintype.card A - #{i | x i = true} = #{i | ¬ x i = true} by omega]

theorem prob_total [DecidableEq A] (p : ℝ) : ∑ x : Bits A, prob p x = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (fun (_ : A) (b : Bool) => atom p b)]
  simp [atom]

end
end AKS701.Law
