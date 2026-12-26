import AKS701.LawPhysical
import AKS701.LawTwo

/-! Complete the packet by bypassing a short remainder. Sort the port
scores once, independently of the threshold or the input, then compile. -/
namespace AKS701.Law
open Finset Real Circuit Wave
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  {m k a b w : ℕ} {η θ φ σ τ : ℝ}

def few (x : Bits A) := min (num x:ℝ) (N A-num x)
theorem few_eq (x : Bits A) : few x = N A*rare (dens x) := by
  rw [rare,mul_min_of_nonneg _ _ (Nnonneg A),mul_sub,mul_one,dens_eq]; rfl
theorem few_nn (x : Bits A) : 0 ≤ few x := by
  rw [few_eq]; exact mul_nonneg (Nnonneg A) (dens_valid x).rare_nn
theorem few_perm (x : Bits A) (e : B ≃ A) : few (x ∘ e) = few x := by
  rw [few,few,num_map,N,N,Fintype.card_congr e]

theorem word_few (s : Positions m) : few (word s) = (pop s:ℝ) := by
  have hs : #s ≤ m := by simpa using card_le_univ s
  rw [few,num_zeros,word_zeros,N,Fintype.card_fin,pop,Nat.cast_min,Nat.cast_sub hs,sub_sub_cancel,min_comm]

theorem few_part (x : Bits (A ⊕ D)) : few (x ∘ Sum.inl) ≤ few x := by
  have he : (num x:ℝ) = (num (x ∘ Sum.inl):ℝ) + (num (x ∘ Sum.inr):ℝ) := by
    rw [num_sum,num_sum,num_sum,Fintype.sum_sum_type]; rfl
  have hn : N (A ⊕ D) = N A+N D := by simp [N,Fintype.card_sum]
  have hl : (num (x ∘ Sum.inr):ℝ) ≤ N D := by unfold N; exact_mod_cast num_le _
  rw [few,few,he,hn]
  exact min_le_min (le_add_of_nonneg_right (by positivity)) (by linarith)

theorem subroot (x : Bits (A ⊕ D)) (hn : N A ≤ m) :
    N A * √(rare (dens (x ∘ Sum.inl))) ≤ √((m:ℝ)*few x) := by
  have ha := Nnonneg A
  apply le_sqrt_of_sq_le
  rw [mul_pow,sq_sqrt (dens_valid _).rare_nn,sq,mul_assoc,← few_eq]
  exact mul_le_mul hn (few_part x) (few_nn _) (by positivity)

def Cost (m : ℕ) (σ τ t : ℝ) := 24*σ*√((m:ℝ)*t)+3*τ*m

theorem packet {f : Bits A → Bits B} {t : B → ℝ} (hf : Net k f)
    (h : ∀ x, ∃ p, valid p ∧ ham (f x) (threshold t p) ≤ N A*(24*σ*√(rare (dens x))+136*√η+τ))
    (hs : 0 ≤ σ) (he : 136*√η ≤ τ)
    (hA : Fintype.card A+Fintype.card D = m) (hB : Fintype.card B+Fintype.card D = m)
    (hd : N D ≤ τ*m) :
    ∃ (G : ComparatorNetwork m) (e : Equiv.Perm (Fin m)), G.depth ≤ k ∧
      ∀ s, (wrong (pattern G e s):ℝ) ≤ Cost m σ τ (pop s) := by
  let i : (A ⊕ D) ≃ Fin m := Fintype.equivOfCardEq (by rw [Fintype.card_sum,hA,Fintype.card_fin])
  let o : Fin m ≃ (B ⊕ D) := Fintype.equivOfCardEq (by rw [Fintype.card_sum,hB,Fintype.card_fin])
  let u : B ⊕ D → ℝ := Sum.elim t (fun _ => 0)
  obtain ⟨r,hr⟩ := exists_sorting_perm (fun j => -u (o j))
  let j := r.symm.trans o
  have hm (p : ℝ) : Monotone (threshold u p ∘ j) := by
    intro a b hab
    have he' : -u (j a) ≤ -u (j b) := hr hab
    simp only [Function.comp_apply,threshold,Bool.le_iff_imp,decide_eq_true_eq]
    intro h'; linarith
  obtain ⟨G,e,hG,hw⟩ := (((hf.bypass D).pre i).post j).compile
  refine ⟨G,e,hG,fun s => ?_⟩
  let x := word s ∘ i
  have hp : few x = (pop s:ℝ) := (few_perm (word s) i).trans (word_few s)
  have ha : N A ≤ m := by unfold N; exact_mod_cast (by omega : Fintype.card A ≤ m)
  obtain ⟨p,_,hh⟩ := h (x ∘ Sum.inl)
  rw [hw]
  apply (wrong_le _ _ (hm p)).trans
  change ham ((bypass D f x) ∘ j) (threshold u p ∘ j) ≤ _
  rw [ham_map]
  apply (ham_bypass D f x (threshold u p)).trans
  change ham (f (x ∘ Sum.inl)) (threshold t p) + N D ≤ _
  have h₀ := subroot x ha
  rw [hp] at h₀
  have hτ : 0 ≤ τ := (show 0 ≤ 136*√η by positivity).trans he
  unfold Cost
  linarith [mul_le_mul_of_nonneg_left h₀ hs,mul_le_mul_of_nonneg_left he (Nnonneg A),
    mul_le_mul_of_nonneg_right ha hτ]

theorem make_packet (ht : CompressionTest θ) (hθ : 0 ≤ θ) (hu : θ ≤ 15/16)
    (ho : OrderingTest φ) (hφ : 0 ≤ φ) (he : 0 ≤ η) (hw : 0 < w) (hab : b ≤ a)
    (h : 5*log (↑(2^a*w:ℕ)+1) ≤ w*η) (hσ : θ^a ≤ σ) (hσ' : φ^b ≤ σ)
    (hm : (2:ℝ)^(2^a:ℕ)*(↑(2^a*w:ℕ)+1) ≤ exp (↑(2^a*w:ℕ)*τ^2/2)) (hτ : 0 < τ)
    (heτ : 136*√η ≤ τ) (hR : 2^a*w ≤ m) (hd : (↑(m-2^a*w):ℝ) ≤ τ*m) :
    ∃ (G : ComparatorNetwork m) (e : Equiv.Perm (Fin m)), G.depth ≤ a+b ∧
      ∀ s, (wrong (pattern G e s):ℝ) ≤ Cost m σ τ (pop s) := by
  obtain ⟨A,B,i,j,hA,hB,f,t,hf,hh⟩ := two_trees ht hθ hu ho hφ he hw hab h hσ hσ' hm hτ
  refine packet (D := Fin (m-2^a*w)) hf hh (le_trans (by positivity) hσ) heτ ?_ ?_ ?_
  · rw [Fintype.card_fin,hA]; omega
  · rw [Fintype.card_fin,hB]; omega
  · simpa only [N,Fintype.card_fin] using hd
end
end AKS701.Law
