import AKS701.LawCompress
import AKS701.LawPolar
import AKS701.LawConcentration

/-! Combine both fixed-height trees. The shuffle in the middle is
chosen before any input. Both types of port labels can be arbitrary. -/
namespace AKS701.Law
open Finset Real
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {a b w : ℕ} {η θ φ σ τ : ℝ}

theorem ordering (ht : OrderingTest φ) (hφ : 0 ≤ φ) (hσ : φ^b ≤ σ)
    (hw : 2^b ∣ Fintype.card A) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B), Fintype.card B = Fintype.card A ∧
      ∃ (f : Bits A → Bits B) (t : B → ℝ), Net b f ∧ ∀ p, valid p →
        av p (fun x => ham (f x) (threshold t p)) ≤ N A*(4*σ*√(rare p)) := by
  obtain ⟨k,hk⟩ := hw
  obtain ⟨B,u,v,hB,g,q,hg⟩ := polar ht hφ b k
  obtain ⟨t,ht'⟩ := hg.masks hφ hσ
  have hc := hB.trans hk.symm
  let e := Fintype.equivOfCardEq hc
  refine ⟨B,u,v,hc,fun x => g (x ∘ e),t,hg.net.pre e,?_⟩
  intro p hp
  rw [av_map p e (fun y => ham (g y) (threshold t p)),N,← hc]
  exact ht' p hp

theorem compose_trees (h : Compressed A a σ η)
    (hm : (2:ℝ)^(2^a:ℕ)*(N A+1) ≤ exp (N A*τ^2/2)) (ht : 0 < τ) (hs : 0 ≤ σ)
    {g : Bits A → Bits B} {t : B → ℝ} (hg : Net b g)
    (hmasks : ∀ p, valid p → av p (fun x => ham (g x) (threshold t p)) ≤ N A*(4*σ*√(rare p))) :
    ∃ f : Bits A → Bits B, Net (a+b) f ∧ ∀ x, ∃ p, valid p ∧
      ham (f x) (threshold t p) ≤
        N A * (24*σ*√(rare (dens x)) + 136*√η + τ) := by
  obtain ⟨f,s,hf,hc,hcover⟩ := h
  have hc' : (#s:ℝ)*(N A+1) ≤ exp (N A*τ^2/2) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (#s:ℝ) ≤ (2:ℝ)^(2^a:ℕ))
      (by linarith [Nnonneg A])).trans hm
  obtain ⟨e,he⟩ := uniform_centers s (fun z y => ham (g y) (threshold t (dens z)))
    (fun _ => hg.stable _) ht hc'
  refine ⟨_,hf.seq (hg.pre e),?_⟩
  intro x
  obtain ⟨z,hz,hr,hd⟩ := hcover x
  refine ⟨dens z,dens_valid z,?_⟩
  apply (ham_tri (g (f x ∘ e)) (g (z ∘ e)) _).trans
  have hl := hg.nonexp (f x ∘ e) (z ∘ e)
  rw [ham_map] at hl
  have hw : √(rare (dens z)) ≤ 2*√(rare (dens x)) := by
    rw [sqrt_le_iff]; exact ⟨by positivity, by nlinarith [sq_sqrt (dens_valid x).rare_nn,
      (dens_valid x).rare_nn]⟩
  have hk := mul_le_mul_of_nonneg_left hw (mul_nonneg (Nnonneg A) hs)
  have ha := (he z hz).trans (add_le_add_left (hmasks (dens z) (dens_valid z)) _)
  linarith

/-- The entire local wiring on the divisible part of the packet. -/
theorem two_trees (ht : CompressionTest θ) (hθ : 0 ≤ θ) (hu : θ ≤ 15/16)
    (ho : OrderingTest φ) (hφ : 0 ≤ φ) (he : 0 ≤ η) (hw : 0 < w) (hab : b ≤ a)
    (h : 5*log (↑(2^a*w:ℕ)+1) ≤ w*η) (hσ : θ^a ≤ σ) (hσ' : φ^b ≤ σ)
    (hm : (2:ℝ)^(2^a:ℕ)*(↑(2^a*w:ℕ)+1) ≤ exp (↑(2^a*w:ℕ)*τ^2/2)) (hτ : 0 < τ) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B),
      Fintype.card A = 2^a*w ∧ Fintype.card B = 2^a*w ∧
      ∃ (f : Bits A → Bits B) (t : B → ℝ), Net (a+b) f ∧ ∀ x, ∃ p, valid p ∧
        ham (f x) (threshold t p) ≤ N A*(24*σ*√(rare (dens x))+136*√η+τ) := by
  obtain ⟨A,u,v,r,hA,hc⟩ := compress ht hθ hu he hw h hσ
  have hd : 2^b ∣ Fintype.card A := by
    rw [hA]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ hab) _
  obtain ⟨B,u',v',hB,g,t,hg,ht'⟩ := ordering ho hφ hσ' hd
  rw [← hA] at hm
  obtain ⟨f,hf,hh⟩ := compose_trees hc hm hτ (le_trans (by positivity) hσ) hg ht'
  exact ⟨A,B,u,u',hA,hB.trans hA,f,t,hf,hh⟩

end
end AKS701.Law
