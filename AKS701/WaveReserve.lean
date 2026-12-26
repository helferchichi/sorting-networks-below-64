import AKS701.WaveReadout

/-! Monotone exceptional sets and simultaneous readout repair.

The first lemma is a finite maximum proof of the reserve principle of
Totomanov (Lemma 13, https://hexagonmath.org/pdf/2612.03792v1).
The weight bound can be nonintegral. Two exceptional sets can be moved
into the same union of return ports with one fixed permutation. -/
namespace AKS701.Wave
open Finset
noncomputable section
set_option maxHeartbeats 1100000
variable {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β] {E δ : ℝ}

theorem reserve (f : Finset α → Finset β) (hm : Monotone f)
    (hE : 0 ≤ E) (hd : 0 ≤ δ)
    (h : ∀ s, (#s:ℝ) ≤ 2*E → (#(f s):ℝ) ≤ δ*E) :
    ∃ J : Finset β, (#J:ℝ) ≤ δ*E ∧
      ∀ s, (#s:ℝ) ≤ E → (#(f s \ J):ℝ) ≤ δ*(#s:ℝ) := by
  let A := univ.filter (fun s : Finset α => (#s:ℝ) ≤ E)
  let score (s : Finset α) := (#(f s):ℝ) - δ*(#s:ℝ)
  have ha (s : Finset α) : s ∈ A ↔ (#s:ℝ) ≤ E := by simp [A]
  have h0 : (∅ : Finset α) ∈ A := (ha _).mpr (by simpa using hE)
  obtain ⟨a,hA,hbest⟩ := exists_max_image A score ⟨_,h0⟩
  have hw := (ha a).mp hA
  have hu : δ*(#a:ℝ) ≤ (#(f a):ℝ) := by
    have := hbest ∅ h0
    simp only [score,card_empty,Nat.cast_zero,mul_zero,sub_zero] at this
    linarith [Nat.cast_nonneg (α := ℝ) #(f ∅)]
  refine ⟨f a,h a (by linarith),?_⟩
  intro s hs
  have hw' : (#(s ∪ a):ℝ) ≤ (#s:ℝ)+(#a:ℝ) := by exact_mod_cast card_union_le s a
  have hm' : f s ∪ f a ⊆ f (s ∪ a) :=
    union_subset (hm subset_union_left) (hm subset_union_right)
  have hcard : (#(f s \ f a):ℝ) + (#(f a):ℝ) ≤ (#(f (s ∪ a)):ℝ) := by
    exact_mod_cast (card_sdiff_add_card (f s) (f a)).trans_le (card_le_card hm')
  have hd' := mul_le_mul_of_nonneg_left hw' hd
  by_cases hb : (#(s ∪ a):ℝ) ≤ E
  · have := hbest _ ((ha _).mpr hb)
    unfold score at this
    linarith
  · have hh := h _ (by linarith : (#(s ∪ a):ℝ) ≤ 2*E)
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hb) hd]

omit [Fintype α] in
/-- A fixed exchange between two disjoint equally large sets. -/
theorem exchange (A B : Finset α) (he : #A = #B) (hd : Disjoint A B) :
    ∃ π : Equiv.Perm α, (∀ i ∈ A, π i ∈ B) ∧
      ∀ i, i ∉ A → i ∉ B → π i = i := by
  let e : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simpa using he)
  let σ (i : α) := if h : i ∈ A then (e ⟨i,h⟩).val else
    if h' : i ∈ B then (e.symm ⟨i,h'⟩).val else i
  have ha (a : ↥A) : σ a.val = (e a).val := by simp [σ,a.property]
  have hb (b : ↥B) : σ b.val = (e.symm b).val := by
    have h : b.val ∉ A := fun h => disjoint_left.mp hd h b.property
    simp [σ,h,b.property]
  have hinv : Function.Involutive σ := by
    intro i
    by_cases h : i ∈ A
    · change σ (σ (⟨i,h⟩ : ↥A).val) = _
      rw [ha,hb,Equiv.symm_apply_apply]
    by_cases g : i ∈ B
    · change σ (σ (⟨i,g⟩ : ↥B).val) = _
      rw [hb,ha,Equiv.apply_symm_apply]
    simp [σ,h,g]
  refine ⟨⟨σ,σ,hinv,hinv⟩,?_,?_⟩
  · intro i h
    change σ (⟨i,h⟩ : ↥A).val ∈ B
    rw [ha]; exact (e _).property
  · intro i h g; change σ i = i; simp [σ,h,g]

omit [Fintype α] in
/-- R is the set of old return ports. I must stay protected; J consists
of additional ports to protect. π maps each new port to its old one. -/
theorem protect (R I J : Finset α) (hi : I ⊆ R) (hfit : #(I ∪ J) ≤ #R) :
    ∃ π : Equiv.Perm α, (∀ i, i ∉ R → π i ∉ I ∪ J) ∧
      ∃ W : Finset α, #W ≤ 2*#J ∧ ∀ i, i ∉ W → π i = i := by
  let A := J \ R
  have hu : A ⊆ (I ∪ J) \ R := sdiff_subset_sdiff subset_union_right (Subset.refl _)
  have h : #A ≤ #(R \ (I ∪ J)) :=
    (card_le_card hu).trans (card_sdiff_le_card_sdiff_iff.mpr hfit)
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq h
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    exact fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp (hB hb)).1
  obtain ⟨π,hπ,he⟩ := exchange A B hc.symm hd
  refine ⟨π,?_,A ∪ B,?_,?_⟩
  · intro i hr
    by_cases ha : i ∈ A
    · exact (mem_sdiff.mp (hB (hπ i ha))).2
    have hb : i ∉ B := fun h => hr (mem_sdiff.mp (hB h)).1
    rw [he _ ha hb]
    intro hx
    exact (mem_union.mp hx).elim (fun h => hr (hi h)) (fun h => ha (mem_sdiff.mpr ⟨h,hr⟩))
  · have hm : #A ≤ #J := card_le_card sdiff_subset
    exact (card_union_le A B).trans (by omega)
  · intro i hi'
    exact he _ (fun h => hi' (mem_union_left _ h)) (fun h => hi' (mem_union_right _ h))
end
end AKS701.Wave
