import AKS701.LawGate

/-! Compile a finite-ported Net with arbitrary fixed output order to a
standard ComparatorNetwork. The remaining permutation is determined on
the identity input; it cannot depend on the bits being sorted. -/
namespace AKS701.Law
open Finset Real Circuit Wave
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {m n k : ℕ}

theorem zeros_eq (x : Bits (Fin m)) : marks x = (Wave.zeros x)ᶜ := by
  ext i; simp [Wave.zeros]
theorem num_zeros (x : Bits (Fin m)) : num x = m-#(Wave.zeros x) := by
  rw [num,zeros_eq,card_compl,Fintype.card_fin]
theorem word_zeros (s : Positions m) : Wave.zeros (word s) = s := by ext; simp [word,Wave.zeros]

theorem realize_bits (x : Bits (Fin m)) :
    ∃ (p : Input m) (r : ℕ), (fun i => decide (r ≤ (p i).val)) = x := by
  let r := #(Wave.zeros x)
  have hr : r ≤ m := by simpa [r] using card_le_univ (Wave.zeros x)
  let u (i : Fin m) := decide (r ≤ i.val)
  have he : marks u = after m r := by ext i; simp [u,after]
  have hn : num u = num x := by rw [num,he,card_sides _ _ hr,num_zeros]
  obtain ⟨p,hp⟩ := exists_perm hn
  exact ⟨p,r,hp⟩

theorem Net.compile {f : Bits (Fin m) → Bits (Fin m)} (h : Net k f) :
    ∃ (G : ComparatorNetwork m) (e : Equiv.Perm (Fin m)), G.depth ≤ k ∧
      ∀ s, pattern G e s = Wave.zeros (f (word s)) := by
  let x (i : Fin m) : Key m := fun p => p i
  obtain ⟨y,hb,ht⟩ := h.build x 0
  rw [zero_add] at hb
  obtain ⟨G,b,hG,he⟩ := hb.present (initial m)
  have hw (i : Fin m) : ∃ j, y j = signal G i ∧ b i = k := by
    have hm : (signal G i,b i) ∈ stamp k (bagOf y) := by
      rw [← he]; exact Multiset.mem_sum.mpr ⟨i,mem_univ _,by simp [label,single]⟩
    obtain ⟨a,ha,hh⟩ := Multiset.mem_map.mp hm
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
    obtain ⟨j,_,hj⟩ := Multiset.mem_sum.mp ha
    exact ⟨j,(Multiset.mem_singleton.mp hj).symm.trans h₁,h₂.symm⟩
  choose d hd using hw
  have hi : Function.Injective d := by
    intro i j hij
    have h0 (u : Fin m) : signal G u 1 = u :=
      congrFun (G.exec_eq_of_monotone (monotone_id : Monotone (id : Fin m → Fin m))) u
    rw [← h0 i,← h0 j,← (hd i).1,← (hd j).1,hij]
  let e := Equiv.ofBijective d (Finite.injective_iff_bijective.mp hi)
  refine ⟨G,e.symm,depth_of_wireTime G (fun i => (hG i).trans_eq (hd i).2),?_⟩
  intro s
  obtain ⟨p,r,hp⟩ := realize_bits (word s)
  let g (i : Fin m) := decide (r ≤ i.val)
  have hm : Monotone g := by
    intro i j hij; simp only [g,Bool.le_iff_imp,decide_eq_true_eq]; exact fun hi => hi.trans hij
  have hg := G.exec_comp_monotone hm (fun i => p i)
  have hw' : g ∘ (fun i => p i) = word s := hp
  rw [hw'] at hg
  have h₁ := ht p r
  rw [show readBits x p r = word s from hp] at h₁
  ext i
  have h₂ : y i = signal G (e.symm i) := by
    have hh : y (e (e.symm i)) = signal G (e.symm i) := (hd _).1
    simpa using hh
  rw [mem_pattern,mem_zeros,← h₁,← hg,readBits,h₂]
  rfl

theorem ham_card (x y : Bits A) : ham x y = (#{i | x i ≠ y i}:ℝ) := by
  unfold ham delta
  simp_rw [← ite_not (x _ = y _)]
  rw [sum_boole]

theorem wrong_le (x y : Bits (Fin m)) (h : Monotone y) : (wrong (Wave.zeros x):ℝ) ≤ ham x y := by
  rw [ham_card]
  by_cases h₀ : ∃ i : Fin m, #(Wave.zeros x) ≤ i.val ∧ y i = false
  · obtain ⟨i,hi,he⟩ := h₀
    rw [← equal_errors]
    apply Nat.cast_le.mpr; apply card_le_card
    intro j hj
    simp only [mem_inter,mem_compl,mem_zeros,before,mem_filter,mem_univ,true_and] at hj
    have hj' : y j = false := by
      have hle := h (show j ≤ i from hj.2.le.trans hi)
      rw [he] at hle; exact le_antisymm hle (by simp)
    exact mem_filter.mpr ⟨mem_univ _,hj' ▸ hj.1⟩
  · apply Nat.cast_le.mpr; apply card_le_card
    intro i hi
    simp only [mem_inter,mem_zeros,after,mem_filter,mem_univ,true_and] at hi
    exact mem_filter.mpr ⟨mem_univ _,fun he => h₀ ⟨i,hi.2,he.symm.trans hi.1⟩⟩

def bypass (D : Type) (f : Bits A → Bits B) (x : Bits (A ⊕ D)) : Bits (B ⊕ D) :=
  Sum.elim (f (x ∘ Sum.inl)) (x ∘ Sum.inr)

theorem Net.bypass {f : Bits A → Bits B} (h : Net k f) (D : Type) [Fintype D] :
    Net k (Law.bypass D f) := by
  refine ⟨?_,?_,?_⟩
  · intro x y hx i
    cases i with
    | inl i => exact h.mono (show x ∘ Sum.inl ≤ y ∘ Sum.inl from fun i => hx _) i
    | inr i => exact hx (Sum.inr i)
  · intro x
    rw [num_sum,num_sum,Fintype.sum_sum_type,Fintype.sum_sum_type]
    apply congrArg₂ (·+·) _ rfl
    simpa only [num_sum] using h.conserve (x ∘ Sum.inl)
  · intro n x s
    obtain ⟨y,hy,hm⟩ := h.build (x ∘ Sum.inl) s
    refine ⟨Sum.elim y (x ∘ Sum.inr),?_,?_⟩
    · rw [bagOf,bagOf,Fintype.sum_sum_type,Fintype.sum_sum_type,stamp_add,stamp_add]
      exact hy.join (.later _ (Nat.le_add_right _ _))
    · intro p r
      funext i; cases i with
      | inl i => exact congrFun (hm p r) i
      | inr i => rfl

theorem ham_bypass (D : Type) [Fintype D] (f : Bits A → Bits B) (x : Bits (A ⊕ D))
    (y : Bits (B ⊕ D)) : ham (bypass D f x) y ≤ ham (f (x ∘ Sum.inl)) (y ∘ Sum.inl) + N D := by
  rw [ham,Fintype.sum_sum_type]
  exact add_le_add le_rfl (ham_le (x ∘ Sum.inr) (y ∘ Sum.inr))

end
end AKS701.Law
