import AKS701.WaveBinary

/-! Deduction of both relative guarantees by fixed relabeling. The
exceptional ports for the two orientations need not be disjoint. -/
namespace AKS701.Wave
open Circuit Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {Z : Param} {m n k c F : ℕ} {f : Positions m → Positions m}

def trim (k : ℕ) (f : Positions m → Positions m) (s : Positions m) := f s ∩ inner m k

theorem trim_mono (k : ℕ) (h : Monotone f) : Monotone (trim k f) :=
  fun _ _ hst => inter_subset_inter (h hst) (Subset.refl _)

theorem wrong_move {W : Positions m} {π : Equiv.Perm (Fin m)} (h : ∀ i, i ∉ W → π i = i)
    (s : Positions m) : wrong (rotate π s) ≤ wrong s + #W := by
  rw [wrong,wrong,card_rotate]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  by_cases hw : i ∈ W
  · exact mem_union_right _ hw
  apply mem_union_left
  rw [mem_inter,mem_rotate,h _ hw] at hi
  exact mem_inter.mpr hi

theorem escape_move {J : Positions m} {π : Equiv.Perm (Fin m)} (s : Positions m)
    (h : ∀ i, i ∉ fringeSet m F → π i ∉ fringeSet m k ∪ J) :
    #(rotate π s ∩ inner m F) ≤ #((s ∩ inner m k) \ J) := by
  have hsub : (rotate π s ∩ inner m F).image π ⊆ (s ∩ inner m k) \ J := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hs,hi⟩ := mem_inter.mp hi
    have hn := h i (mem_compl.mp hi)
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_rotate _ _ _).mp hs,mem_compl.mpr ?_⟩,?_⟩
    · exact fun he => hn (mem_union_left _ he)
    · exact fun he => hn (mem_union_right _ he)
  simpa only [card_image_of_injective _ π.injective] using card_le_card hsub

theorem Approx.thin (h : Approx Z c f) (hm : Monotone f) (hc : ∀ s, #(f s) = #s)
    (hk : k = ⌊2*(Z.mu*c)⌋₊) :
    ∃ J : Positions m, (#J:ℝ) ≤ 2*(Z.eps*(Z.mu*c)) ∧
      ∀ s : Positions m, (#s:ℝ) ≤ Z.mu*c →
        (#(trim k f s \ J):ℝ) ≤ Z.eps*#s ∧
        (#(trim k (dual f) s \ J):ℝ) ≤ Z.eps*#s := by
  have hb := mul_nonneg Z.mu_pos.le (Nat.cast_nonneg (α := ℝ) c)
  have h1 (s : Positions m) (hs : (#s:ℝ) ≤ 2*(Z.mu*c)) :
      (#(trim k f s):ℝ) ≤ Z.eps*(Z.mu*c) := by
    have hw : #s ≤ k := by rw [hk]; exact Nat.le_floor hs
    apply le_trans _ (h.sparse s ((Nat.cast_le.mpr (min_le_left _ _)).trans hs))
    apply Nat.cast_le.mpr
    apply card_le_card
    apply inter_subset_inter (Subset.refl _)
    intro i hi
    rw [mem_inner] at hi
    simp only [after,mem_filter,mem_univ,true_and,hc]
    omega
  have h2 (s : Positions m) (hs : (#s:ℝ) ≤ 2*(Z.mu*c)) :
      (#(trim k (dual f) s):ℝ) ≤ Z.eps*(Z.mu*c) := by
    have hw : #s ≤ k := by rw [hk]; exact Nat.le_floor hs
    have ht : pop sᶜ ≤ #s := by
      rw [pop,card_compl,Fintype.card_fin]; omega
    apply le_trans _ (h.sparse sᶜ ((Nat.cast_le.mpr ht).trans hs))
    rw [← equal_errors]
    apply Nat.cast_le.mpr
    apply card_le_card
    apply inter_subset_inter (Subset.refl _)
    intro i hi
    rw [mem_inner] at hi
    simp only [before,mem_filter,mem_univ,true_and,hc,card_compl,Fintype.card_fin]
    omega
  obtain ⟨A,ha,ha'⟩ := reserve _ (trim_mono k hm) hb Z.eps_pos.le h1
  obtain ⟨B,hb,hb'⟩ := reserve _ (trim_mono k (dual_mono hm)) hb Z.eps_pos.le h2
  refine ⟨A ∪ B,?_,?_⟩
  · have hh : (#(A ∪ B):ℝ) ≤ (#A:ℝ) + (#B:ℝ) := by exact_mod_cast card_union_le A B
    linarith
  · intro s hs
    exact ⟨(Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff (Subset.refl _) subset_union_left))).trans
      (ha' s hs),(Nat.cast_le.mpr (card_le_card
      (sdiff_subset_sdiff (Subset.refl _) subset_union_right))).trans (hb' s hs)⟩

structure Fixed (Z : Param) (c F : ℕ) (f : Positions m → Positions m) : Prop where
  bulk : ∀ s, (wrong (f s):ℝ) ≤ Z.mu*c/2
  ends : 0 < F → ∀ s : Positions m, (#s:ℝ) ≤ Z.mu*c →
    (#(trim F f s):ℝ) ≤ Z.eps*#s ∧ (#(trim F (dual f) s):ℝ) ≤ Z.eps*#s

theorem Approx.repair (h : Approx Z c f) (hm : Monotone f) (hc : ∀ s, #(f s) = #s)
    (hf : F = 0 ∨ Z.g*F = c) (hfit : 2*F ≤ m) :
    ∃ π : Equiv.Perm (Fin m), Fixed Z c F (fun s => rotate π (f s)) := by
  let B := Z.mu*c
  have hb : 0 ≤ B := mul_nonneg Z.mu_pos.le (Nat.cast_nonneg _)
  have hr := mul_le_mul_of_nonneg_right (eps_le Z) hb
  by_cases h0 : F = 0
  · refine ⟨Equiv.refl _,?_,fun hh => (hh.ne' h0).elim⟩
    intro s
    have e : rotate (Equiv.refl _) (f s) = f s := by ext; simp
    rw [e]; have := h.bulk s; unfold B at *; linarith
  have he : (F:ℝ) = 16*B := by
    have hg : (Z.g:ℝ)*F = c := by exact_mod_cast hf.resolve_left h0
    unfold B
    rw [Param.mu,← hg]; have := Z.real_g; field_simp
  let k := ⌊2*B⌋₊
  have hle : (k:ℝ) ≤ 2*B := Nat.floor_le (by positivity)
  have hfk : k ≤ F := by exact_mod_cast (show (k:ℝ) ≤ F by linarith)
  obtain ⟨J,hj,hj'⟩ := h.thin hm hc (k := k) rfl
  have hi : fringeSet m k ⊆ fringeSet m F := by
    intro i hx
    simp only [fringeSet,mem_union,before,after,mem_filter,mem_univ,true_and] at hx ⊢; omega
  have hf' : #(fringeSet m k ∪ J) ≤ #(fringeSet m F) := by
    apply (card_union_le _ _).trans
    rw [fringe_card (by omega : 2*k ≤ m),fringe_card hfit]
    have he' : 2*(k:ℝ)+(#J:ℝ) ≤ 2*(F:ℝ) := by change (#J:ℝ) ≤ 2*(Z.eps*B) at hj; linarith
    exact_mod_cast he'
  obtain ⟨π,hπ,W,hw,hw'⟩ := protect _ _ _ hi hf'
  refine ⟨π,?_,?_⟩
  · intro s
    have he' : (wrong (rotate π (f s)):ℝ) ≤ (wrong (f s):ℝ) + (#W:ℝ) := by
      exact_mod_cast wrong_move hw' (f s)
    have hw'' : (#W:ℝ) ≤ 2*(#J:ℝ) := by exact_mod_cast hw
    have := h.bulk s
    unfold B at *
    linarith
  · intro _ s hs
    obtain ⟨hl,hu⟩ := hj' s hs
    constructor
    · exact (Nat.cast_le.mpr (escape_move (f s) hπ)).trans hl
    · simp only [trim,dual,rotate_compl]
      exact (Nat.cast_le.mpr (escape_move ((f sᶜ)ᶜ) hπ)).trans hu

theorem Core.fixed (H : Core Z) (hw : 2^(54*Z.z) ≤ m) (hc : m ≤ 2*c)
    (hf : F = 0 ∨ Z.g*F = c) (hfit : 2*F ≤ m) :
    ∃ (S : ComparatorNetwork m) (e : Equiv.Perm (Fin m)),
      S.depth ≤ 56*Z.z ∧ Fixed Z c F (pattern S e) := by
  obtain ⟨S,e,hd,h⟩ := H hw hc
  obtain ⟨π,hπ⟩ := h.repair (monotone_pattern S e) (pattern_card S e) hf hfit
  refine ⟨S,π.trans e,hd,?_⟩
  have he : pattern S (π.trans e) = fun s => rotate π (pattern S e s) := by
    funext s; ext; simp [pattern]
  rw [he]; exact hπ
end
end AKS701.Wave
