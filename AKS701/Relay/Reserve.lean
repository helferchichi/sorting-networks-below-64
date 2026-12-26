import AKS701.Relay.Readout
import AKS701.WaveCore

/-! The same fixed reserve argument with the new precision parameter.
It applies to all binary words, even though the two parts of a packet
are wired at different times. -/
namespace AKS701.Relay
open Circuit Finset
open Wave (Positions wrong pop pattern rotate rotate_compl fringeSet inner trim dual equal_errors
  mem_inner reserve trim_mono dual_mono fringe_card protect wrong_move escape_move
  mask wrong_mask full_low full_high section_inner low_section high_section pattern_card)
noncomputable section
set_option maxHeartbeats 1200000
variable {Z : Param} {m n k c F : ℕ} {f : Positions m → Positions m}

structure Approx (Z : Param) (c : ℕ) (f : Positions m → Positions m) : Prop where
  bulk : ∀ s, (wrong (f s):ℝ) ≤ Z.mu*c/120
  sparse : ∀ s, (pop s:ℝ) ≤ 2*(Z.mu*c) → (wrong (f s):ℝ) ≤ Z.eps*(Z.mu*c)


theorem eps_le (Z : Param) : Z.eps ≤ 1/16384 := by
  have hr : (32:ℝ) ≤ Z.r := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by have := Z.large; omega : 5 ≤ Z.z) :
      2^5 ≤ Z.r)
  rw [Param.eps]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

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
  bulk : ∀ s, (wrong (f s):ℝ) ≤ Z.mu*c/112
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
  have he : (F:ℝ) = 3*B := by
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


theorem Fixed.transfer {S : ComparatorNetwork m} {e : Equiv.Perm (Fin m)}
    (h : Fixed Z c F (pattern S e)) (x y : Fin m → Key n) (hf : 2*F ≤ m)
    (he : ∀ p b, mask p b y = pattern S e (mask p b x)) :
    Local Z c F (List.ofFn y) := by
  constructor
  · intro p b; rw [show E p b (List.ofFn y) = Wave.E p b (List.ofFn y) from rfl,wrong_mask,he]; exact h.bulk _
  intro hF p b
  rw [show middle (List.ofFn y) F = Wave.middle (List.ofFn y) F from rfl,full_low,full_high,section_inner y hf,low_section,high_section,he]
  have hh : #(pattern S e (mask p b x))ᶜ = #(mask p b x)ᶜ := by
    rw [card_compl,card_compl,pattern_card]
  rw [hh,pattern_card]
  constructor
  · intro hs; exact (h.ends hF _ hs).1
  · intro hs
    have ht := (h.ends hF _ hs).2
    simpa only [trim,dual,compl_compl] using ht

end
end AKS701.Relay
