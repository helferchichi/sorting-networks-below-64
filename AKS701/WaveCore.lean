import AKS701.WavePositions
import AKS701.WaveBound

/-! Closing the formal transfer. The only remaining hypothesis here is
Core, a binary approximate-ordering statement without fringe guarantees.
The transfer pays for real wires, the root, arbitrary n, and the limit. -/
namespace AKS701.Wave
open Circuit Finset SortingDepth Filter
noncomputable section
set_option maxHeartbeats 1200000
variable {Z : Param} {m n j c F d : ℕ}

def visibleSlots (x : Fin m → Key n) (i : Fin m) : Slot n := ↑(x i)
theorem slots_contents (x : Fin m → Key n) :
    contents (visibleSlots x) = (↑(List.ofFn x):Data n) := by
  rw [section_all]
  simp [contents,visibleSlots,sectionOf]

theorem slots_word (x : Fin m → Key n) (p : Input n) (b : ℕ) :
    test p b ∘ visibleSlots x = word (mask p b x) := by
  funext i; simp [visibleSlots,word,mask]

theorem emulate_visible (S : ComparatorNetwork m) (e : Equiv.Perm (Fin m))
    (x : Fin m → Key n) (s : ℕ) (hd : S.depth ≤ d) :
    ∃ y : Fin m → Key n, Build (stamp s (↑(List.ofFn x) : Data n))
      (stamp (s+d) (↑(List.ofFn y):Data n)) ∧
      ∀ p b, mask p b y = pattern S e (mask p b x) := by
  obtain ⟨v,hv,he⟩ := emulate S (visibleSlots x) s hd
  have h0 : test (1 : Input n) n ∘ visibleSlots x = fun _ => false := by
    funext i; simp [visibleSlots,Nat.not_le.mpr (x i 1).isLt]
  have ht := he 1 n
  rw [h0,S.exec_eq_of_monotone (monotone_const)] at ht
  have hl (i : Fin m) : ∃ a : Key n, v i = ↑a := by
    have hz : test (1 : Input n) n (v i) = false := congrFun ht i
    generalize v i = b at *
    induction b using WithTop.recTopCoe with
    | top => simp at hz
    | coe b => exact ⟨b,rfl⟩
  choose z hz using hl
  have hl' : v = visibleSlots z := funext hz
  rw [hl',slots_contents,slots_contents] at hv
  refine ⟨z ∘ e,?_,?_⟩
  · have hperm : (↑(List.ofFn (z ∘ e)):Data n) = ↑(List.ofFn z) := by
      rw [section_all,section_all]
      exact Equiv.sum_comp e (fun i => ({z i}:Data n))
    rw [hperm]; exact hv
  · intro p b; ext i
    have h := he p b
    rw [hl',slots_word,slots_word] at h
    rw [mem_pattern,← h]
    simp [mask,word]

theorem Core.large (H : Core Z) : Large Z := by
  intro n c F M s hm hcf hf hfit
  obtain ⟨S,e,hd,h⟩ := H.fixed hm hcf hf hfit
  let x : Fin M.card → Key n := fun i => M.toList.get (Fin.cast (by simp : M.card = M.toList.length) i)
  have hx : List.ofFn x = M.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'; simp [x]
  obtain ⟨y,hb,he⟩ := emulate_visible S e x s hd
  rw [hx,Multiset.coe_toList] at hb
  exact ⟨List.ofFn y,hb,h.transfer x y hfit he⟩

theorem limsup_84_of_core (H : ∀ Z : Param, 5 ∣ Z.z → Core Z) :
    limsup (fun n : ℕ => (minimum n : ℝ) / Real.logb 2 n) atTop ≤ 84 :=
  limsup_84_of_large (fun Z h => Core.large (H Z h))

theorem below_100_of_core (H : Core Ten) (H₂ : Core Ten.twice)
    (hn : 230000000 ≤ Real.logb 2 n) : Achieved n (99*Real.logb 2 n) :=
  below_100 H.large H₂.large hn

theorem at_85_of_core (H : Core TwentyFive) (H₂ : Core TwentyFive.twice)
    (hn : 13000000000 ≤ Real.logb 2 n) : Achieved n (85*Real.logb 2 n) :=
  at_85 H.large H₂.large hn

end
end AKS701.Wave
