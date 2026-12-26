import AKS701.Packets

/-! Two lists with unequal lengths and asymmetric arrivals. The old
1024-piece calculation is retained for comparison only. -/
namespace AKS701.Circuit
open Finset
noncomputable section
variable {n m k b d u t : ℕ}

def peaks (x : Fin m → Slot n) (y : Fin k → Slot n) :=
  Fin.append x (y ∘ Fin.revPerm)

theorem peaks_contents (x : Fin m → Slot n) (y : Fin k → Slot n) :
    contents (peaks x y) = contents x + contents y := by
  rw [contents,Fin.sum_univ_add]
  simp only [peaks,Fin.append_left,Fin.append_right,Function.comp_apply]
  exact congrArg (contents x + ·) (Equiv.sum_comp Fin.revPerm (fun j => live (y j)))

theorem peaks_window {x : Fin m → Slot n} {y : Fin k → Slot n}
    (hx : Monotone x) (hy : Monotone y) (p : Input n) (b : ℕ) :
    Bitonic.Window (test p b ∘ peaks x y) := by
  obtain ⟨r,hr⟩ := Bitonic.mono_thr _ ((test_mono p b).comp hx)
  obtain ⟨s,hs⟩ := Bitonic.mono_thr _ ((test_mono p b).comp hy)
  refine ⟨min r m, m+k-min s k, Or.inl ?_⟩
  intro i
  induction i using Fin.addCases with
  | left i =>
    simp only [peaks,Function.comp_apply,Fin.append_left,Fin.val_castAdd]
    rw [← Function.comp_apply (f := test p b) (g := x),hr]
    omega
  | right j =>
    simp only [peaks,Function.comp_apply,Fin.append_right,Fin.val_natAdd]
    rw [← Function.comp_apply (f := test p b) (g := y),hs]
    change s ≤ k-(j.val+1) ↔ _
    omega

theorem combine_aux {x : Fin m → Slot n} {y : Fin k → Slot n}
    (hx : Monotone x) (hy : Monotone y) (hw : m+k = 2^b) (t : ℕ) :
    ∃ z : Packet n, Ordered z ∧
      Build (stamp t (contents x + contents y)) (stamp (t+b) z) := by
  have hh (N : ℕ) (v : Fin N → Slot n) (he : N = 2^b)
      (hm : ∀ p r, Bitonic.Window (test p r ∘ v)) :
      ∃ z : Packet n, Ordered z ∧ Build (stamp t (contents v)) (stamp (t+b) z) := by
    subst N
    exact ordered_output (Bitonic.bitonicMerge b) v t (Bitonic.bitonicMerge_depth_le b)
      (fun p r => Bitonic.bitonicMerge_sorts b _ (hm p r))
  rw [← peaks_contents]
  exact hh _ _ hw (peaks_window hx hy)

theorem combine {x y : Packet n} (hx : Ordered x) (hy : Ordered y)
    (hw : x.length+y.length ≤ 2^b) (t : ℕ) :
    ∃ z : Packet n, Ordered z ∧
      Build (stamp t ((x : Data n) + (y : Data n))) (stamp (t+b) z) := by
  obtain ⟨f,hf,hf'⟩ := prepare_eq x (m := 2^b-y.length) (by omega)
  obtain ⟨g,hg,hg'⟩ := prepare_eq y le_rfl
  rw [← hf,← hg]
  exact combine_aux (hf' hx) (hg' hy) (by omega) t

theorem meet {x y : Packet n} (hx : Ordered x) (hy : Ordered y)
    (hw : x.length+y.length ≤ 2^b) (hd : d+b ≤ t) (hu : u+b ≤ t) :
    ∃ z : Packet n, Ordered z ∧
      Build (stamp d (x : Data n) + stamp u (y : Data n)) (stamp t z) := by
  obtain ⟨z,hz,h⟩ := combine hx hy hw (t-b)
  rw [stamp_add,Nat.sub_add_cancel (by omega : b ≤ t)] at h
  exact ⟨z,hz,((Build.later _ (by omega : d ≤ t-b)).join
    (.later _ (by omega : u ≤ t-b))).trans h⟩

def bundle (x : Fin 1024 → Packet n) : Data n := ∑ i, (x i : Data n)

/-- A downward column and 1024 upward packets. Only the latter are
charged the 143 layers. The final column sort is handled separately. -/
theorem large_column (x : Packet n) (y : Fin 1024 → Packet n)
    (hx : Ordered x) (hy : ∀ i, Ordered (y i)) (hl : ∀ i, (y i).length ≤ 512)
    (hw : x.length + (bundle y).card ≤ 2^19)
    (hd : d+186 ≤ t) (hu : u+329 ≤ t) :
    ∃ z : Packet n, Ordered z ∧
      Build (stamp d x + stamp u (bundle y)) (stamp (t-A 18) z) := by
  obtain ⟨v,hv,h⟩ := merge_1024 y hy hl u
  have hlen : (bundle y).card = v.length := h.size
  rw [hlen] at hw
  have := budgets
  obtain ⟨z,hz,he⟩ := meet hx hv hw (d := d) (u := u+143) (t := t-A 18)
    (by omega) (by omega)
  exact ⟨z,hz,((Build.refl _).join h).trans he⟩

/-- At a small receiver the upward volume can be sorted outright. -/
theorem small_column (x : Packet n) (Y : Data n) (hx : Ordered x)
    (huv : Y.card ≤ 2^24) (hw : x.length + Y.card ≤ 2^25)
    (hd : d+186 ≤ t) (hu : u+319 ≤ t) :
    ∃ z : Packet n, Ordered z ∧ Build (stamp d x + stamp u Y) (stamp t z) := by
  obtain ⟨v,hv,h⟩ := sort Y huv u
  have hlen : Y.card = v.length := h.size
  rw [hlen] at hw
  have := budgets
  obtain ⟨z,hz,he⟩ := meet hx hv hw (d := d) (u := u+A 24) (t := t)
    (by omega) (by omega)
  exact ⟨z,hz,((Build.refl _).join h).trans he⟩

end
end AKS701.Circuit
