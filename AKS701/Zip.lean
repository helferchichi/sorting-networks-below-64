module
public import AKS701.Parallel

@[expose] public section
/-!
# Odd-even combining layers

Each pass compares odd wire 2j+1 with even wire 2(j+s). It changes
the two lengths of the zero prefixes from (a,b) to
(min a (b+s), max b (a-s)). The gap bound is halved.
-/
namespace AKS701

variable {m : ℕ}

def AtCut (x : Fin m → Bool) (a : ℕ) : Prop :=
  ∀ i, x i = true ↔ a ≤ i.val

theorem AtCut.monotone {x : Fin m → Bool} {a : ℕ} (h : AtCut x a) : Monotone x := by
  intro i j hij
  cases hi : x i
  · exact Bool.false_le _
  · rw [(h j).mpr (((h i).mp hi).trans hij)]

def TwoCuts (x : Fin (m*2) → Bool) (a b : ℕ) : Prop :=
  AtCut (x ∘ lane m 0) a ∧ AtCut (x ∘ lane m 1) b

theorem TwoCuts.close {x : Fin (m*2) → Bool} {a b : ℕ}
    (h : TwoCuts (m := m) x a b) (h₁ : b ≤ a) (h₂ : a ≤ b+1) :
    AtCut x (a+b) := by
  intro i
  let j : Fin m := ⟨i.val / 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one i.val with p|p
  · have he : i = lane m 0 j := Fin.ext (by change i.val = i.val / 2 * 2 + 0; omega)
    rw [he, ← Function.comp_apply (f := x) (g := ⇑(lane m 0)), h.1, lane_val]
    change _ ↔ _ ≤ _ + 0
    omega
  · have he : i = lane m 1 j := Fin.ext (by change i.val = i.val / 2 * 2 + 1; omega)
    rw [he, ← Function.comp_apply (f := x) (g := ⇑(lane m 1)), h.2, lane_val]
    change _ ↔ _ ≤ _ + 1
    omega

def crossing (m s : ℕ) (hs : 0 < s) (j : Fin (m-s)) : Comparator (m*2) :=
  ⟨lane m 1 ⟨j, by omega⟩, lane m 0 ⟨j.val+s, by omega⟩, by
    change j.val*2+1 < (j.val+s)*2+0
    omega⟩

def pass (m s : ℕ) (hs : 0 < s) : ComparatorNetwork (m*2) :=
  ⟨(List.finRange (m-s)).map (crossing m s hs)⟩

theorem pass_parallel (s : ℕ) (hs : 0 < s) :
    IsParallelLayer (pass m s hs).comparators := by
  apply List.pairwise_map.mpr
  apply (List.nodup_finRange (m-s)).imp
  intro i j hij
  have h : i.val ≠ j.val := fun e => hij (Fin.ext e)
  simp only [Comparator.overlaps, crossing, Fin.ext_iff, lane_val,
    Fin.val_zero, Fin.val_one]
  omega

theorem pass_depth (s : ℕ) (hs : 0 < s) : (pass m s hs).depth ≤ 1 :=
  depth_le_of_decomposition _ [(pass m s hs).comparators]
    ⟨fun l hl => by simp at hl; subst l; exact pass_parallel s hs, by simp⟩

theorem pass_cut (s : ℕ) (hs : 0 < s) {a b : ℕ} (ha : a ≤ m)
    (x : Fin (m*2) → Bool) (hx : TwoCuts (m := m) x a b) :
    TwoCuts (m := m) ((pass m s hs).exec x) (min a (b+s)) (max b (a-s)) := by
  have hcmp := Bitonic.foldl_parallel _ (pass_parallel (m := m) s hs) x
  have cmp (j : Fin (m-s)) := hcmp (crossing m s hs j)
    (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  have he (i : Fin m) : x (lane m 0 i) = true ↔ a ≤ i.val := hx.1 i
  have ho (i : Fin m) : x (lane m 1 i) = true ↔ b ≤ i.val := hx.2 i
  constructor
  · intro i
    rw [Function.comp_apply]
    by_cases hi : s ≤ i.val
    · let j : Fin (m-s) := ⟨i.val-s, by omega⟩
      have hc := (cmp j).2
      have ei : (⟨j.val+s, by have := j.isLt; omega⟩ : Fin m) = i :=
        Fin.ext (Nat.sub_add_cancel hi)
      simp only [crossing, ei] at hc
      unfold ComparatorNetwork.exec
      rw [hc, Bitonic.max_eq_true, ho, he]
      dsimp [j]
      omega
    · have ht : (pass m s hs).exec x (lane m 0 i) = x (lane m 0 i) := by
        apply foldl_comparators_outside
        intro c hc
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
        simp only [crossing, ne_eq, Fin.ext_iff, lane_val, Fin.val_zero, Fin.val_one]
        omega
      rw [ht, he]
      omega
  · intro i
    rw [Function.comp_apply]
    by_cases hi : i.val+s < m
    · let j : Fin (m-s) := ⟨i.val, by omega⟩
      have hc := (cmp j).1
      simp only [crossing, j, Fin.eta] at hc
      unfold ComparatorNetwork.exec
      rw [hc, Bitonic.min_eq_true, ho, he]
      dsimp only
      omega
    · have ht : (pass m s hs).exec x (lane m 1 i) = x (lane m 1 i) := by
        apply foldl_comparators_outside
        intro c hc
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
        simp only [crossing, ne_eq, Fin.ext_iff, lane_val, Fin.val_zero, Fin.val_one]
        omega
      rw [ht, ho]
      omega

/-- Combine even and odd lanes with initial zero-count difference at most 2^u. -/
def zipper (m : ℕ) : ℕ → ComparatorNetwork (m*2)
  | 0 => ⟨[]⟩
  | u+1 => (pass m (2^u) (Nat.two_pow_pos u)).append (zipper m u)

theorem zipper_depth (u : ℕ) : (zipper m u).depth ≤ u := by
  induction u with
  | zero => rw [zipper, depth_nil]
  | succ u ih =>
    rw [zipper]
    exact (ComparatorNetwork.depth_append_le _ _).trans
      ((Nat.add_le_add (pass_depth _ _) ih).trans (by omega))

theorem zipper_spec (u : ℕ) {a b : ℕ} (x : Fin (m*2) → Bool) (ha : a ≤ m)
    (hb : b ≤ a) (hg : a ≤ b+2^u) (hx : TwoCuts (m := m) x a b) :
    AtCut ((zipper m u).exec x) (a+b) := by
  induction u generalizing a b x with
  | zero => exact hx.close hb hg
  | succ u ih =>
    rw [zipper, append_exec]
    rw [pow_succ] at hg
    have hc := pass_cut _ (Nat.two_pow_pos u) ha x hx
    have h := ih _ (min_le_left a (b+2^u) |>.trans ha) (by omega) (by omega) hc
    rwa [show min a (b+2^u) + max b (a-2^u) = a+b by omega] at h

end AKS701
