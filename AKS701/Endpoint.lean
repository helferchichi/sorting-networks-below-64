import AKS701.Cuts
import AKS701.Schedule
import AKS701.Bounds
import AKS.Sort.Perm

/-!
# End-to-end reduction to routed prefixes

The two obligations for a prefix are checked on its actual execution on
permutations and its actual greedy wire times. A terminal sorter, zero-error
conclusion and global depth bound are not fields of the prefix certificate.
-/
namespace AKS701
open Finset SortingDepth Filter

variable {k m n d : ℕ}

theorem originates {α : Type} [LinearOrder α] (S : ComparatorNetwork m)
    (x : Fin m → α) (i : Fin m) : ∃ j, S.exec x i = x j := by
  unfold ComparatorNetwork.exec
  induction S.comparators generalizing x with
  | nil => exact ⟨i,rfl⟩
  | cons c cs ih =>
    obtain ⟨j,hj⟩ := ih (c.apply x)
    rw [List.foldl_cons, hj]
    rcases le_or_gt (x c.i) (x c.j) with h|h
    · exact ⟨j, by rw [c.apply_eq_of_le x h]⟩
    · exact ⟨_, c.apply_eq_swap x h j⟩

theorem sorts_of_ranks (G : ComparatorNetwork n)
    (h : ∀ p : Equiv.Perm (Fin n), Monotone (G.exec (fun i => p i))) :
    ComparatorNetwork.Sorts.{0} G := by
  intro α _ v
  obtain ⟨σ,hσ⟩ := exists_sorting_perm v
  have hx := G.exec_comp_monotone hσ (fun i => σ i)
  have hw : (v ∘ ⇑σ.symm) ∘ (fun i => σ i) = v := by ext; simp
  rw [hw] at hx
  rw [← hx]
  exact hσ.comp (h σ)

def InPlace (G : ComparatorNetwork n) : Prop :=
  ∀ (p : Equiv.Perm (Fin n)) (i : Fin n), (G.exec (fun j => p j) i).val / 512 = i.val / 512

theorem split_index (i : Fin (k*512)) :
    ∃ (u : Fin k) (v : Fin 512), i = block k 512 u v ∧ u.val = i.val / 512 := by
  refine ⟨⟨i.val/512, by omega⟩, ⟨i.val%512, by omega⟩, ?_, rfl⟩
  apply Fin.ext
  rw [block_val]
  dsimp
  omega

def ending (k : ℕ) : ComparatorNetwork (k*512) := copies (block k 512) (column 512)

theorem ending_depth : (ending k).depth ≤ A 9 :=
  (copies_depth (block_sep _ _) _).trans (column_bound (by decide))

theorem finish_sorted {G : ComparatorNetwork (k*512)} (h : InPlace G) :
    ComparatorNetwork.Sorts.{0} (G.append (ending k)) := by
  apply sorts_of_ranks
  intro p
  rw [append_exec]
  let x := G.exec (fun i => p i)
  let y := (ending k).exec x
  have hx (u : Fin k) : y ∘ block k 512 u = (column 512).exec (x ∘ block k 512 u) :=
    copies_exec (block_sep _ _) _ _ _
  have inU (u : Fin k) (v : Fin 512) : (y (block k 512 u v)).val / 512 = u.val := by
    obtain ⟨w,hw⟩ := originates (column 512) (x ∘ block k 512 u) v
    have hy : y (block k 512 u v) = x (block k 512 u w) :=
      (congrFun (hx u) v).trans hw
    rw [hy, show (x (block k 512 u w)).val / 512 = _ from h p _, block_val]
    omega
  change Monotone y
  intro i j hij
  obtain ⟨u,v,ei,hu⟩ := split_index i
  obtain ⟨r,s,ej,hr⟩ := split_index j
  rw [ei,ej]
  have hur : u ≤ r := by rw [Fin.le_def]; omega
  rcases hur.eq_or_lt with e|hLt
  · subst r
    have hvs : v ≤ s := by
      rw [ei,ej] at hij
      exact (block k 512 u).le_iff_le.mp hij
    have hm : Monotone (y ∘ block k 512 u) := by
      rw [hx]
      exact column_sorts _ _ _
    exact hm hvs
  · have := inU u v
    have := inU r s
    rw [Fin.le_def]
    omega

theorem finish_network (hn : n = k*512) (G : ComparatorNetwork n) (h : InPlace G) :
    ∃ S : ComparatorNetwork n, ComparatorNetwork.Sorts.{0} S ∧ S.depth ≤ G.depth + A 9 := by
  subst n
  exact ⟨G.append (ending k), finish_sorted h,
    (G.depth_append_le _).trans (Nat.add_le_add_left ending_depth _)⟩

/-- Tests on the actual output of an unsorted prefix. The first direction
counts low ranks in the sibling suffix, the second high ranks in the prefix.
Using global, unguarded rank endpoints is valid at the meeting state. -/
def lowTest (v : Fin n → Fin n) (b : ℕ) : Finset (Fin n) :=
  univ.filter fun w => w.val / 4096 = b / 8 ∧ b ≤ w.val / 512 ∧ (v w).val < b*512

def highTest (v : Fin n → Fin n) (b : ℕ) : Finset (Fin n) :=
  univ.filter fun w => w.val / 4096 = b / 8 ∧ w.val / 512 ≤ b ∧ (b+1)*512 ≤ (v w).val

def History (d : ℕ) (G : ComparatorNetwork (8^d)) : Prop :=
  ∀ (p : Equiv.Perm (Fin (8^d))) (b : ℕ), b < 8^(lastLevel d) →
    Cut.Deriv (finalTime d) 512 0 (lowTest (G.exec (fun i => p i)) b).card ∧
    Cut.Deriv (finalTime d) 512 0 (highTest (G.exec (fun i => p i)) b).card

theorem meeting_size (hd : 10 ≤ d) : 8^d = 8^(lastLevel d)*512 := by
  rw [show 512 = 8^3 by decide, ← pow_add, show lastLevel d + 3 = d by unfold lastLevel; omega]

theorem History.pure {G : ComparatorNetwork (8^d)} (h : History d G) (hd : 10 ≤ d) :
    InPlace G := by
  intro p i
  have hi := i.isLt.trans_le (meeting_size hd).le
  have hb : i.val / 512 < 8^(lastLevel d) := by omega
  obtain ⟨hl,hh⟩ := h p _ hb
  have hlo := filter_eq_empty_iff.mp (card_eq_zero.mp hl.zero) (mem_univ i)
  have hhi := filter_eq_empty_iff.mp (card_eq_zero.mp hh.zero) (mem_univ i)
  omega

/-- Alternative sufficient condition for the endpoint. The final proof in
`Tree.power` uses `Circuit.realize` directly and does not assume `Routed`. -/
def Routed (d : ℕ) : Prop :=
  ∃ G : ComparatorNetwork (8^d), Timed d G ∧ History d G

theorem power_of_routing (hd : 10 ≤ d) (h : Routed d) : PowerWitness d := by
  obtain ⟨G,ht,hh⟩ := h
  obtain ⟨S,hs,hS⟩ := finish_network (meeting_size hd) G (hh.pure hd)
  exact ⟨S,hs,(Nat.add_le_add_right hS _).trans (ht.depth hd)⟩

theorem claim_of_routing (h : ∀ d, 153 ≤ d → Routed d) :
    (∀ d, 10 ≤ d → PowerWitness d) ∧
    (∀ n : ℕ, 2^27 < n → (minimum n:ℝ) ≤ 701/3 * Real.logb 2 n - 1491) ∧
    (∀ n : ℕ, 0 < n → (minimum n:ℝ) ≤ 701/3 * Real.logb 2 n) ∧
    limsup (fun n : ℕ => (minimum n:ℝ) / Real.logb 2 n) atTop ≤ 701/3 := by
  have hr : Remaining := fun d hd => power_of_routing (by omega) (h d hd)
  refine ⟨?_,fun n hn => (offset_of_remaining hr hn).minimum,
    fun n hn => all_of_remaining hr hn,limsup_of_remaining hr⟩
  intro d hd
  by_cases hu : d ≤ 152
  · exact finite_power hd hu
  · exact hr d (by omega)

end AKS701
