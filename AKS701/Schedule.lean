import AKS701.Column
import Mathlib.Tactic

/-!
# The time window and asynchronous cost model

The boundary theorems have no finite search cutoff. Depth accounting below
uses exactly the wire-time fold from the comparator-network definition.
-/
namespace AKS701

def finalTime (d : ℕ) := 3*d-11
def lastLevel (d : ℕ) := d-3
def logCap (d t i : ℕ) : ℤ := 3*(d:ℤ)+3*i-2*t-4
def lo (d t : ℕ) := (2*t+8-3*d+2)/3
def top (d t : ℕ) := lo d t + (lo d t+t)%2
def phase (t : ℕ) := (t-1)%3
def bot (t : ℕ) := (t-1)/3+phase t+1
def Active (d t i : ℕ) := top d t ≤ i ∧ i ≤ bot t ∧ t%2 = i%2

variable {d t i : ℕ}

theorem top_spec (d t : ℕ) :
    (top d t)%2 = t%2 ∧ 4 ≤ logCap d t (top d t) ∧
    ∀ i, i%2 = t%2 → 4 ≤ logCap d t i → top d t ≤ i := by
  unfold top lo logCap
  refine ⟨by omega, by omega, ?_⟩
  intro i hi hc
  omega

theorem bot_spec (ht : 1 ≤ t) :
    (bot t)%2 = t%2 ∧ ∀ d, logCap d t (bot t) = 3*((d:ℤ)-bot t) + 4*phase t ∧
    ∀ i, i%2 = t%2 → 3*((d:ℤ)-i) ≤ logCap d t i → bot t ≤ i := by
  unfold bot phase logCap
  refine ⟨by omega, fun d => ⟨by omega, ?_⟩⟩
  intro i hi hc
  omega

theorem range_spec (hd : 10 ≤ d) (ht : 1 ≤ t) (he : t ≤ finalTime d) :
    top d t ≤ bot t ∧ bot t ≤ d ∧
    (1 < t → t < finalTime d → top d t + 2 ≤ bot t) := by
  unfold top lo bot phase finalTime at *
  omega

theorem start_boundary (hd : 10 ≤ d) :
    top d 1 = 1 ∧ bot 1 = 1 ∧ logCap d 1 1 = 3*(d:ℤ)-3 := by
  unfold top lo bot phase logCap
  omega

theorem stop_boundary (hd : 10 ≤ d) :
    top d (finalTime d) = lastLevel d ∧ bot (finalTime d) = lastLevel d ∧
    logCap d (finalTime d) (lastLevel d) = 9 := by
  unfold top lo bot phase finalTime lastLevel logCap
  omega

theorem move_boundary (d : ℕ) (ht : 1 ≤ t) :
    (top d (t+1)+1 = top d t ∨ top d t+1 = top d (t+1)) ∧
    (bot (t+1)+1 = bot t ∨ bot t+1 = bot (t+1)) ∧
    top d t ≤ top d (t+2) ∧ bot t ≤ bot (t+2) ∧
    (bot (t+1)+1 = bot t ↔ phase t = 2) := by
  unfold top lo bot phase
  omega

theorem guard_integrality (h : Active d t i) :
    (top d t < i → 10 ≤ logCap d t i) ∧
    (top d (t+1) < i → 9 ≤ logCap d t i) ∧
    (0 < i → i < top d (t+1) → logCap d t i < 9) := by
  unfold Active top lo logCap at *
  omega

theorem new_level_empty (d t i : ℕ) (ht : 1 ≤ t)
    (hn : Active d (t+2) i) (ho : ¬ Active d t i) :
    bot t + 2 ≤ i := by
  unfold Active top lo bot phase at *
  omega

theorem cap_step (d t i : ℕ) :
    logCap d (t+1) (i+1) = logCap d t i + 1 ∧
    logCap d (t+1) i = logCap d t (i+1) - 5 ∧
    logCap d (t+2) i = logCap d t i - 4 := by
  unfold logCap
  omega

/-- A critical path to a splitting node. A faster operation may consume
any nonnegative number of layers up to its directional budget. -/
inductive Path : ℕ → ℕ → ℕ → Prop
  | first {w} (h : w ≤ 2*A 24 + A 18) : Path 1 1 w
  | down {t i w c} (p : Path t i w) (hc : c ≤ 19 + A 18) :
      Path (t+1) (i+1) (w+c)
  | up {t i w c} (p : Path t (i+1) w) (hc : c ≤ A 10 + 10*9 + 19 + A 18) :
      Path (t+1) i (w+c)

theorem costs :
    2*A 24 + A 18 = 755 ∧ 19 + A 18 = 186 ∧ A 10 + 10*9 + 19 + A 18 = 329 ∧
    A 24 + 25 ≤ 329 ∧ 25 ≤ 186 ∧ A 14 ≤ 186 ∧ A 9 ≤ 186 ∧ A 9 = 43 := by
  decide +kernel

theorem Path.clock {w : ℕ} (p : Path t i w) :
    2*w + 143*i ≤ 1138 + 515*t ∧ i%2 = t%2 := by
  have hh := costs
  induction p <;> omega

theorem Path.longest {a b : ℕ} (x : Path t i a) (y : Path t i b) : Path t i (max a b) := by
  rcases le_total a b with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

def Arrives (d w : ℕ) :=
  Path (finalTime d - 1) (lastLevel d - 1) w ∨
  Path (finalTime d - 1) (lastLevel d + 1) w

theorem Arrives.finish {w : ℕ} (h : Arrives d w) (hd : 10 ≤ d) :
    w + A 9 + 2192 ≤ 701*d := by
  have ha := costs
  rcases h with p|p <;> have hh := p.clock <;>
    unfold finalTime lastLevel at hh <;> omega

def wireTime {n : ℕ} (G : ComparatorNetwork n) : Fin n → ℕ :=
  (G.comparators.foldl depthStep (fun _ => 0,0)).1

theorem depth_of_wireTime {n D : ℕ} (G : ComparatorNetwork n)
    (h : ∀ w, wireTime G w ≤ D) : G.depth ≤ D := by
  suffices ∀ (cs : List (Comparator n)) (s : (Fin n → ℕ) × ℕ),
      (s.2 ≤ D ∨ ∃ k, D < s.1 k) →
      ((cs.foldl depthStep s).2 ≤ D ∨ ∃ k, D < (cs.foldl depthStep s).1 k) by
    exact (this G.comparators (fun _ => 0,0) (Or.inl (Nat.zero_le _))).resolve_right
      (fun ⟨w,hw⟩ => (h w).not_gt hw)
  intro cs
  induction cs with
  | nil => exact fun _ hh => hh
  | cons c cs ih =>
    intro s hh
    rw [List.foldl_cons]
    apply ih
    by_cases hg : D < max (s.1 c.i) (s.1 c.j) + 1
    · exact Or.inr ⟨c.j, by simpa [depthStep] using hg⟩
    rcases hh with he | ⟨k,hk⟩
    · left; simp only [depthStep]; omega
    · right; refine ⟨k,?_⟩
      have hi : k ≠ c.i := by intro e; subst k; omega
      have hj : k ≠ c.j := by intro e; subst k; omega
      simpa [depthStep, Function.update_of_ne hi, Function.update_of_ne hj] using hk

def Timed (d : ℕ) (G : ComparatorNetwork (8^d)) : Prop :=
  ∀ k, ∃ w, Arrives d w ∧ wireTime G k ≤ w

theorem Timed.depth {G : ComparatorNetwork (8^d)} (h : Timed d G) (hd : 10 ≤ d) :
    G.depth + A 9 + 2192 ≤ 701*d := by
  have hb : G.depth ≤ 701*d - (A 9 + 2192) := by
    apply depth_of_wireTime
    intro k
    obtain ⟨w,p,hw⟩ := h k
    exact hw.trans (Nat.le_sub_of_add_le (by rw [← Nat.add_assoc]; exact p.finish hd))
  rw [Nat.add_assoc]
  have hle : A 9 + 2192 ≤ 701*d := by have := costs; omega
  exact (Nat.add_le_add_right hb _).trans (Nat.sub_add_cancel hle).le

end AKS701
