import Mathlib.Tactic
/-!
# A local proof calculus for moving cuts

An entry `Deriv t c r x` is a derivation that x errors can be accounted for
by the allowed transitions at time t, scale c, tail index r. It is not a
claim of existence of a network realizing the derivations. Soundness is a
simultaneous induction over all cuts, including the intervening odd tests.
-/

namespace AKS701.Cut
open Finset
noncomputable section

def μ : ℝ := 658*35/2^24
def ρ : ℝ := 0.03
def ε : ℝ := 0.0066
def bulk (c : ℝ) : ℝ := 0.76 * (μ*c)

theorem mu_pos : 0 < μ := by norm_num [μ]
theorem rho_pos : 0 < ρ := by norm_num [ρ]
theorem eps_pos : 0 < ε := by norm_num [ε]
theorem contraction : ρ^2 + ε ≤ ρ/4 := by norm_num [ρ,ε]
theorem allowance {c : ℝ} (hc : 0 ≤ c) :
    μ*c + μ*(8*c)*ρ + bulk c ≤ μ*(2*c) := by
  unfold bulk μ ρ
  linarith

theorem vanish {x : ℕ} (h : (x:ℝ) ≤ μ*512) : x = 0 := by
  have hl : (x:ℝ) < 1 := h.trans_lt (by norm_num [μ])
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast hl))

/-- Exact guard bookkeeping on one side of any internal cut.
`old` is the total deficit in the preceding children, `live` their occupancy,
`len` their combined interval length. The two formulas cancel the fringe. -/
structure Guard (f g old live len blocks : ℕ) : Prop where
  cover : old + live = len
  distribution : blocks + (g + f) = old

theorem Guard.cancel {f g old live len blocks : ℕ} (h : Guard f g old live len blocks) :
    (f + blocks) + live = len - g := by
  rcases h with ⟨_,_⟩
  omega

/-- This also derives the aggregate identity from the assignment per child. -/
theorem guard_from_children {ι : Type} (J : Finset ι)
    (s G new b : ι → ℕ) (f g : ℕ) (hG : ∀ i ∈ J, G i ≤ s i)
    (hb : ∀ i ∈ J, b i + new i = G i) (hn : ∑ i ∈ J, new i = g + f) :
    Guard f g (∑ i ∈ J, G i) (∑ i ∈ J, (s i - G i)) (∑ i ∈ J, s i) (∑ i ∈ J, b i) := by
  constructor
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => Nat.add_sub_of_le (hG i hi)
  · rw [← hn, ← sum_add_distrib]
    exact sum_congr rfl hb

/-- e: parent's outside count; x: errors already inside the tested suffix;
y: wrong-side keys in the preceding subtrees; z: low keys held by the node;
before: number of splitter positions before the cut; live: prior siblings'
occupancy; span: rank distance from guarded left endpoint to cut.
Reflection uses exactly the same statements. -/
structure Balance (e x y z before live span : ℕ) : Prop where
  geometry : before + live = span
  opposite : y ≤ live
  supply : z + x + (live-y) ≤ e + span

theorem Balance.exterior {e x z f : ℕ} (h : z+x ≤ e+f) :
    Balance e x 0 z f 0 f := ⟨rfl, le_rfl, h⟩

theorem Balance.interior {f g old live len blocks e x y z : ℕ}
    (hg : Guard f g old live len blocks) (hy : y ≤ live)
    (hs : z + x + (live-y) ≤ e + (len-g)) :
    Balance e x y z (f+blocks) live (len-g) := ⟨hg.cancel,hy,hs⟩

/-- The old error x is subtracted, not added twice. Nat subtraction
implements the positive part even when z is less than the cut position. -/
theorem Balance.maximum {e x y z before live span : ℕ}
    (h : Balance e x y z before live span) :
    x + (z - before) ≤ max x (e + y) := by
  rcases h with ⟨_,_,_⟩
  omega

/-- The shifted bound reserves the larger of the parent's whole allowance
and the actual imbalance. It need not pay their sum. -/
theorem shifted_cut {c : ℝ} (hc : 0 ≤ c) {e x y z before live span w : ℕ}
    (he : (e:ℝ) ≤ μ*c)
    (hx : (x:ℝ) ≤ μ*(8*c)*ρ) (hy : (y:ℝ) ≤ μ*(8*c)*ρ)
    (h : Balance e x y z before live span)
    (hw : (w:ℝ) ≤ bulk c + max (μ*c) ((z-before:ℕ):ℝ)) :
    ((x+w:ℕ):ℝ) ≤ μ*(2*c) := by
  have hm := (Nat.cast_le (α := ℝ)).mpr h.maximum
  rw [Nat.cast_max,Nat.cast_add,Nat.cast_add] at hm
  have hh : max (x:ℝ) (e + (y:ℝ)) ≤ μ*c + μ*(8*c)*ρ :=
    max_le (hx.trans (le_add_of_nonneg_left (mul_nonneg mu_pos.le hc))) (add_le_add he hy)
  rw [Nat.cast_add]
  rcases le_total (μ*c) ((z-before:ℕ):ℝ) with h'|h'
  · rw [max_eq_right h'] at hw
    linarith [allowance hc,hm.trans hh]
  · rw [max_eq_left h'] at hw
    linarith [allowance hc]

theorem main_cut {c : ℝ} (hc : 0 ≤ c) {e x y z before live span w : ℕ}
    (he : (e:ℝ) ≤ μ*c)
    (hx : (x:ℝ) ≤ μ*(8*c)*ρ) (hy : (y:ℝ) ≤ μ*(8*c)*ρ)
    (h : Balance e x y z before live span)
    (hbulk : (w:ℝ) ≤ ((x + (z-before) : ℕ):ℝ) + bulk c) :
    (w:ℝ) ≤ μ*(2*c) := by
  have hm := (Nat.cast_le (α := ℝ)).mpr h.maximum
  rw [Nat.cast_max, Nat.cast_add e] at hm
  have hh : max (x:ℝ) (e + (y:ℝ)) ≤ μ*c + μ*(8*c)*ρ :=
    max_le (hx.trans (le_add_of_nonneg_left (mul_nonneg mu_pos.le hc))) (add_le_add he hy)
  exact hbulk.trans ((add_le_add (hm.trans hh) le_rfl).trans (allowance hc))

/-- The three possible sender types. In the zero-fringe case integrality,
not a probabilistic fringe property, has to force zero marked keys. -/
def Sender (c : ℝ) (j k : ℕ) : Prop :=
  k = 0 ∨ (c < 512 ∧ k ≤ j) ∨ ((j:ℝ) ≤ μ*c → (k:ℝ) ≤ ε*j)

theorem Sender.apply {c : ℝ} {j k : ℕ} (hs : Sender c j k) (hj : (j:ℝ) ≤ μ*c) :
    (k:ℝ) ≤ ε*j := by
  rcases hs with rfl | ⟨h,hkj⟩ | h
  · simpa using mul_nonneg eps_pos.le (Nat.cast_nonneg (α := ℝ) j)
  · have hz := vanish (x := j) (hj.trans (mul_le_mul_of_nonneg_left h.le mu_pos.le))
    have hk : k = 0 := by omega
    simp [hz,hk]
  · exact h hj

theorem tail {m r x y w : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hx : (x:ℝ) ≤ μ*c*ρ^r) (hy : (y:ℝ) ≤ μ*c*ρ^(r+2))
    (cap : Fin m → ℝ) (marks misses : Fin m → ℕ)
    (hcap : ∀ i, c ≤ cap i) (hdisj : ∑ i, marks i ≤ x)
    (hs : ∀ i, Sender (cap i) (marks i) (misses i))
    (hw : w ≤ y + ∑ i, misses i) :
    (w:ℝ) ≤ μ*(c/4)*ρ^(r+1) := by
  have hpow : ρ^r ≤ 1 := pow_le_one₀ rho_pos.le (by norm_num [ρ])
  have hmc := mul_nonneg mu_pos.le hc
  have hbase : (x:ℝ) ≤ μ*c := hx.trans (mul_le_of_le_one_right hmc hpow)
  have each (i : Fin m) : (misses i:ℝ) ≤ ε*marks i := by
    apply (hs i).apply
    have hi : marks i ≤ x :=
      (single_le_sum (f := marks) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hdisj
    exact (Nat.cast_le.mpr hi).trans (hbase.trans (mul_le_mul_of_nonneg_left (hcap i) mu_pos.le))
  have hsum : ((∑ i, misses i : ℕ):ℝ) ≤ ε*x := by
    rw [Nat.cast_sum]
    apply (sum_le_sum (fun i _ => each i)).trans
    rw [← mul_sum, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdisj) eps_pos.le
  have hw' := (Nat.cast_le (α := ℝ)).mpr hw
  rw [Nat.cast_add] at hw'
  calc
    (w:ℝ) ≤ μ*c*ρ^(r+2) + ε*(μ*c*ρ^r) :=
      hw'.trans (add_le_add hy (hsum.trans (mul_le_mul_of_nonneg_left hx eps_pos.le)))
    _ = μ*c*ρ^r * (ρ^2+ε) := by rw [pow_add]; ring
    _ ≤ μ*c*ρ^r * (ρ/4) :=
      mul_le_mul_of_nonneg_left contraction (mul_nonneg hmc (pow_nonneg rho_pos.le r))
    _ = μ*(c/4)*ρ^(r+1) := by rw [pow_succ]; ring

/-- Local histories. All counts are natural numbers. An intervening-state
test and its opposite test need not use the same derivation. -/
inductive Deriv : ℕ → ℝ → ℕ → ℕ → Prop
  | empty (t r : ℕ) {c : ℝ} (hc : 0 ≤ c) : Deriv t c r 0
  | start {c : ℝ} {q x : ℕ} (width : 2^30 * (q:ℝ) = 35 * (8*c))
      (h : (x:ℝ) ≤ 4200.25*q) : Deriv 1 c 0 x
  | top {t x w : ℕ} {c : ℝ} (hc : 0 ≤ c) (prev : Deriv t c 1 x) (hw : w ≤ x) :
      Deriv (t+1) (c/4) 0 w
  | split {t e x y z before live span w : ℕ} {c : ℝ}
      (hc : 0 ≤ c) (parent : Deriv t c 0 e) (side : Deriv t (8*c) 1 x)
      (other : Deriv t (8*c) 1 y) (h : Balance e x y z before live span)
      (hbulk : (w:ℝ) ≤ ((x + (z-before) : ℕ):ℝ) + bulk c) :
      Deriv (t+1) (2*c) 0 w
  | deeper {t m r x y w : ℕ} {c : ℝ} (hc : 0 ≤ c)
      (outer : Deriv t c r x) (inner : Deriv t c (r+2) y)
      (cap : Fin m → ℝ) (marks misses : Fin m → ℕ)
      (hcap : ∀ i, c ≤ cap i) (hdisj : ∑ i, marks i ≤ x)
      (hs : ∀ i, Sender (cap i) (marks i) (misses i))
      (hw : w ≤ y + ∑ i, misses i) : Deriv (t+1) (c/4) (r+1) w

theorem Deriv.bound {t r x : ℕ} {c : ℝ} (h : Deriv t c r x) :
    (x:ℝ) ≤ μ*c*ρ^r := by
  induction h with
  | empty _ _ hc =>
    simpa using mul_nonneg (mul_nonneg mu_pos.le hc) (pow_nonneg rho_pos.le _)
  | @start c q x width h =>
    rw [pow_zero, mul_one]
    unfold μ
    linarith [Nat.cast_nonneg (α := ℝ) q]
  | top hc _ hw ih =>
    rw [pow_zero,mul_one]
    rw [pow_one] at ih
    exact (Nat.cast_le.mpr hw).trans (ih.trans (by unfold μ ρ; linarith))
  | split hc _ _ _ h hbulk ie ix iy =>
    rw [pow_zero,mul_one] at ie ⊢
    rw [pow_one] at ix iy
    exact main_cut hc ie ix iy h hbulk
  | deeper hc _ _ cap j k hcap hdisj hs hw ix iy =>
    exact tail hc ix iy cap j k hcap hdisj hs hw

theorem Deriv.zero {t x : ℕ} (h : Deriv t 512 0 x) : x = 0 := by
  apply vanish
  simpa using h.bound

end
end AKS701.Cut
