import AKS701.Bounds
import AKS701.Layers
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Perm

/-!
# A counting argument that applies to every sorting network

Unlike Barrier.lean this file gives a restriction on *actual* depth, not
a restriction on an accounting template. It uses only ordinary comparison
outcomes, layer disjointness, and the inequality n^n/n! ≤ exp n.
-/
namespace AKS701.Counting
open SortingDepth
variable {n : ℕ}
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 8192

/-- Code the decisions of the gates, with the first decision in bit zero. -/
def bits : List (Comparator n) → (Fin n → Fin n) → ℕ
  | [], _ => 0
  | a::cs, v => 2*bits cs (a.apply v) + if v a.i ≤ v a.j then 0 else 1

theorem bits_bound (cs : List (Comparator n)) (v : Fin n → Fin n) :
    bits cs v < 2^cs.length := by
  induction cs generalizing v with
  | nil => simp [bits]
  | cons a cs ih =>
    rw [bits,List.length_cons,pow_succ]
    have := ih (a.apply v)
    split <;> omega

theorem recover (cs : List (Comparator n)) (v w : Fin n → Fin n)
    (hb : bits cs v = bits cs w)
    (he : cs.foldl (fun x c => c.apply x) v = cs.foldl (fun x c => c.apply x) w) :
    v = w := by
  induction cs generalizing v w with
  | nil => exact he
  | cons a cs ih =>
    rw [bits,bits] at hb
    rw [List.foldl_cons,List.foldl_cons] at he
    have ha := ih (a.apply v) (a.apply w) (by split_ifs at hb <;> omega) he
    by_cases hv : v a.i ≤ v a.j
    · have hw : w a.i ≤ w a.j := by split_ifs at hb <;> omega
      rwa [a.apply_eq_of_le _ hv,a.apply_eq_of_le _ hw] at ha
    · have hw : ¬ w a.i ≤ w a.j := by split_ifs at hb <;> omega
      funext i
      have hi := congrFun ha (Equiv.swap a.i a.j i)
      rwa [a.apply_eq_swap v (lt_of_not_ge hv),a.apply_eq_swap w (lt_of_not_ge hw),
        Equiv.swap_apply_self] at hi

theorem sorted_id (G : ComparatorNetwork n) (hs : ComparatorNetwork.Sorts.{0} G)
    (π : Equiv.Perm (Fin n)) : G.exec π = id := by
  have hm : StrictMono (G.exec π) := (hs (Fin n) π).strictMono_of_injective
    (G.exec_injective π.injective)
  exact le_antisymm hm.le_id hm.id_le

theorem gate_count (G : ComparatorNetwork n) (hs : ComparatorNetwork.Sorts.{0} G) :
    n.factorial ≤ 2^G.comparators.length := by
  let f (π : Equiv.Perm (Fin n)) : Fin (2^G.comparators.length) :=
    ⟨bits G.comparators π,bits_bound _ _⟩
  have h : Function.Injective f := by
    intro π σ h
    have hh : (π : Fin n → Fin n) = σ := recover G.comparators π σ (congrArg Fin.val h)
      ((sorted_id G hs π).trans (sorted_id G hs σ).symm)
    exact Equiv.ext (congrFun hh)
  simpa only [Fintype.card_perm,Fintype.card_fin] using Fintype.card_le_of_injective f h

def endpoints (cs : List (Comparator n)) := cs.flatMap fun a => [a.i,a.j]

theorem used {cs : List (Comparator n)} (h : IsParallelLayer cs) :
    (endpoints cs).Nodup ∧ (endpoints cs).length = 2*cs.length := by
  induction cs with
  | nil => simp [endpoints]
  | cons a cs ih =>
    obtain ⟨hd,hp⟩ := List.pairwise_cons.mp h
    obtain ⟨h₁,h₂⟩ := ih hp
    have hv : a.i ∉ endpoints cs ∧ a.j ∉ endpoints cs := by
      constructor <;> intro he <;>
        obtain ⟨b,hb,hi⟩ := List.mem_flatMap.mp he <;>
        have hne := hd b hb <;>
        simp only [List.mem_cons,List.not_mem_nil,or_false,Comparator.overlaps] at hi hne <;>
        tauto
    change (a.i::a.j::endpoints cs).Nodup ∧ (a.i::a.j::endpoints cs).length = 2*(a::cs).length
    simp only [List.nodup_cons,List.mem_cons,not_or,List.length_cons]
    exact ⟨⟨⟨a.h.ne,hv.1⟩,hv.2,h₁⟩,by omega⟩

theorem layer_count {K : Layers.Rows n} (h : ∀ l ∈ K, IsParallelLayer l) :
    2*K.flatten.length ≤ K.length*n := by
  induction K with
  | nil => simp
  | cons l K ih =>
    obtain ⟨he,hc⟩ := used (h l (by simp))
    have hl := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp he)
    rw [Fintype.card_fin,Fintype.card_fin,hc] at hl
    have := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul K.length n]
    omega

theorem gates (n : ℕ) :
    ∃ g : ℕ, n.factorial ≤ 2^g ∧ 2*g ≤ minimum n*n := by
  classical
  have ht : ∃ G : ComparatorNetwork n, ComparatorNetwork.Sorts.{0} G ∧ G.depth = minimum n :=
    Nat.find_spec (exists_sorting_depth n)
  obtain ⟨G,hs,hg⟩ := ht
  obtain ⟨K,hk,hp,he⟩ := Layers.disjoint_sorter.{0} hs
  exact ⟨K.flatten.length,gate_count _ he,by rw [← hg,← hk]; exact layer_count hp⟩

/-- A convenient slightly rounded information bound, in bits. -/
theorem lower (n : ℕ) (hn : 0 < n) :
    2*Real.logb 2 n - 2.89 ≤ (minimum n:ℝ) := by
  obtain ⟨g,hg,hg'⟩ := gates n
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h₁ := Real.pow_div_factorial_le_exp (n:ℝ) hp.le n
  rw [div_le_iff₀ hf] at h₁
  have h₂ : (n.factorial:ℝ) ≤ (2:ℝ)^g := by exact_mod_cast hg
  have h₃ := Real.log_le_log (by positivity : (0:ℝ) < (n:ℝ)^n)
    (h₁.trans (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le))
  rw [Real.log_pow,Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp,Real.log_pow] at h₃
  have h₄ : 2*(g:ℝ) ≤ (minimum n:ℝ)*n := by exact_mod_cast hg'
  have h₂p : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₅ : 2 * Real.log n ≤ 2 + (minimum n:ℝ)*Real.log 2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₃,mul_le_mul_of_nonneg_right h₄ h₂p.le]
  rw [Real.logb,sub_le_iff_le_add,← mul_div_assoc,div_le_iff₀ h₂p]
  linarith [Real.log_two_gt_d9]

theorem log_upper_power {a r k : ℕ} (hn : 0 < n) (ha : n ≤ a) (h : a^r < 2^k) :
    (r:ℝ)*Real.logb 2 n < (k:ℝ) := by
  have hp : (n:ℝ)^r < (2:ℝ)^k := by exact_mod_cast (Nat.pow_le_pow_left ha r).trans_lt h
  have hl := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity) hp
  rw [Real.logb_pow,Real.logb_pow] at hl
  simpa using hl

private theorem exclude {C a : ℝ} {K : ℕ} (hn : 0 < n)
    (hC : 2 ≤ C) (hg : (C-2)*((K:ℝ)-1)+2.89*C < 2*a)
    (h : C*Real.logb 2 n < a+K) :
    C*Real.logb 2 n-a < (minimum n:ℝ) := by
  by_contra! ht
  have hd : minimum n < K := by exact_mod_cast (show (minimum n:ℝ) < K by linarith)
  have hd' : (minimum n:ℝ) + 1 ≤ K := by exact_mod_cast hd
  linarith only [hg,ht,mul_le_mul_of_nonneg_left (lower n hn) (show 0 ≤ C by linarith),
    mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr hC)]

theorem no_100_1491 {C : ℝ} (hn : 0 < n) (hu : n ≤ 37380) (hC : C ≤ 100) :
    C*Real.logb 2 n-1491 < (minimum n:ℝ) := by
  have h := log_upper_power (r := 100) (k := 1519) hn hu (by decide +kernel)
  have hx := exclude (C := 100) (a := 1491) (K := 28) hn (by norm_num)
    (by
      apply lt_of_le_of_lt (b := (100-2)*((28:ℝ)-1)+3*100)
      · exact add_le_add (by norm_num) (mul_le_mul_of_nonneg_right (by norm_num) (by norm_num))
      · norm_num)
    (by norm_num at h ⊢; exact h)
  have hl : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  linarith [mul_le_mul_of_nonneg_right hC hl]

theorem no_99_1491 (hn : 0 < n) (hu : n ≤ 41575) :
    99*Real.logb 2 n-1491 < (minimum n:ℝ) := by
  have h := log_upper_power (r := 99) (k := 1519) hn hu (by decide +kernel)
  exact exclude (K := 28) hn (by norm_num) (by norm_num) (by norm_num at h ⊢; exact h)

theorem no_196_1491 (hn : 0 < n) (hu : n ≤ 204) :
    196*Real.logb 2 n-1491 < (minimum n:ℝ) := by
  have h := log_upper_power (r := 196) (k := 1504) hn hu (by decide +kernel)
  exact exclude (K := 13) hn (by norm_num) (by norm_num) (by norm_num at h ⊢; exact h)

theorem no_196_1896 (hn : 0 < n) (hu : n ≤ 867) :
    196*Real.logb 2 n-1896 < (minimum n:ℝ) := by
  have h := log_upper_power (r := 196) (k := 1913) hn hu (by decide +kernel)
  exact exclude (K := 17) hn (by norm_num) (by norm_num) (by norm_num at h ⊢; exact h)

theorem no_196_2123 (hn : 0 < n) (hu : n ≤ 1949) :
    196*Real.logb 2 n-2123 < (minimum n:ℝ) := by
  have h := log_upper_power (r := 196) (k := 2142) hn hu (by decide +kernel)
  exact exclude (K := 19) hn (by norm_num) (by norm_num) (by norm_num at h ⊢; exact h)

theorem no_old_1491 (hn : 0 < n) (hu : n ≤ 85) :
    701/3*Real.logb 2 n-1491 < (minimum n:ℝ) := by
  have h := log_upper_power (r := 701) (k := 4503) hn hu (by decide +kernel)
  exact exclude (K := 10) hn (by norm_num) (by norm_num) (by norm_num at h ⊢; linarith)

end AKS701.Counting
