import AKS701.Layout

/-! Product domination for the running maxima of all columns. Only
uniform permutations between distinct batches are independent. -/

namespace AKS701.Shuffle
open Finset Walk
open scoped BigOperators
noncomputable section
variable {q w k : ℕ} {t p a : ℝ}

def scan (S : Test w) (a x : ℝ) : List (Fin w) → ℝ
  | [] => x
  | y::ys => move a (hit S y) (scan S a x ys)

def peak (S : Test w) (a : ℝ) := scan S a 0

theorem peak_nonneg (S : Test w) (a : ℝ) (ys : List (Fin w)) : 0 ≤ peak S a ys := by
  cases ys
  · exact le_rfl
  · exact le_max_left _ _

theorem peak_append (S : Test w) (a : ℝ) (ys zs : List (Fin w)) :
    peak S a (ys++zs) = scan S a (peak S a zs) ys := by
  induction ys with
  | nil => rfl
  | cons j ys ih => unfold peak at *; simp only [List.cons_append,scan,ih]

theorem scan_perm (S : Test w) (π : Row w) (a x : ℝ) (ys : List (Fin w)) :
    scan S a x (ys.map π) = scan (Push.rowSet π S) a x ys := by
  induction ys with
  | nil => rfl
  | cons j ys ih => simp [scan,ih,hit,Push.rowSet]

theorem scan_mono (a x : ℝ) (ys : List (Fin w)) :
    Monotone (fun S => scan S a x ys) := by
  intro s t h
  induction ys with
  | nil => exact le_rfl
  | cons j ys ih =>
    simp only [scan,move]
    exact max_le_max le_rfl (by linarith [show hit s j ≤ hit t j from (hit_mono j) h])

theorem scan_local (a x : ℝ) (ys : List (Fin w)) (S A : Test w)
    (h : ∀ i ∈ ys, i ∈ A) : scan (S ∩ A) a x ys = scan S a x ys := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    simp only [scan,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    simp [hit,h i (by simp)]

def advance (p a : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | n+1, f => advance p a n (T p a f)

theorem advance_good {f : ℝ → ℝ} (hf : Good f) (hp : Prob p) (a : ℝ) (n : ℕ) :
    Good (advance p a n f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact ih (hf.next hp a)

theorem advance_E (p a : ℝ) (m n : ℕ) (f : ℝ → ℝ) :
    E p a m (advance p a n f) = E p a (m+n) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih (T p a f)

theorem scan_le (S : Test w) (a x : ℝ) {f : ℝ → ℝ} (hf : Good f)
    (ys : List (Fin w)) (hn : ys.Nodup) (hl : ys.length ≤ 2) :
    (𝔼 X ∈ choices S, f (scan X a x ys)) ≤ advance (density S) a ys.length f x := by
  match ys with
  | [] => simp [scan,advance,expect_const (choices_ne S)]
  | [i] =>
    have he (X : Test w) : f (scan X a x [i]) =
        f (move a 0 x) + hit X i * (f (move a 1 x)-f (move a 0 x)) := by
      by_cases h : i ∈ X <;> simp [scan,hit,h]
    simp only [he,expect_add_distrib,← expect_mul,expect_hit,expect_const (choices_ne S)]
    change _ ≤ T (density S) a f x
    unfold T
    linarith
  | [i,j] =>
    have hne : i ≠ j := by simpa using hn
    exact two S hne (fun u v => f (move a u (move a v x))) (hf.steps a x)
  | i::j::k::zs => simp at hl; omega

theorem batch (L : Layout q w k) (S : Test w) (a : ℝ) {f : Fin q → ℝ → ℝ}
    (hf : ∀ i, Good (f i)) (x : Fin q → ℝ) :
    (𝔼 π : Row w, ∏ i, f i (scan (Push.rowSet π S) a (x i) (L.slots i))) ≤
      ∏ i, advance (density S) a k (f i) (x i) := by
  let g (i : Fin q) (X : Test w) := f i (scan X a (x i) (L.slots i))
  rw [push S (fun X => ∏ i, g i X)]
  have h (i) : Local (L.slots i).toFinset (g i) := by
    intro X
    unfold g
    rw [scan_local a (x i) (L.slots i) X _ (fun _ h => List.mem_toFinset.mpr h)]
  apply (prod_le S _ g L.sep (fun i => (hf i).mono.comp (scan_mono _ _ _))
    (fun i _ => (hf i).pos _) h univ).trans
  apply prod_le_prod (fun i _ => expect_nonneg (fun _ _ => (hf i).pos _))
  intro i _
  have hh := scan_le S a (x i) (hf i) (L.slots i) (L.uniq i)
    ((L.len i).trans_le L.short)
  rwa [L.len] at hh

theorem product (L : Layout q w k) (S : Test w) (a : ℝ) (m : ℕ)
    {f : Fin q → ℝ → ℝ} (hf : ∀ i, Good (f i)) :
    sample m (fun xs => ∏ i, f i (peak S a (word L xs i))) ≤
      ∏ i, E (density S) a (m*k) (f i) := by
  induction m generalizing f with
  | zero => simp [sample,peak,scan,E]
  | succ m ih =>
    rw [sample,Nat.succ_mul]
    simp only [word_cons,peak_append,scan_perm,← advance_E]
    refine le_trans ?_ (ih (fun i => advance_good (hf i) (prob S) a k))
    exact sample.mono (fun xs _ => batch L S a hf (fun i => peak S a (word L xs i)))

theorem product_const (L : Layout q w k) (S : Test w) (a : ℝ) (m : ℕ)
    {f : ℝ → ℝ} (hf : Good f) :
    sample m (fun xs => ∏ i, f (peak S a (word L xs i))) ≤
      E (density S) a (m*k) f ^ q := by
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    product L S a m (f := fun _ => f) (fun _ => hf)

end
end AKS701.Shuffle
