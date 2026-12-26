import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Exact expectations over lists of independent uniform draws from a finite type. -/
namespace AKS701
open Finset
open scoped BigOperators
noncomputable section

variable {R : Type} [Fintype R] [Nonempty R] {n m : ℕ}

def sample {R : Type} [Fintype R] : ℕ → (List R → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => sample n fun xs => 𝔼 x, f (x :: xs)

namespace sample

theorem const (n : ℕ) (c : ℝ) : sample n (fun _ : List R => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sample,Fintype.expect_const,ih]

omit [Nonempty R] in
theorem mono {f g : List R → ℝ} (h : ∀ xs, xs.length = n → f xs ≤ g xs) :
    sample n f ≤ sample n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    apply ih
    intro xs hx
    exact expect_le_expect fun x _ => h _ (by simp [hx])

omit [Nonempty R] in
theorem congr {f g : List R → ℝ} (h : ∀ xs, xs.length = n → f xs = g xs) :
    sample n f = sample n g :=
  le_antisymm (mono (fun xs hx => (h xs hx).le)) (mono fun xs hx => (h xs hx).ge)

theorem le {f : List R → ℝ} {c : ℝ} (h : ∀ xs, xs.length = n → f xs ≤ c) :
    sample n f ≤ c := (mono (g := fun _ => c) h).trans_eq (const _ _)

theorem exists_lt {f : List R → ℝ} {c : ℝ} (h : sample n f < c) :
    ∃ xs, xs.length = n ∧ f xs < c := by
  by_contra! hbad
  have ht := mono (f := fun _ => c) (g := f) hbad
  rw [const] at ht
  exact h.not_ge ht

omit [Nonempty R] in
theorem add (n : ℕ) (f g : List R → ℝ) :
    sample n (fun xs => f xs + g xs) = sample n f + sample n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [sample,expect_add_distrib,ih]

omit [Nonempty R] in
theorem mul (n : ℕ) (c : ℝ) (f : List R → ℝ) :
    sample n (fun xs => c*f xs) = c*sample n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sample,← Finset.mul_expect,ih]

omit [Nonempty R] in
theorem sum {ι : Type} (n : ℕ) (s : Finset ι) (f : ι → List R → ℝ) :
    sample n (fun xs => ∑ i ∈ s, f i xs) = ∑ i ∈ s, sample n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sample,expect_sum_comm]
    exact ih (fun i xs => 𝔼 x, f i (x::xs))

omit [Nonempty R] in
theorem commute_row {S : Type} [Fintype S] (n : ℕ) (f : List R → S → ℝ) :
    sample n (fun xs => 𝔼 x, f xs x) = 𝔼 x, sample n (fun xs => f xs x) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sample]
    rw [← ih (fun xs x => 𝔼 y, f (y::xs) x)]
    exact congr fun xs _ => expect_comm _ _ _

omit [Nonempty R] in
theorem commute {S : Type} [Fintype S] (m n : ℕ) (f : List R → List S → ℝ) :
    sample m (fun xs => sample n (f xs)) =
      sample n (fun ys => sample m (fun xs => f xs ys)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sample]
    rw [ih (fun xs ys => 𝔼 y, f xs (y::ys))]
    exact congr fun ys _ => commute_row _ (fun xs y => f xs (y::ys))

omit [Nonempty R] in
theorem append (m n : ℕ) (f : List R → ℝ) :
    sample (m+n) f = sample m (fun xs => sample n (fun ys => f (xs ++ ys))) := by
  induction m generalizing f with
  | zero => simp [sample]
  | succ m ih =>
    rw [Nat.succ_add, sample, ih, sample]
    exact congr fun xs _ => commute_row _ (fun ys x => f (x::(xs++ys)))

omit [Nonempty R] in
theorem reverse (n : ℕ) (f : List R → ℝ) :
    sample n (fun xs => f xs.reverse) = sample n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sample,append n 1 f]
    simp only [List.reverse_cons]
    exact ih (fun ys => 𝔼 y, f (ys ++ [y]))

theorem drop (n k : ℕ) (f : List R → ℝ) :
    sample n (fun xs => f (xs.drop k)) = sample (n-k) f := by
  rcases le_total k n with h|h
  · conv_lhs => rw [← Nat.add_sub_of_le h,append]
    refine (congr (g := fun _ => sample (n-k) f) ?_).trans (const _ _)
    intro xs hx
    apply congr
    intro ys _
    rw [← hx,List.drop_left]
  · rw [Nat.sub_eq_zero_of_le h,sample]
    refine (congr (g := fun _ => f []) ?_).trans (const _ _)
    intro xs hx
    rw [List.drop_eq_nil_of_le (hx.trans_le h)]

omit [Nonempty R] in
theorem reverse_drop (n k : ℕ) (f : List R → ℝ) [Nonempty R] :
    sample n (fun xs => f (xs.reverse.drop k)) = sample (n-k) f := by
  rw [reverse n (fun xs => f (xs.drop k)),drop]

end sample
end
end AKS701
