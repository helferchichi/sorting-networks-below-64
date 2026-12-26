import AKS701.Subset

/-! A physical shuffle is a list of permutations. This file specifies the
complete routing table as a destination word for each source column. -/

namespace AKS701.Shuffle
open Finset Walk
open scoped BigOperators
noncomputable section
variable {w q k : ℕ}

structure Layout (q w k : ℕ) where
  slots : Fin q → List (Fin w)
  width : w = k*q
  short : k ≤ 2
  len : ∀ i, (slots i).length = k
  uniq : ∀ i, (slots i).Nodup
  sep : ∀ i j, i ≠ j → Disjoint (slots i).toFinset (slots j).toFinset
  cover : ∀ f : Fin w → ℝ, ∑ i, ((slots i).map f).sum = ∑ j, f j

def plain (q : ℕ) : Layout q q 1 where
  slots i := [i]
  width := (one_mul _).symm
  short := by decide
  len _ := rfl
  uniq _ := by simp
  sep i j h := by simp [h]
  cover f := by simp

def doubleAdd (q : ℕ) : Layout q (q+q) 2 where
  slots i := [Fin.castAdd q i,Fin.natAdd q i]
  width := (two_mul q).symm
  short := by decide
  len _ := rfl
  uniq i := by
    simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,
      not_false_eq_true,and_true]
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd,Fin.val_natAdd] at this
    omega
  sep i j h := by
    rw [disjoint_left]
    intro x hx hy
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with he|he <;>
      have := congrArg Fin.val he <;> simp only [Fin.val_castAdd,Fin.val_natAdd] at this <;>
      omega
  cover f := by simp [sum_add_distrib,Fin.sum_univ_add]

def paired (q : ℕ) : Layout q (2*q) 2 := by rw [two_mul]; exact doubleAdd q

def Layout.flip (L : Layout q w k) : Layout q w k where
  slots i := (L.slots i).reverse
  width := L.width
  short := L.short
  len i := by simp [L.len]
  uniq i := by simpa using L.uniq i
  sep i j h := by simpa using L.sep i j h
  cover f := by simpa [List.map_reverse] using L.cover f

def word (L : Layout q w k) (xs : List (Row w)) (i : Fin q) : List (Fin w) :=
  xs.flatMap fun π => (L.slots i).map π

variable (L : Layout q w k) (S : Test w)

@[simp] theorem word_nil (i : Fin q) : word L [] i = [] := rfl

theorem word_cons (π : Row w) (xs : List (Row w)) (i : Fin q) :
    word L (π::xs) i = (L.slots i).map π ++ word L xs i := rfl

theorem word_append (xs ys : List (Row w)) (i : Fin q) :
    word L (xs ++ ys) i = word L xs i ++ word L ys i := by simp [word]

theorem word_flip (xs : List (Row w)) (i : Fin q) :
    word L.flip xs.reverse i = (word L xs i).reverse := by
  induction xs with
  | nil => rfl
  | cons π xs ih =>
    rw [List.reverse_cons,word_append,word_cons,ih,word_cons,List.reverse_append]
    simp [Layout.flip,List.map_reverse]

@[simp] theorem word_length (xs : List (Row w)) (i : Fin q) :
    (word L xs i).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [word_cons,List.length_append,List.length_map,L.len,ih,List.length_cons,Nat.succ_mul]
    omega

def mass (S : Test w) (ys : List (Fin w)) : ℝ := (ys.map (hit S)).sum

@[simp] theorem mass_nil : mass S [] = 0 := rfl
@[simp] theorem mass_cons (j : Fin w) (ys : List (Fin w)) :
    mass S (j::ys) = hit S j + mass S ys := rfl
@[simp] theorem mass_append (xs ys : List (Fin w)) :
    mass S (xs ++ ys) = mass S xs + mass S ys := by simp [mass]
@[simp] theorem mass_reverse (xs : List (Fin w)) :
    mass S xs.reverse = mass S xs := by simp [mass,List.map_reverse]

theorem mass_nonneg (ys : List (Fin w)) : 0 ≤ mass S ys := by
  induction ys with
  | nil => exact le_rfl
  | cons j ys ih =>
    rw [mass_cons]
    exact add_nonneg (by unfold hit; split <;> norm_num) ih

theorem mass_bound (ys : List (Fin w)) : mass S ys ≤ ys.length := by
  induction ys with
  | nil => simp
  | cons j ys ih =>
    rw [mass_cons,List.length_cons,Nat.cast_succ,add_comm (hit S j)]
    exact add_le_add ih (by unfold hit; split <;> norm_num)

theorem hit_sum : ∑ j, hit S j = S.card := by
  simp [hit]

theorem conservation (xs : List (Row w)) :
    ∑ i, mass S (word L xs i) = (xs.length:ℝ)*S.card := by
  induction xs with
  | nil => simp
  | cons π xs ih =>
    simp only [word_cons,mass_append,sum_add_distrib,ih,List.length_cons,Nat.cast_succ]
    have he : ∑ i, mass S ((L.slots i).map π) = S.card := by
      unfold mass
      simp only [List.map_map]
      exact (L.cover (hit S ∘ π)).trans ((Equiv.sum_comp π (hit S)).trans (hit_sum S))
    rw [he]; ring

theorem card_density : (S.card:ℝ) = density S*w := by
  by_cases h : w = 0
  · have := card_bound S
    simp [h,show S.card = 0 by omega]
  exact (div_mul_cancel₀ _ (by positivity : (w:ℝ) ≠ 0)).symm

theorem complement (hw : 0 < w) : density (Sᶜ) = 1-density S := by
  unfold density
  rw [card_compl, Fintype.card_fin, Nat.cast_sub (card_bound S), sub_div,
    div_self (by positivity)]

theorem mass_compl (xs : List (Fin w)) : mass Sᶜ xs = xs.length - mass S xs := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [mass_cons,mass_cons,List.length_cons,Nat.cast_succ,ih]
    by_cases h : j ∈ S <;> simp [hit,h] <;> ring

end
end AKS701.Shuffle
