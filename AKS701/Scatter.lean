import AKS701.Rank

/-! Dispatch actual symbolic keys according to the shuffled row addresses.
Every source wire is used exactly once. The profile theorems are proved
on this dispatch, not postulated as hypotheses about a random process. -/
namespace AKS701.Circuit
open Finset Shuffle
noncomputable section
variable {n q w k m d t : ℕ}

def scatter : List (Fin w) → Packet n → Fin w → Data n
  | [], _, _ => 0
  | _::_, [], _ => 0
  | a::l, x::xs, j => (if j = a then {x} else 0) + scatter l xs j

theorem scatter_mass (l : List (Fin w)) (x : Packet n) (h : x.length ≤ l.length) :
    ∑ j, scatter l x j = (x : Data n) := by
  induction l generalizing x with
  | nil => have : x = [] := by simpa using h
           simp [this,scatter]
  | cons a l ih =>
    cases x with
    | nil => simp [scatter]
    | cons y ys =>
      rw [List.length_cons,List.length_cons] at h
      simp only [scatter,sum_add_distrib,ih ys (by omega),sum_ite_eq',mem_univ,↓reduceIte]
      rfl

theorem scatter_low (S : Test w) (p : Input n) (b : ℕ) (l : List (Fin w)) (x : Packet n)
    (ho : Ordered x) :
    (∑ j ∈ S, (low p b (scatter l x j) : ℝ)) = mass S (l.take (low p b x)) := by
  induction l generalizing x with
  | nil => simp [scatter]
  | cons a l ih =>
    cases x with
    | nil => simp [scatter,low]
    | cons y ys =>
      have he : ((y::ys) : Data n) = {y} + (ys : Data n) := rfl
      have hb (j : Fin w) : low p b (if j = a then {y} else 0) =
          if j = a then low p b {y} else 0 := by split <;> simp
      simp only [scatter,low_add,hb,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,
        sum_add_distrib,sum_ite_eq',ih ys (List.pairwise_cons.mp ho).2,he,low_single]
      by_cases hl : (y p).val < b
      · simp [hl,Nat.add_comm 1,hit]
      · rw [ho.no_low p b (le_of_not_gt hl)]
        simp [hl]

def toColumn (L : Layout q w k) (xs : List (Row w)) (X : Matrix n q) (j : Fin w) :=
  ∑ i, scatter (word L xs i) (X i) j

structure Rect (X : Matrix n q) (h : ℕ) : Prop where
  sorted : ∀ i, Ordered (X i)
  fit : ∀ i, (X i).length ≤ h
  even : Balanced (heights X)

variable {L : Layout q w k} {xs : List (Row w)} {X : Matrix n q} {Y : Matrix n w}

theorem all_columns (L : Layout q w k) (xs : List (Row w))
    (hX : Rect X (xs.length*k)) : ∑ j, toColumn L xs X j = total X := by
  unfold toColumn total
  rw [sum_comm]
  exact sum_congr rfl fun i _ => scatter_mass _ _ (by simpa using hX.fit i)

theorem columns_low (L : Layout q w k) (xs : List (Row w))
    (ho : ∀ i, Ordered (X i)) (p : Input n) (b : ℕ) (S : Test w) :
    count L xs (lows p b X) S = ∑ j ∈ S, (low p b (toColumn L xs X j) : ℝ) := by
  simp only [toColumn,low_sum,Nat.cast_sum]
  rw [sum_comm (s := S)]
  exact sum_congr rfl (fun i _ => (scatter_low S p b _ _ (ho i)).symm)

theorem full_mark (p : Input n) (x : Packet n) : low p n x = x.length := by
  apply Multiset.countP_eq_card.mpr
  exact fun a _ => (a p).isLt

theorem column_shape (L : Layout q w k) (xs : List (Row w)) (ho : ∀ i, Ordered (X i)) :
    Matches L xs (heights X) (fun j => (toColumn L xs X j).card) := by
  have h (M : Data n) : low 1 n M = M.card := Multiset.countP_eq_card.mpr
    (fun a _ => (a 1).isLt)
  have hx : heights X = lows 1 n X := funext (fun i => (full_mark 1 (X i)).symm)
  intro S
  rw [hx,columns_low _ _ ho]
  simp only [h,part,Nat.cast_sum]

structure Dispatch (L : Layout q w k) (xs : List (Row w)) (X : Matrix n q)
    (Y : Matrix n w) (t u : ℕ) : Prop where
  ordered : ∀ j, Ordered (Y j)
  compiled : ∀ j, Build (stamp t (toColumn L xs X j)) (stamp u (Y j))

variable {u a : ℕ}

theorem Dispatch.build (h : Dispatch L xs X Y t u) (hX : Rect X (xs.length*k)) :
    Build (stamp t (total X)) (stamp u (total Y)) := by
  rw [← all_columns L xs hX,total]
  exact Build.collect fun j _ => h.compiled j

theorem Dispatch.matches (h : Dispatch L xs X Y t u) (ho : ∀ i, Ordered (X i))
    (p : Input n) (b : ℕ) : Matches L xs (lows p b X) (lows p b Y) := by
  intro S
  rw [columns_low _ _ ho,part,Nat.cast_sum]
  exact sum_congr rfl fun j _ => congrArg Nat.cast ((h.compiled j).low_eq p b)

theorem Dispatch.shape (h : Dispatch L xs X Y t u) (ho : ∀ i, Ordered (X i)) :
    Matches L xs (heights X) (heights Y) := by
  have he : (fun j => (toColumn L xs X j).card) = heights Y := funext
    fun j => (h.compiled j).size
  rw [← he]
  exact column_shape L xs ho

theorem sort_columns (L : Layout q w k) (xs : List (Row w)) (hX : Rect X (xs.length*k))
    (hq : 0 < q) (hk : 0 < k) (hl : xs.length ≤ 2^d) (t : ℕ) :
    ∃ Y : Matrix n w, Dispatch L xs X Y t (t+A d) ∧ Rect Y xs.length := by
  obtain ⟨a,ha,hr⟩ := floor_rows hq hk hX.even hX.fit
  have hx := column_shape L xs hX.sorted
  have he := output_rows ha hr hx
  have hf (j : Fin w) : (toColumn L xs X j).card ≤ xs.length := by
    have h := short_prefix L xs (heights X) {j} hX.fit
    rw [hx] at h
    simpa [part] using h
  choose Y ho hb using fun j => sort _ ((hf j).trans hl) t
  have h : Dispatch L xs X Y t (t+A d) := ⟨ho,hb⟩
  have hY := output_rows ha hr (h.shape hX.sorted)
  refine ⟨Y,h,ho,?_,hY.2⟩
  intro j
  exact (hb j).size.ge.trans (hf j)

end
end AKS701.Circuit
