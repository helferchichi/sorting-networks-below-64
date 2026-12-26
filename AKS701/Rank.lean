import AKS701.Delays
import AKS701.Padding

/-! Rank tests on the physical wires. The endpoint b is exclusive on
the low side and inclusive on the high side (zero-based ranks). -/
namespace AKS701.Circuit
open Finset Shuffle
noncomputable section
variable {q w m n k b t u : ℕ}

def low (p : Input n) (b : ℕ) (M : Data n) :=
  M.countP (fun a => (a p).val < b)
def high (p : Input n) (b : ℕ) (M : Data n) :=
  M.countP (fun a => b ≤ (a p).val)

variable (p : Input n) (b : ℕ)
@[simp] theorem low_zero : low p b 0 = 0 := rfl
@[simp] theorem high_zero : high p b 0 = 0 := rfl
@[simp] theorem low_add (M N : Data n) : low p b (M+N) = low p b M + low p b N :=
  Multiset.countP_add _ _ _
@[simp] theorem high_add (M N : Data n) : high p b (M+N) = high p b M + high p b N :=
  Multiset.countP_add _ _ _
@[simp] theorem low_single (a : Key n) : low p b {a} = if (a p).val < b then 1 else 0 := by
  change low p b (a ::ₘ 0) = _
  rw [low,Multiset.countP_cons]; simp
@[simp] theorem high_single (a : Key n) : high p b {a} = if b ≤ (a p).val then 1 else 0 := by
  change high p b (a ::ₘ 0) = _
  rw [high,Multiset.countP_cons]; simp

theorem low_high (M : Data n) : low p b M + high p b M = M.card := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons a A ih =>
    rw [← Multiset.singleton_add,low_add,high_add,low_single,high_single,
      Multiset.card_add,Multiset.card_singleton]
    split <;> split <;> omega

theorem low_le (M : Data n) : low p b M ≤ M.card := Multiset.countP_le_card _ _
theorem high_le (M : Data n) : high p b M ≤ M.card := Multiset.countP_le_card _ _

theorem low_sum {ι : Type} (s : Finset ι) (f : ι → Data n) :
    low p b (∑ i ∈ s, f i) = ∑ i ∈ s, low p b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [sum_insert hj,sum_insert hj,low_add,ih]

theorem high_sum {ι : Type} (s : Finset ι) (f : ι → Data n) :
    high p b (∑ i ∈ s, f i) = ∑ i ∈ s, high p b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [sum_insert hj,sum_insert hj,high_add,ih]

theorem Build.low_eq {M N : Data n} (h : Build (stamp t M) (stamp u N)) :
    low p b M = low p b N := by
  have he := congrArg (Multiset.countP (fun i : Fin n => i.val < b)) (h.project p)
  simp only [Multiset.countP_map] at he
  simpa only [low,Multiset.countP_eq_card_filter] using he

theorem Build.high_eq {M N : Data n} (h : Build (stamp t M) (stamp u N)) :
    high p b M = high p b N := by
  have he := congrArg (Multiset.countP (fun i : Fin n => b ≤ i.val)) (h.project p)
  simp only [Multiset.countP_map] at he
  simpa only [high,Multiset.countP_eq_card_filter] using he

theorem input_low : low p b (inputs n) = min b n := by
  rw [inputs,low_sum]
  simp only [low_single]
  rw [Equiv.sum_comp p (fun i : Fin n => if i.val < b then 1 else 0),
    sum_boole,Nat.cast_id]
  suffices #{i : Fin n | i.val < b} = (univ : Finset (Fin (min b n))).card by simpa
  apply card_bij (fun i hi => (⟨i.val,lt_min (mem_filter.mp hi).2 i.isLt⟩ : Fin (min b n)))
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val (min b n)) h)
  · intro j _
    exact ⟨⟨j.val,lt_of_lt_of_le j.isLt (min_le_right _ _)⟩,mem_filter.mpr
      ⟨mem_univ _,lt_of_lt_of_le j.isLt (min_le_left _ _)⟩,rfl⟩

theorem input_size (n : ℕ) : (inputs n).card = n := by
  rw [inputs,Multiset.card_sum]; simp

theorem Ordered.no_low {a : Key n} {xs : Packet n} (ho : Ordered (a::xs))
    (h : b ≤ (a p).val) : low p b xs = 0 := by
  apply Multiset.countP_eq_zero.mpr
  intro y hy
  have hm := (List.pairwise_cons.mp ho).1 y hy p
  exact not_lt.mpr (h.trans hm)

theorem Ordered.drop_low {x : Packet n} (ho : Ordered x) (r : ℕ) :
    low p b (x.drop r) = low p b x - r := by
  induction x generalizing r with
  | nil => simp [low]
  | cons a l ih =>
    cases r with
    | zero => simp
    | succ r =>
      have ha : ((a::l) : Data n) = {a} + (l : Data n) := rfl
      rw [List.drop_succ_cons,ih (List.pairwise_cons.mp ho).2,ha,low_add,low_single]
      split
      · omega
      · rename_i h
        rw [ho.no_low p b (le_of_not_gt h)]
        simp

theorem Ordered.take_high {x : Packet n} (ho : Ordered x) {r : ℕ} (hr : r ≤ x.length) :
    high p b (x.take r) = r - low p b x := by
  have he : (x : Data n) = (x.take r : Data n) + (x.drop r : Data n) :=
    by rw [Multiset.coe_add,List.take_append_drop]
  have hx := congrArg (low p b) he
  rw [low_add,ho.drop_low p b] at hx
  have hh := low_high p b (x.take r)
  rw [Multiset.coe_card,List.length_take,min_eq_left hr] at hh
  omega

abbrev Matrix (n w : ℕ) := Fin w → Packet n
def total (x : Matrix n w) : Data n := ∑ i, (x i : Data n)
def heights (x : Matrix n w) : Heights w := fun i => (x i).length
def lows (x : Matrix n w) : Heights w := fun i => low p b (x i)
def highs (x : Matrix n w) : Heights w := fun i => high p b (x i)

theorem total_card (x : Matrix n w) : (total x).card = amount (heights x) := by
  rw [total,Multiset.card_sum]; rfl
theorem total_low (x : Matrix n w) : low p b (total x) = amount (lows p b x) :=
  low_sum _ _ _ _
theorem total_high (x : Matrix n w) : high p b (total x) = amount (highs p b x) :=
  high_sum _ _ _ _
end
end AKS701.Circuit
