module
public import AKS.Sort.ZeroOne
public import AKS.Sort.Depth
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
# A nine-layer sorting network on 16 wires

The comparator list is N16L61D9 from Bert Dobbelaere's catalogue:
https://bertdobbelaere.github.io/sorting_networks.html#N16L61D9

The certificate is bit-sliced. Bit j on every wire represents the result on
the j-th input. The kernel computes on natural numbers, not external code.
-/

namespace AKS701
namespace Packed

def inputs : (n : ℕ) → Fin n → ℕ
  | 0, i => Fin.elim0 i
  | n+1, i =>
    let mask := 2^(2^n) - 1
    if h : i.val < n then
      let z := inputs n ⟨i.val, h⟩ &&& mask
      z ||| (z <<< (2^n))
    else mask <<< (2^n)

theorem covers {n : ℕ} (v : Fin n → Bool) :
    ∃ j < 2^n, ∀ i, (inputs n i).testBit j = v i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨j,hj,hv⟩ := ih (fun i => v i.castSucc)
    cases e : v (Fin.last n) with
    | false =>
      refine ⟨j, by rw [pow_succ]; omega, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [inputs, e, not_le.mpr hj]
      · simp [inputs, k.isLt, hj, not_le.mpr hj, hv k]
    | true =>
      refine ⟨j + 2^n, by rw [pow_succ]; omega, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [inputs, e, hj]
      · simp [inputs, k.isLt, hj, hv k]

variable {n : ℕ}

def step (v : Fin n → ℕ) (c : Comparator n) (k : Fin n) : ℕ :=
  if k = c.i then v c.i &&& v c.j
  else if k = c.j then v c.i ||| v c.j
  else v k

def bit (j : ℕ) (v : Fin n → ℕ) (i : Fin n) : Bool := (v i).testBit j

theorem step_spec (c : Comparator n) (j : ℕ) (v : Fin n → ℕ) :
    bit j (step v c) = c.apply (bit j v) := by
  funext i
  have hand (a b : Bool) : (a && b) = min a b := by cases a <;> cases b <;> rfl
  have hor (a b : Bool) : (a || b) = max a b := by cases a <;> cases b <;> rfl
  simp only [bit, step, Comparator.apply]
  split_ifs <;> simp only [Nat.testBit_and, Nat.testBit_or, hand, hor]

theorem exec_spec (cs : List (Comparator n)) (j : ℕ) (v : Fin n → ℕ) :
    bit j (cs.foldl step v) = (⟨cs⟩ : ComparatorNetwork n).exec (bit j v) := by
  induction cs generalizing v with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, ih, step_spec]
    rfl

def out (net : ComparatorNetwork n) := net.comparators.foldl step (inputs n)

theorem sorted (net : ComparatorNetwork (n+1))
    (h : ∀ i : Fin n, out net i.castSucc &&& out net i.succ = out net i.castSucc) :
    net.Sorts := by
  apply zero_one_principle
  intro v
  obtain ⟨j, _, hj⟩ := covers v
  have he : bit j (inputs _) = v := funext hj
  rw [← he, ← show bit j (out net) = net.exec (bit j (inputs _)) from exec_spec _ _ _]
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have t := congrArg (fun z : ℕ => z.testBit j) (h i)
  simp only [Nat.testBit_and] at t
  unfold bit
  cases h1 : (out net i.castSucc).testBit j <;>
    cases h2 : (out net i.succ).testBit j <;> simp_all only [Bool.and_false, Bool.and_true,
      Bool.false_le, le_refl]

end Packed

def sixteen : ComparatorNetwork 16 :=
  ⟨[⟨0,5,by decide⟩, ⟨1,4,by decide⟩, ⟨2,12,by decide⟩, ⟨3,13,by decide⟩, ⟨6,7,by decide⟩, ⟨8,9,by decide⟩, ⟨10,15,by decide⟩, ⟨11,14,by decide⟩,
    ⟨0,2,by decide⟩, ⟨1,10,by decide⟩, ⟨3,6,by decide⟩, ⟨4,7,by decide⟩, ⟨5,14,by decide⟩, ⟨8,11,by decide⟩, ⟨9,12,by decide⟩, ⟨13,15,by decide⟩,
    ⟨0,8,by decide⟩, ⟨1,3,by decide⟩, ⟨2,11,by decide⟩, ⟨4,13,by decide⟩, ⟨5,9,by decide⟩, ⟨6,10,by decide⟩, ⟨7,15,by decide⟩, ⟨12,14,by decide⟩,
    ⟨0,1,by decide⟩, ⟨2,4,by decide⟩, ⟨3,8,by decide⟩, ⟨5,6,by decide⟩, ⟨7,12,by decide⟩, ⟨9,10,by decide⟩, ⟨11,13,by decide⟩, ⟨14,15,by decide⟩,
    ⟨1,3,by decide⟩, ⟨2,5,by decide⟩, ⟨4,8,by decide⟩, ⟨6,9,by decide⟩, ⟨7,11,by decide⟩, ⟨10,13,by decide⟩, ⟨12,14,by decide⟩,
    ⟨1,2,by decide⟩, ⟨3,5,by decide⟩, ⟨4,11,by decide⟩, ⟨6,8,by decide⟩, ⟨7,9,by decide⟩, ⟨10,12,by decide⟩, ⟨13,14,by decide⟩,
    ⟨2,3,by decide⟩, ⟨4,5,by decide⟩, ⟨6,7,by decide⟩, ⟨8,9,by decide⟩, ⟨10,11,by decide⟩, ⟨12,13,by decide⟩,
    ⟨4,6,by decide⟩, ⟨5,7,by decide⟩, ⟨8,10,by decide⟩, ⟨9,11,by decide⟩,
    ⟨3,4,by decide⟩, ⟨5,6,by decide⟩, ⟨7,8,by decide⟩, ⟨9,10,by decide⟩, ⟨11,12,by decide⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sixteen_sorts : sixteen.Sorts := by
  apply Packed.sorted (n := 15)
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sixteen_depth : sixteen.depth = 9 := by decide +kernel

end AKS701
