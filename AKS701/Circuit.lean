import AKS701.Endpoint

/-!
# A circuit calculus with live wires and nonuniform arrival times

Each key is a function on ALL rank permutations. The only primitive
changing a key is a genuine compare-exchange, with the same two live
wires across the whole domain. Bags implement free renaming, not copying.
The interpretation into physical greedy-depth networks is in Compiler.
-/
namespace AKS701.Circuit
open Finset
noncomputable section

abbrev Input (n : ℕ) := Equiv.Perm (Fin n)
abbrev Key (n : ℕ) := Input n → Fin n
abbrev Data (n : ℕ) := Multiset (Key n)
abbrev Bag (n : ℕ) := Multiset (Key n × ℕ)

variable {n t u v : ℕ}

def single (a : Key n) (t : ℕ) : Bag n := {(a,t)}
def stamp (t : ℕ) (M : Data n) : Bag n := M.map (fun a => (a,t))

@[simp] theorem stamp_zero : stamp t (0 : Data n) = 0 := by simp [stamp]
@[simp] theorem stamp_one (a : Key n) : stamp t {a} = single a t := by simp [stamp,single]
@[simp] theorem stamp_add (M N : Data n) : stamp t (M+N) = stamp t M + stamp t N := by
  simp [stamp]

theorem stamp_sum {ι : Type} (s : Finset ι) (f : ι → Data n) :
    stamp t (∑ i ∈ s, f i) = ∑ i ∈ s, stamp t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,stamp_add,ih]

inductive Build : Bag n → Bag n → Prop
  | refl (M) : Build M M
  | delay (a : Key n) {s t} (hle : s ≤ t) : Build (single a s) (single a t)
  | compare (a b : Key n) (t : ℕ) :
      Build (single a t + single b t) (single (a ⊓ b) (t+1) + single (a ⊔ b) (t+1))
  | join {M M' N N'} (h : Build M M') (k : Build N N') : Build (M+N) (M'+N')
  | thenDo {M M' M''} (h : Build M M') (k : Build M' M'') : Build M M''

namespace Build
variable {A B C : Bag n}

@[trans] theorem trans (h : Build A B) (k : Build B C) : Build A C := .thenDo h k

theorem eq (h : A = B) : Build A B := h ▸ Build.refl A

theorem sum {ι : Type} {s : Finset ι} {f g : ι → Bag n}
    (h : ∀ i ∈ s, Build (f i) (g i)) : Build (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Build.refl]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self _ _)).join (ih fun j hj => h j (mem_insert_of_mem hj))

theorem later (M : Data n) (hle : t ≤ u) : Build (stamp t M) (stamp u M) := by
  induction M using Multiset.induction_on with
  | empty => simp [Build.refl]
  | @cons a M ih =>
    rw [← Multiset.singleton_add,stamp_add,stamp_add,stamp_one,stamp_one]
    exact (Build.delay a hle).join ih

theorem later_end {M : Data n} (h : Build A (stamp t M)) (hle : t ≤ u) :
    Build A (stamp u M) := h.trans (.later M hle)

theorem collect {ι : Type} {s : Finset ι} {f g : ι → Data n}
    (h : ∀ i ∈ s, Build (stamp t (f i)) (stamp u (g i))) :
    Build (stamp t (∑ i ∈ s, f i)) (stamp u (∑ i ∈ s, g i)) := by
  rw [stamp_sum,stamp_sum]
  exact sum h

theorem card (h : Build A B) : A.card = B.card := by
  induction h with
  | refl => rfl
  | delay | compare => simp [single]
  | join _ _ ih ik => simp only [Multiset.card_add,ih,ik]
  | thenDo _ _ ih ik => exact ih.trans ik

def values (p : Input n) (A : Bag n) := A.map fun atime => atime.1 p

theorem conserved (h : Build A B) (p : Input n) : values p A = values p B := by
  induction h with
  | refl => rfl
  | delay => simp [values,single]
  | compare a b t =>
    rcases le_total (a p) (b p) with e|e
    · simp [values,single,inf_eq_left.mpr e,sup_eq_right.mpr e]
    · simp [values,single,inf_eq_right.mpr e,sup_eq_left.mpr e,add_comm]
  | join _ _ ih ik =>
    unfold values at *
    rw [Multiset.map_add,Multiset.map_add,ih,ik]
  | thenDo _ _ ih ik => exact ih.trans ik

theorem project {M N : Data n} (h : Build (stamp t M) (stamp u N)) (p : Input n) :
    M.map (fun x => x p) = N.map (fun x => x p) := by
  simpa only [values,stamp,Multiset.map_map,Function.comp_def] using h.conserved p

theorem size {M N : Data n} (h : Build (stamp t M) (stamp u N)) : M.card = N.card :=
  by simpa [stamp] using h.card
end Build

end
end AKS701.Circuit
