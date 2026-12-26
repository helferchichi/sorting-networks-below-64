import AKS701.Readout

/-! Preparing the first sorted columns. Upward data may be joined
fringes, or arrive 53 layers earlier from senders that did not split. -/
namespace AKS701.Circuit
open Finset Shuffle
noncomputable section
variable {a b g q w n t s u F c : ℕ} {B J : ℝ} {X : Matrix n w} {D U : Data n}

def erase (S : Bag n) : Data n := S.map Prod.fst
@[simp] theorem erase_stamp (M : Data n) : erase (stamp t M) = M := by
  simp [erase,stamp]
@[simp] theorem erase_add (M N : Bag n) : erase (M+N) = erase M + erase N := by simp [erase]
theorem erase_sum {ι : Type} (f : ι → Bag n) (s : Finset ι) :
    erase (∑ i ∈ s, f i) = ∑ i ∈ s, erase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [erase]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,erase_add,ih]

theorem Build.erase_card {A B : Bag n} (h : Build A B) : (erase A).card = (erase B).card := by
  simpa only [erase,Multiset.card_map] using h.card
theorem Build.erase_values {A B : Bag n} (h : Build A B) (p : Input n) :
    (erase A).map (fun x => x p) = (erase B).map (fun x => x p) := by
  simpa only [Build.values,erase,Multiset.map_map,Function.comp_def] using h.conserved p

theorem Build.erase_low {A B : Bag n} (h : Build A B) (p : Input n) (b : ℕ) :
    low p b (erase A) = low p b (erase B) := by
  have he := congrArg (Multiset.countP (fun i : Fin n => i.val < b)) (h.erase_values p)
  simp only [Multiset.countP_map] at he
  simpa only [low,Multiset.countP_eq_card_filter] using he

theorem Build.erase_high {A B : Bag n} (h : Build A B) (p : Input n) (b : ℕ) :
    high p b (erase A) = high p b (erase B) := by
  have := h.erase_low p b
  have := h.erase_card
  have h₁ := low_high p b (erase A)
  have h₂ := low_high p b (erase B)
  omega

theorem Build.two_size {V : Data n} (h : Build (stamp s D + stamp u U) (stamp t V)) :
    D.card + U.card = V.card := by simpa using h.erase_card

theorem arrange_any (M : Data n) (l : Heights q) (h : amount l = M.card) :
    ∃ X : Matrix n q, total X = M ∧ heights X = l := by
  obtain ⟨X,hx,he,_⟩ := pieces M.toList l (by rw [Multiset.length_toList]; exact h)
  exact ⟨X,hx.trans (Multiset.coe_toList _),he⟩

theorem first_sort (M : Data n) (hq : 0 < q) (h : M.card ≤ 2^b*q) (t : ℕ) :
    ∃ X : Matrix n q, Rect X (2^b) ∧ Build (stamp t M) (stamp (t+A b) (total X)) := by
  obtain ⟨Y,hy,he⟩ := arrange_any M _ (load_total hq M.card)
  have hf := uniform_ceiling (load_even q M.card) ((load_total hq _).trans_le h)
  choose X ho hb using fun i => sort (Y i : Data n)
    (b := b) (by rw [Multiset.coe_card]; exact (congrFun he i).trans_le (hf i)) t
  have hx : heights X = heights Y := funext fun i => (hb i).size.symm
  refine ⟨X,⟨ho,fun i => (congrFun (hx.trans he) i).trans_le (hf i),?_⟩,?_⟩
  · rw [hx,he]; exact load_even _ _
  rw [← hy,total,total]
  exact Build.collect (fun i _ => hb i)

theorem up_early (hq : 0 < q) (hf : U.card ≤ 2^19*q) (hu : u+186 ≤ t) (a : ℕ) :
    ∃ X : Matrix n q, (∀ i, Ordered (X i)) ∧ heights X = stripe q a (a+U.card) ∧
      Build (stamp u U) (stamp t (total X)) := by
  have he : amount (stripe q a (a+U.card)) = U.card := by
    rw [stripe_total hq (by omega),Nat.add_sub_cancel_left]
  obtain ⟨Y,hy,hh⟩ := arrange_any U _ he
  have hw := uniform_ceiling (stripe_even (Nat.le_add_right a U.card)) (he.trans_le hf)
  choose X ho hb using fun i => sort (Y i : Data n) (b := 19)
    (by rw [Multiset.coe_card]; exact (congrFun hh i).trans_le (hw i)) u
  have hx : heights X = heights Y := funext fun i => (hb i).size.symm
  refine ⟨X,ho,hx.trans hh,?_⟩
  rw [← hy,total,total]
  exact Build.collect (fun i _ => (hb i).later_end (by have := budgets; omega))

/-- Merging 512 ordered packets of length at most 1024 costs 43 + 9*10,
instead of 53 + 10*9 for twice as many packets of half the length. -/
theorem merge_joined (x : Fin 512 → Packet n)
    (ho : ∀ i, Ordered (x i)) (hl : ∀ i, (x i).length ≤ 1024) (t : ℕ) :
    ∃ y : Packet n, Ordered y ∧
      Build (stamp t (∑ i, (x i : Data n))) (stamp (t+133) y) :=
  merge_many (merge (u := 9) (d := A 9) (columnPow 9) 10) x ho hl t

theorem up_packets (hq : 0 < q) (hf : U.card ≤ 2^19*q) (hu : u+133 ≤ t) (a : ℕ)
    (hs : Sliced (512*q) U) :
    ∃ X : Matrix n q, (∀ i, Ordered (X i)) ∧ heights X = stripe q a (a+U.card) ∧
      Build (stamp u U) (stamp t (total X)) := by
  have hl := Nat.le_add_right a U.card
  have he : amount (stripe (512*q) a (a+U.card)) = U.card := by
    rw [stripe_total (by omega) hl,Nat.add_sub_cancel_left]
  obtain ⟨Y,hy,hh,ho⟩ := hs.arrange (stripe_even hl) he
  let W (i : Fin q) (j : Fin 512) := Y (finProdFinEquiv (j,i))
  have hf' : amount (heights Y) ≤ 1024*(512*q) := by rw [hh,he]; omega
  have hw := uniform_ceiling (show Shuffle.Balanced (heights Y) by rw [hh]; exact stripe_even hl) hf'
  choose X hx hb using fun i => merge_joined (W i) (fun _ => ho _) (fun _ => hw _) u
  refine ⟨X,hx,?_,?_⟩
  · funext i
    have hz := (hb i).size
    rw [Multiset.card_sum,Multiset.coe_card] at hz
    simp only [Multiset.coe_card] at hz
    rw [← grouped_stripe (by decide : 0 < 512) i hl]
    change (X i).length = _
    rw [← hz,← hh]
    rfl
  · have hU : U = ∑ i, ∑ j, (W i j : Data n) := by
      rw [← hy,total,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,sum_comm]
    rw [hU,total]
    exact Build.collect (fun i _ => (hb i).later_end hu)

end
end AKS701.Circuit
