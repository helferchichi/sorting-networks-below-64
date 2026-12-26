import AKS701.Compiler

/-! Simulate a network of any width on live keys and maximal padding.
The virtual width is not charged to the real wire count. -/
namespace AKS701.Circuit
open Finset
noncomputable section
variable {m n t d : ℕ}

abbrev Slot (n : ℕ) := WithTop (Key n)
abbrev Packet (n : ℕ) := List (Key n)
def Ordered (x : Packet n) := x.Pairwise (· ≤ ·)

def visible : Slot n → Packet n := WithTop.recTopCoe [] (fun a => [a])
def test (p : Input n) (b : ℕ) : Slot n → Bool :=
  WithTop.recTopCoe true (fun a => decide (b ≤ (a p).val))

@[simp] theorem visible_top : visible (⊤ : Slot n) = [] := rfl
@[simp] theorem visible_key (a : Key n) : visible (↑a) = [a] := rfl
@[simp] theorem test_top (p : Input n) (b : ℕ) : test p b ⊤ = true := rfl
@[simp] theorem test_key (p : Input n) (b : ℕ) (a : Key n) :
    test p b ↑a = decide (b ≤ (a p).val) := rfl

theorem test_inf (p : Input n) (b : ℕ) (x y : Slot n) :
    test p b (x ⊓ y) = min (test p b x) (test p b y) := by
  induction x using WithTop.recTopCoe <;> induction y using WithTop.recTopCoe
  all_goals apply Bool.eq_iff_iff.mpr
  all_goals simp [← WithTop.coe_inf]

theorem test_sup (p : Input n) (b : ℕ) (x y : Slot n) :
    test p b (x ⊔ y) = max (test p b x) (test p b y) := by
  induction x using WithTop.recTopCoe <;> induction y using WithTop.recTopCoe
  all_goals apply Bool.eq_iff_iff.mpr
  all_goals simp [← WithTop.coe_sup]

theorem test_mono (p : Input n) (b : ℕ) : Monotone (test p b) := by
  intro x y h
  have he := test_inf p b x y
  rw [inf_eq_left.mpr h] at he
  exact min_eq_left_iff.mp he.symm

theorem test_order (x y : Slot n) (h : ∀ p b, test p b x ≤ test p b y) : x ≤ y := by
  induction y using WithTop.recTopCoe with
  | top => exact le_top
  | coe y =>
    induction x using WithTop.recTopCoe with
    | top =>
      have he := h 1 n
      have := (y 1).isLt
      simp [Nat.not_le_of_lt this,Bool.le_iff_imp] at he
    | coe x =>
      apply WithTop.coe_le_coe.mpr
      intro p
      have he := h p (x p).val
      simp [Bool.le_iff_imp] at he
      exact he

def live (x : Slot n) : Data n := ↑(visible x)
@[simp] theorem live_top : live (⊤ : Slot n) = 0 := rfl
@[simp] theorem live_key (x : Key n) : live (↑x) = {x} := rfl

theorem padded_compare (x y : Slot n) (t : ℕ) :
    Build (stamp t (live x) + stamp t (live y))
      (stamp (t+1) (live (x ⊓ y)) + stamp (t+1) (live (x ⊔ y))) := by
  induction x using WithTop.recTopCoe with
  | top => simpa using (Build.later (live y) (Nat.le_succ t))
  | coe a =>
    induction y using WithTop.recTopCoe with
    | top => simpa using Build.delay a (Nat.le_succ t)
    | coe b => simpa [← WithTop.coe_inf,← WithTop.coe_sup] using Build.compare a b t

def fire (c : Comparator m) (v : Fin m → Slot n) (i : Fin m) : Slot n :=
  if i = c.i then v c.i ⊓ v c.j
  else if i = c.j then v c.i ⊔ v c.j
  else v i

theorem fire_test (c : Comparator m) (x : Fin m → Slot n) (p : Input n) (b : ℕ) :
    test p b ∘ fire c x = c.apply (test p b ∘ x) := by
  funext i
  simp only [Function.comp_apply,Comparator.apply,fire]
  split_ifs <;> simp [test_inf,test_sup]

def state (t : ℕ) (x : Fin m → Slot n) (a : Fin m → ℕ) :=
  ∑ i, stamp (t+a i) (live (x i))

theorem fire_build (c : Comparator m) (x : Fin m → Slot n) (a : Fin m → ℕ) (d t : ℕ) :
    Build (state t x a) (state t (fire c x) (depthStep (a,d) c).1) := by
  unfold state
  rw [split_two _ c.h.ne,split_two (fun i => stamp (t+(depthStep (a,d) c).1 i)
    (live (fire c x i))) c.h.ne]
  apply Build.join
  · let u := t+max (a c.i) (a c.j)
    have hi : t+a c.i ≤ u := Nat.add_le_add_left (le_max_left _ _) _
    have hj : t+a c.j ≤ u := Nat.add_le_add_left (le_max_right _ _) _
    refine ((Build.later _ hi).join (.later _ hj)).trans ?_
    simpa [fire,depthStep,c.h.ne,c.h.ne',u,Nat.add_assoc] using padded_compare (x c.i) (x c.j) u
  · apply Build.eq
    apply sum_congr rfl
    intro i hi
    simp only [mem_erase] at hi
    simp [fire,depthStep,hi.1,hi.2.1]

theorem emulate_aux (cs : List (Comparator m)) (x : Fin m → Slot n) (a : Fin m → ℕ)
    (d t : ℕ) :
    ∃ y : Fin m → Slot n, Build (state t x a) (state t y (cs.foldl depthStep (a,d)).1) ∧
      ∀ p b, test p b ∘ y = cs.foldl (fun v c => c.apply v) (test p b ∘ x) := by
  induction cs generalizing x a d with
  | nil => exact ⟨x,.refl _,fun _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨y,hy,he⟩ := ih (fire c x) (depthStep (a,d) c).1 (depthStep (a,d) c).2
    refine ⟨y,(fire_build c x a d t).trans hy,?_⟩
    intro p b
    rw [he,fire_test,List.foldl_cons]

def contents (x : Fin m → Slot n) : Data n := ∑ i, live (x i)

theorem emulate (S : ComparatorNetwork m) (x : Fin m → Slot n) (t : ℕ) (hd : S.depth ≤ d) :
    ∃ y : Fin m → Slot n, Build (stamp t (contents x)) (stamp (t+d) (contents y)) ∧
      ∀ p b, test p b ∘ y = S.exec (test p b ∘ x) := by
  obtain ⟨y,hy,he⟩ := emulate_aux S.comparators x (fun _ => 0) 0 t
  refine ⟨y,?_,he⟩
  rw [contents,contents,stamp_sum,stamp_sum]
  refine hy.trans (Build.sum ?_)
  intro i _
  exact Build.later _ (Nat.add_le_add_left
    ((wt_le_running_max S.comparators (fun _ => 0) 0 (fun _ => le_rfl) i).trans hd) _)

end
end AKS701.Circuit
