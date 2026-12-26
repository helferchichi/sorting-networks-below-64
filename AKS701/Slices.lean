import AKS701.Stripe

/-! A balanced family of sorted wire lists. All cutting and regrouping
operations below preserve the multiset of symbolic keys, not just its size. -/
namespace AKS701.Circuit
open Finset Shuffle
noncomputable section
variable {a b k q w m n : ℕ} {M : Data n}

def before (k j : ℕ) := univ.filter (fun i : Fin k => i.val < j)
def after (k j : ℕ) := univ.filter (fun i : Fin k => j ≤ i.val)

theorem before_after {α : Type} [AddCommMonoid α] (f : Fin k → α) (j : ℕ) :
    (∑ i ∈ before k j, f i) + (∑ i ∈ after k j, f i) = ∑ i, f i := by
  simpa only [before,after,not_lt] using sum_filter_add_sum_filter_not univ (fun i : Fin k => i.val < j) f

@[simp] theorem before_zero (k : ℕ) : before k 0 = ∅ := by ext; simp [before]
@[simp] theorem after_zero (k : ℕ) : after k 0 = univ := by ext; simp [after]
@[simp] theorem before_full (k : ℕ) : before k k = univ := by ext i; simp [before]
@[simp] theorem after_full (k : ℕ) : after k k = ∅ := by ext i; simp [after,i.isLt]

theorem before_succ {α : Type} [AddCommMonoid α] (f : Fin k → α) {j : ℕ} (h : j < k) :
    (∑ i ∈ before k (j+1), f i) = (∑ i ∈ before k j, f i) + f ⟨j,h⟩ := by
  rw [show before k (j+1) = insert ⟨j,h⟩ (before k j) by
    ext i; simp only [before,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]; omega,
    sum_insert (by simp [before]),add_comm]

theorem before_card (h : a ≤ k) : (before k a).card = a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hh := before_succ (fun _ : Fin k => 1) (j := a) h
    simpa [ih (by omega)] using hh

def pos (l : Fin k → ℕ) (j : ℕ) := ∑ i ∈ before k j, l i
@[simp] theorem pos_zero (l : Fin k → ℕ) : pos l 0 = 0 := by simp [pos]
@[simp] theorem pos_full (l : Fin k → ℕ) : pos l k = ∑ i, l i := by simp [pos]
theorem pos_le (l : Fin k → ℕ) (j : ℕ) : pos l j ≤ ∑ i, l i :=
  Nat.le.intro (before_after l j)
theorem pos_step (l : Fin k → ℕ) (j : Fin k) :
    pos l (j.val+1) = pos l j.val + l j := before_succ l j.isLt

theorem telescope {α : Type} [AddCommMonoid α] (g : ℕ → α) (v : Fin k → α)
    (e : ∀ i, g i.val + v i = g (i.val+1)) (h : a ≤ k) :
    g 0 + ∑ j ∈ before k a, v j = g a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [before_succ v h,← add_assoc,ih (by omega)]
    exact e ⟨a,h⟩

def piece (x : Packet n) (s l : ℕ) := (x.drop s).take l
theorem piece_order {x : Packet n} (h : Ordered x) (s l : ℕ) : Ordered (piece x s l) :=
  List.Pairwise.take (List.Pairwise.drop h)

theorem pieces (x : Packet n) (l : Fin k → ℕ) (he : ∑ i, l i = x.length) :
    ∃ X : Matrix n k, total X = ↑x ∧ heights X = l ∧ (Ordered x → ∀ i, Ordered (X i)) := by
  let X (i : Fin k) := piece x (pos l i.val) (l i)
  refine ⟨X,?_,?_,fun ho _ => piece_order ho _ _⟩
  · have hh := telescope (fun j => (x.take (pos l j) : Data n)) (fun i => (X i : Data n))
      (fun i => by dsimp only; rw [pos_step,List.take_add,Multiset.coe_add]; rfl) le_rfl
    simpa [he,total] using hh
  · funext i
    have hh := pos_le l (i.val+1)
    rw [pos_step,he] at hh
    simp only [heights,X,piece,List.length_take,List.length_drop]
    omega

def Sliced (w : ℕ) (M : Data n) : Prop :=
  ∃ X : Matrix n w, total X = M ∧ Balanced (heights X) ∧ ∀ i, Ordered (X i)

theorem Sliced.empty (w n : ℕ) : Sliced w (0 : Data n) := by
  refine ⟨fun _ => [],by simp [total],?_,fun _ => by simp [Ordered]⟩
  intro i j; simp [heights]

theorem Sliced.one {x : Packet n} (ho : Ordered x) : Sliced 1 (↑x : Data n) := by
  refine ⟨fun _ => x,by simp [total],?_,fun _ => ho⟩
  intro i j; exact Nat.le_succ _

theorem Sliced.arrange (h : Sliced w M) {v : Heights w} (hv : Balanced v) (he : amount v = M.card) :
    ∃ X : Matrix n w, total X = M ∧ heights X = v ∧ ∀ i, Ordered (X i) := by
  obtain ⟨Y,rfl,hy,ho⟩ := h
  obtain ⟨e,he'⟩ := relabel hy hv ((total_card _).symm.trans he.symm)
  exact ⟨Y ∘ e,Equiv.sum_comp e (fun i => (Y i : Data n)),funext he',fun i => ho _⟩

theorem Sliced.canonical (h : Sliced w M) (hw : 0 < w) :
    ∃ X : Matrix n w, total X = M ∧ heights X = load w M.card ∧ ∀ i, Ordered (X i) :=
  h.arrange (load_even _ _) (load_total hw _)

def gridX (X : Fin k → Matrix n w) : Matrix n (k*w) := fun i =>
  X (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem gridX_mass (X : Fin k → Matrix n w) : total (gridX X) = ∑ i, total (X i) := by
  rw [total,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp only [gridX,Equiv.symm_apply_apply,total]

theorem Sliced.stack {f : Fin k → Data n} (hw : 0 < w) (h : ∀ i, Sliced w (f i))
    (he : ∀ i, (f i).card = m) : Sliced (k*w) (∑ i, f i) := by
  choose X hx hl ho using fun i => (h i).canonical hw
  refine ⟨gridX X,by rw [gridX_mass]; simp_rw [hx],?_,fun i => ho _ _⟩
  have hh (i : Fin (k*w)) : heights (gridX X) i =
      load w m (finProdFinEquiv.symm i).2 := by
    change heights (X _) _ = _
    rw [hl,he]
  intro i j
  rw [hh,hh]
  exact load_even _ _ _ _

theorem Sliced.refineWidth (h : Sliced w M) (hw : 0 < w) (hk : 0 < k) :
    Sliced (k*w) M := by
  obtain ⟨X,hx,hl,ho⟩ := h.canonical hw
  let v (i : Fin w) (j : Fin k) := load (k*w) M.card (finProdFinEquiv (j,i))
  have hs (i) : ∑ j, v i j = (X i).length :=
    (grouped_load hk i _).trans (congrFun hl.symm i)
  choose Y hy he hey using fun i => pieces (X i) (v i) (hs i)
  let Z (i : Fin k) (j : Fin w) := Y j i
  refine ⟨gridX Z,?_,?_,fun _ => hey _ (ho _) _⟩
  · rw [gridX_mass]
    simp only [total,Z]
    rw [sum_comm]
    exact (sum_congr rfl fun i _ => hy i).trans hx
  · have hh : heights (gridX Z) = load (k*w) M.card := by
      funext i
      change heights (Y (finProdFinEquiv.symm i).2) (finProdFinEquiv.symm i).1 = _
      rw [he]; unfold v; rw [Prod.mk.eta,Equiv.apply_symm_apply]
    rw [hh]; exact load_even _ _

theorem Sliced.from_one (h : Sliced 1 M) (hw : 0 < w) : Sliced w M := by
  simpa using h.refineWidth (by decide) hw

theorem Sliced.packet (h : Sliced 1 M) : ∃ x : Packet n, (x : Data n) = M ∧ Ordered x := by
  obtain ⟨X,rfl,_,ho⟩ := h
  exact ⟨X 0,by simp [total],ho _⟩

end
end AKS701.Circuit
