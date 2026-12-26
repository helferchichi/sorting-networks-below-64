import AKS701.Slices

/-! Reserve the last F real keys of the column-wise readout *first* in
the cyclic length allocator. The low and high margins of each column
can then be concatenated into a single ordered packet, and the resulting
w packets are balanced even if the last row is incomplete.
The keys actually taken for the high margin are still the greatest
keys of the respective columns. Only lengths are allocated out of order. -/
namespace AKS701.Circuit
open Finset Shuffle
noncomputable section
variable {a b g w n F : ℕ} {B J Δ : ℝ} {X : Matrix n w}

abbrev Digit := Fin 8
def leftSum {α : Type} [AddCommMonoid α] (f : Digit → α) (j : ℕ) := ∑ i ∈ before 8 j, f i
def rightSum {α : Type} [AddCommMonoid α] (f : Digit → α) (j : ℕ) := ∑ i ∈ after 8 j, f i
theorem sides {α : Type} [AddCommMonoid α] (f : Digit → α) (j : ℕ) :
    leftSum f j + rightSum f j = ∑ i, f i := before_after f j

theorem Sliced.two {U V : Data n} (hw : 0 < w) (hu : Sliced w U) (hv : Sliced w V)
    (he : U.card = V.card) : Sliced (2*w) (U+V) := by
  let f : Fin 2 → Data n := ![U,V]
  have h (i) : Sliced w (f i) := by fin_cases i; exact hu; exact hv
  have h' (i) : (f i).card = V.card := by fin_cases i; exact he; rfl
  simpa [Fin.sum_univ_two,f] using Sliced.stack hw h h'

structure Tape (X : Matrix n w) (F : ℕ) where
  cut : ℕ → Heights w
  extra : Heights w
  count : ∀ a, amount (cut a) = a
  extra_count : amount extra = F
  top : ∀ i, cut ((total X).card-F) i + extra i = heights X i
  mono : Monotone cut
  even : ∀ a, Balanced (cut a)
  extra_even : Balanced extra
  paired : Balanced (fun i => cut F i + extra i)
  gap : ∀ {a b}, a ≤ b → Balanced (fun i => cut b i - cut a i)
  sorted : ∀ i, Ordered (X i)

theorem tape_of (hw : 0 < w) (hx : Balanced (heights X)) (ho : ∀ i, Ordered (X i))
    (hf : F ≤ (total X).card) : Nonempty (Tape X F) := by
  obtain ⟨e,he⟩ := relabel (load_even w (total X).card) hx ((load_total hw _).trans (total_card X))
  let cut (a : ℕ) (i : Fin w) := stripe w F (F+a) (e i)
  let extra (i : Fin w) := load w F (e i)
  have join (a i) : cut a i + extra i = load w (F+a) (e i) :=
    Nat.sub_add_cancel (load_mono (Nat.le_add_right F a) _)
  refine ⟨cut,extra,fun a => ?_,?_,fun i => ?_,?_,fun a i j =>
    stripe_even (Nat.le_add_right F a) (e i) (e j),
    fun i j => load_even w F (e i) (e j),?_,?_,ho⟩
  · exact (Equiv.sum_comp e (stripe w F (F+a))).trans
      ((stripe_total hw (Nat.le_add_right F a)).trans (Nat.add_sub_cancel_left _ _))
  · exact (Equiv.sum_comp e (load w F)).trans (load_total hw _)
  · rw [join,Nat.add_sub_of_le hf,he]
  · intro a b hab i
    exact Nat.sub_le_sub_right (load_mono (Nat.add_le_add_left hab F) (e i)) _
  · intro i j
    simp only [join]
    exact load_even w (F+F) _ _
  · intro a b hab i j
    have hh (k) : cut b k - cut a k = stripe w (F+a) (F+b) (e k) := by
      unfold stripe
      rw [← join,← join,Nat.add_sub_add_right]
    dsimp only
    rw [hh,hh]
    exact stripe_even (Nat.add_le_add_left hab F) _ _

namespace Tape
variable (T : Tape X F)

def head (a : ℕ) := front X (T.cut a)
def rest (a : ℕ) := back X (T.cut a)
def strip (a b : ℕ) : Data n :=
  ∑ i, (piece (X i) (T.cut a i) (T.cut b i-T.cut a i) : Data n)

theorem fit (h : a ≤ (total X).card-F) : T.cut a ≤ heights X := by
  intro i
  exact (T.mono h i).trans ((Nat.le_add_right _ _).trans_eq (T.top i))
theorem head_rest (a : ℕ) : T.head a + T.rest a = total X := split_at X _

theorem add_strip (h : a ≤ b) : T.head a + T.strip a b = T.head b := by
  unfold head front strip
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Multiset.coe_add,piece,← List.take_add,Nat.add_sub_of_le (T.mono h i)]

theorem head_size (h : a ≤ (total X).card-F) : (T.head a).card = a := by
  rw [head,front,Multiset.card_sum]
  apply Eq.trans _ (T.count a)
  rw [amount]
  apply sum_congr rfl
  intro i _
  rw [Multiset.coe_card,List.length_take]
  exact min_eq_left (T.fit h i)

theorem strip_size (h : a ≤ b) (hb : b ≤ (total X).card-F) :
    (T.strip a b).card = b-a := by
  have he := congrArg Multiset.card (T.add_strip h)
  rw [Multiset.card_add,T.head_size (h.trans hb),T.head_size hb] at he
  omega

theorem strip_sorted (h : a ≤ b) (hb : b ≤ (total X).card-F) :
    Sliced w (T.strip a b) := by
  let Y : Matrix n w := fun i => piece (X i) (T.cut a i) (T.cut b i - T.cut a i)
  refine ⟨Y,rfl,?_,fun i => piece_order (T.sorted i) _ _⟩
  have he : heights Y = fun i => T.cut b i - T.cut a i := by
    funext i
    have he : T.cut b i ≤ (X i).length := T.fit hb i
    simp only [heights,Y,piece,List.length_take,List.length_drop]
    omega
  rw [he]
  exact T.gap h

theorem rest_size (h : a ≤ (total X).card-F) : (T.rest a).card = (total X).card-a := by
  have hh := congrArg Multiset.card (T.head_rest a)
  rw [Multiset.card_add,T.head_size h] at hh
  omega

/-- Joining both ends uses no comparisons. Every joined packet is a
subsequence of one and the same sorted column. -/
theorem paired_sorted (hf : F ≤ (total X).card-F) :
    Sliced w (T.head F + T.rest ((total X).card-F)) := by
  let a := (total X).card-F
  let Y (i : Fin w) := (X i).take (T.cut F i) ++ (X i).drop (T.cut a i)
  refine ⟨Y,?_,?_,?_⟩
  · simp only [Y,a,total,head,rest,front,back,← Multiset.coe_add,sum_add_distrib]
  · have hh : heights Y = fun i => T.cut F i + T.extra i := by
      funext i
      have ht : T.cut a i + T.extra i = (X i).length := T.top i
      have hu : T.cut F i ≤ T.cut a i := T.mono hf i
      simp only [heights,Y,List.length_append,List.length_take,List.length_drop]
      omega
    rw [hh]
    exact T.paired
  · intro i
    have hu : T.cut F i ≤ T.cut a i := T.mono hf i
    have hs := (List.take_sublist_take_left (l := X i) hu).append_right ((X i).drop (T.cut a i))
    rw [List.take_append_drop] at hs
    exact List.Pairwise.sublist hs (T.sorted i)

theorem margins (he : Ends X J g) (hg : g*w ≤ F) (hf : F ≤ (total X).card-F)
    (p : Input n) (b : ℕ) :
    ((low p b (total X):ℝ) ≤ J → (low p b (T.rest F):ℝ) ≤ 0.0066*low p b (total X)) ∧
    ((high p b (total X):ℝ) ≤ J →
      (high p b (T.head ((total X).card-F)):ℝ) ≤ 0.0066*high p b (total X)) := by
  constructor
  · exact fun h => (he p b _ (T.fit hf)).1 h (uniform_floor (T.even _) (by rwa [T.count]))
  intro h
  apply (he p b _ (T.fit le_rfl)).2 h
  intro i
  have hi := uniform_floor T.extra_even (hg.trans_eq T.extra_count.symm) i
  exact (Nat.add_le_add_left hi _).trans_eq (T.top i)
end Tape

structure Out (n : ℕ) where
  up : Data n
  dn : Digit → Data n

def Out.down (v : Out n) := ∑ i, v.dn i
def Out.all (v : Out n) := v.up + v.down

def Accuracy (v : Out n) (F : ℕ) (B Δ : ℝ) : Prop :=
  ∀ (p : Input n) (b j : ℕ), j ≤ 8 →
    (low p b (rightSum v.dn j):ℝ) ≤ B + max Δ ((low p b v.all - (F+(leftSum v.dn j).card):ℕ):ℝ) ∧
    (high p b (leftSum v.dn j):ℝ) ≤ B + max Δ (((F+(leftSum v.dn j).card) - low p b v.all:ℕ):ℝ)

def Escape (v : Out n) (J : ℝ) : Prop :=
  ∀ (p : Input n) (b : ℕ),
    ((low p b v.all:ℝ) ≤ J → (low p b v.down:ℝ) ≤ 0.0066*low p b v.all) ∧
    ((high p b v.all:ℝ) ≤ J → (high p b v.down:ℝ) ≤ 0.0066*high p b v.all)

structure CutOutput (v : Out n) (w F : ℕ) (l : Digit → ℕ) (B J Δ : ℝ) : Prop where
  size : ∀ i, (v.dn i).card = l i
  upSize : v.up.card = 2*F
  ordered : ∀ i, Sliced w (v.dn i)
  upOrdered : Sliced w v.up
  accurate : Accuracy v F B Δ
  escape : Escape v J

theorem readout (hw : 0 < w) (hx : Balanced (heights X)) (ho : ∀ i, Ordered (X i))
    (hb : ShiftErrors X B Δ) (he : Ends X J g) (hg : g*w ≤ F)
    (l : Digit → ℕ) (hs : F+(∑ i, l i)+F = (total X).card) :
    ∃ v : Out n, v.all = total X ∧ CutOutput v w F l B J Δ := by
  obtain ⟨T⟩ := tape_of hw hx ho (show F ≤ (total X).card by omega)
  let a := (total X).card - F
  let b (j : ℕ) := F+pos l j
  let v : Out n := ⟨T.head F + T.rest a,fun i => T.strip (b i.val) (b (i.val+1))⟩
  have hf : F ≤ (total X).card-F := by omega
  have ha : a ≤ (total X).card-F := le_rfl
  have endb : b 8 = a := by unfold b a; rw [pos_full,← hs,Nat.add_sub_cancel]
  have step (i : Digit) : b (i.val+1) = b i.val + l i := by unfold b; rw [pos_step,add_assoc]
  have fit (j) : b j ≤ (total X).card-F := by
    rw [← hs,Nat.add_sub_cancel]; exact Nat.add_le_add_left (pos_le l j) F
  have front_eq (j : ℕ) (hj : j ≤ 8) : T.head F + leftSum v.dn j = T.head (b j) := by
    have h := telescope (fun z => T.head (b z)) v.dn
      (fun i => T.add_strip (by rw [step]; omega : b i.val ≤ b (i.val+1))) hj
    simpa only [b,pos_zero,add_zero,leftSum] using h
  have all_eq : T.head F + v.down = T.head a := by
    simpa only [leftSum,before_full,endb,Out.down] using front_eq 8 le_rfl
  have eq : v.all = total X := by
    rw [Out.all,show v.up = T.head F + T.rest a from rfl,add_right_comm,all_eq,T.head_rest]
  have rest_eq (j : ℕ) (hj : j ≤ 8) : rightSum v.dn j + T.rest a = T.rest (b j) := by
    apply add_left_cancel (a := T.head (b j))
    rw [T.head_rest,← front_eq j hj,← add_assoc,add_assoc (T.head F),sides]
    exact (congrArg (· + T.rest a) all_eq).trans (T.head_rest _)
  have eqs : v.down + T.rest a = T.rest F := by
    simpa [b,rightSum,Out.down] using rest_eq 0 (by decide)
  refine ⟨v,eq,?_,?_,?_,?_,?_,?_⟩
  · intro i
    change (T.strip _ _).card = _
    rw [T.strip_size (by rw [step]; omega) (fit _),step,Nat.add_sub_cancel_left]
  · change (T.head F + T.rest a).card = _
    rw [Multiset.card_add,T.head_size hf,T.rest_size ha]
    unfold a; omega
  · intro i
    exact T.strip_sorted (by rw [step]; omega : b i.val ≤ b (i.val+1)) (fit _)
  · exact T.paired_sorted hf
  · intro p c j hj
    have hm := congrArg Multiset.card (front_eq j hj)
    rw [Multiset.card_add,T.head_size hf,T.head_size (fit _)] at hm
    rw [hm,eq]
    obtain ⟨u,z⟩ := hb p c _ (T.fit (fit j)) (T.even _)
    rw [T.count,← Tape.rest,← rest_eq j hj,low_add] at u
    rw [T.count,← Tape.head,← front_eq j hj,high_add] at z
    exact ⟨(Nat.cast_le.mpr (Nat.le_add_right _ _)).trans u,
      (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans z⟩
  · intro p c
    obtain ⟨u,z⟩ := T.margins he hg hf p c
    rw [eq]
    rw [← eqs,low_add] at u
    change _ → (high p c (T.head a):ℝ) ≤ _ at z
    rw [← all_eq,high_add] at z
    exact ⟨fun h => (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (u h),
      fun h => (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (z h)⟩
end
end AKS701.Circuit
