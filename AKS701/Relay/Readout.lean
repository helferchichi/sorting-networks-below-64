import AKS701.Relay.Guards

/-!
# Local interface and arbitrary-radix readout

A Build already enforces
comparison depth, fixed wiring and simultaneous correctness on all rank
permutations. E counts low keys following the correct prefix. The local
hypothesis does not include any outer calendar or routing assumptions.
-/
namespace AKS701.Relay
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000
variable {Z Q : Param} {d t i j k n c F : ℕ}

def Param.twice (Z : Param) : Param := ⟨2*Z.h, by have := Z.base; omega⟩

theorem Param.twice_z (Z : Param) : Z.twice.z = 2*Z.z-2 := by unfold twice z; dsimp; omega
def E (p : Input n) (b : ℕ) (y : Packet n) := low p b (y.drop (low p b y))
def middle (y : Packet n) (F : ℕ) := piece y F (y.length-2*F)

def Rare (Q : Param) (c : ℕ) (M N : Data n) :=
  ∀ (p : Input n) (b : ℕ),
    ((low p b M:ℝ) ≤ Q.mu*c → (low p b N:ℝ) ≤ Q.eps*low p b M) ∧
    ((high p b M:ℝ) ≤ Q.mu*c → (high p b N:ℝ) ≤ Q.eps*high p b M)
structure Local (Q : Param) (c F : ℕ) (y : Packet n) : Prop where
  bulk : ∀ p b, (E p b y : ℝ) ≤ Q.mu*c/112
  ends : 0 < F → Rare Q c (y : Data n) (↑(middle y F) : Data n)

theorem low_cut (p : Input n) (b : ℕ) (y : Packet n) (j : ℕ) :
    low p b (y.drop j) ≤ E p b y + (low p b y - j) := by
  let a := low p b y
  unfold E
  change low p b (y.drop j) ≤ low p b (y.drop a) + (a-j)
  rcases le_total j a with h|h
  · have hd : (↑(y.drop j):Data n) =
        (↑((y.drop j).take (a-j)):Data n) + (↑(y.drop a):Data n) := by
      have e := List.take_append_drop (a-j) (y.drop j)
      rw [List.drop_drop,Nat.add_sub_of_le h] at e
      rw [Multiset.coe_add,e]
    have hl := low_le p b ((y.drop j).take (a-j))
    rw [Multiset.coe_card,List.length_take] at hl
    rw [hd,low_add]; omega
  · have hd : (↑(y.drop a):Data n) =
        (↑((y.drop a).take (j-a)):Data n) + (↑(y.drop j):Data n) := by
      have e := List.take_append_drop (j-a) (y.drop a)
      rw [List.drop_drop,Nat.add_sub_of_le h] at e
      rw [Multiset.coe_add,e]
    rw [hd,low_add]; omega

theorem Local.cuts {y : Packet n} (h : Local Q c F y) (p : Input n) (b j : ℕ)
    (hj : j ≤ y.length) :
    (low p b (y.drop j):ℝ) ≤ Q.mu*c/112 + ((low p b y - j:ℕ):ℝ) ∧
    (high p b (y.take j):ℝ) ≤ Q.mu*c/112 + ((j - low p b y:ℕ):ℝ) := by
  have hl := low_cut p b y j
  have hh := low_high p b (y.take j)
  rw [Multiset.coe_card,List.length_take,min_eq_left hj] at hh
  have hd : low p b (y.take j) + low p b (y.drop j) = low p b y := by
    rw [← low_add, Multiset.coe_add,List.take_append_drop]
  have hu : high p b (y.take j) ≤ E p b y + (j - low p b y) := by omega
  constructor
  · have := Nat.cast_le (α := ℝ) |>.mpr hl
    rw [Nat.cast_add] at this
    exact this.trans (add_le_add (h.bulk p b) le_rfl)
  · have := Nat.cast_le (α := ℝ) |>.mpr hu
    rw [Nat.cast_add] at this
    exact this.trans (add_le_add (h.bulk p b) le_rfl)

theorem ordered_local {y : Packet n} (ho : Ordered y) (hf : F = 0 ∨ Q.g*F = c)
    (hl : 2*F ≤ y.length) : Local Q c F y := by
  have hm := Q.mu_pos
  constructor
  · intro p b; rw [E,ho.drop_low,Nat.sub_self,Nat.cast_zero]; positivity
  intro hF
  have he : (Q.g:ℝ)*F = c := by exact_mod_cast hf.resolve_left hF.ne'
  have hq : Q.mu*c ≤ (F:ℝ) := by
    rw [← he,Param.mu]; have := Q.real_g; field_simp; linarith [Nat.cast_nonneg (α := ℝ) F]
  intro p b
  have hm' : (↑(y.drop F):Data n) = (↑(middle y F):Data n) + (↑(y.drop (y.length-F)):Data n) := by
    have e := List.take_append_drop (y.length-2*F) (y.drop F)
    rw [List.drop_drop,show F+(y.length-2*F) = y.length-F by omega] at e
    rw [Multiset.coe_add,middle,piece,e]
  have hu : (↑(y.take (y.length-F)):Data n) = (↑(y.take F):Data n) + (↑(middle y F):Data n) := by
    rw [middle,piece,Multiset.coe_add,← List.take_add]; congr 2; omega
  have := Q.eps_pos
  constructor
  · intro h
    have hb : low p b y ≤ F := by exact_mod_cast h.trans hq
    have hz := ho.drop_low p b F
    rw [hm',low_add] at hz
    rw [show low p b (middle y F) = 0 by omega,Nat.cast_zero]; positivity
  · intro h
    have hb : high p b y ≤ F := by exact_mod_cast h.trans hq
    have hz := ho.take_high p b (Nat.sub_le y.length F)
    have ht := low_high p b y
    rw [Multiset.coe_card] at ht
    rw [hu,high_add] at hz
    rw [show high p b (middle y F) = 0 by omega,Nat.cast_zero]; positivity

structure Out (Z : Param) (n : ℕ) where
  up : Data n
  dn : Fin Z.b → Data n

def Out.down (v : Out Z n) := ∑ i, v.dn i
def Out.all (v : Out Z n) := v.up + v.down

def Accuracy (v : Out Z n) (F : ℕ) (B : ℝ) : Prop :=
  ∀ (p : Input n) (b j : ℕ), j ≤ Z.b →
    (low p b (east v.dn j):ℝ) ≤ B + ((low p b v.all - (F+(west v.dn j).card):ℕ):ℝ) ∧
    (high p b (west v.dn j):ℝ) ≤ B + (((F+(west v.dn j).card) - low p b v.all:ℕ):ℝ)

structure CutOutput (v : Out Z n) (Q : Param) (c F : ℕ) (l : Fin Z.b → ℕ) (small : Prop) : Prop where
  size : ∀ i, (v.dn i).card = l i
  upSize : v.up.card = 2*F
  ordered : small → ∀ i, Sliced 1 (v.dn i)
  upSorted : small → Sliced 1 v.up
  accurate : Accuracy v F (Q.mu*c/112)
  escape : 0 < F → Rare Q c v.all v.down

theorem readout {y : Packet n} {small : Prop} (hb : Local Q c F y)
    (ho : small → Ordered y) (l : Fin Z.b → ℕ) (hs : F+(∑ i, l i)+F = y.length) :
    ∃ v : Out Z n, v.all = ↑y ∧ CutOutput v Q c F l small := by
  let a := y.length-F
  let b (j : ℕ) := F+pos l j
  let head (i : ℕ) := (↑(y.take i) : Data n)
  let rest (i : ℕ) := (↑(y.drop i) : Data n)
  let v : Out Z n := ⟨head F + rest a,fun i => ↑(piece y (b i.val) (l i))⟩
  have join (j) : head j + rest j = ↑y := by rw [Multiset.coe_add,List.take_append_drop]
  have endb : b Z.b = a := by unfold b a; rw [pos_full,← hs,Nat.add_sub_cancel]
  have step (i : Fin Z.b) : b (i.val+1) = b i.val + l i := by unfold b; rw [pos_step,add_assoc]
  have fit (j) : b j ≤ y.length := by have := pos_le l j; unfold b; omega
  have front_eq (j : ℕ) (hj : j ≤ Z.b) : head F + west v.dn j = head (b j) := by
    have h := telescope (fun z => head (b z)) v.dn (fun i => by
      change head (b i.val) + ↑(piece y (b i.val) (l i)) = head (b (i.val+1))
      dsimp only [head]
      rw [step,piece,Multiset.coe_add,← List.take_add]) hj
    simpa only [b,pos_zero,add_zero,west] using h
  have all_eq : head F + v.down = head a := by
    simpa only [west,before_full,endb,Out.down] using front_eq Z.b le_rfl
  have eq : v.all = ↑y := by
    rw [Out.all,show v.up = head F + rest a from rfl,add_right_comm,all_eq,join]
  have rest_eq (j : ℕ) (hj : j ≤ Z.b) : east v.dn j + rest a = rest (b j) := by
    apply add_left_cancel (a := head (b j))
    rw [join,← front_eq j hj,← add_assoc,add_assoc (head F),sums]
    exact (congrArg (· + rest a) all_eq).trans (join _)
  have eqs : v.down = (↑(middle y F):Data n) := by
    apply add_left_cancel (a := head F)
    rw [all_eq]; dsimp only [head]
    rw [middle,piece,Multiset.coe_add,← List.take_add,
      show F+(y.length-2*F) = a by unfold a; omega]
  refine ⟨v,eq,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have h := fit (i.val+1); rw [step] at h
    change (↑(piece y (b i.val) (l i)) : Data n).card = _
    rw [Multiset.coe_card,piece,List.length_take,List.length_drop]; omega
  · change (head F + rest a).card = _
    dsimp only [head,rest]
    rw [Multiset.card_add,Multiset.coe_card,Multiset.coe_card,List.length_take,List.length_drop]
    unfold a; omega
  · intro hl i; exact Sliced.one (piece_order (ho hl) _ _)
  · intro hl
    change Sliced 1 (head F + rest a)
    rw [show head F + rest a = (↑(y.take F ++ y.drop a) : Data n) from rfl]
    apply Sliced.one
    have hy : Ordered (y.take F ++ y.drop F) := by rw [List.take_append_drop]; exact ho hl
    have hs' : F ≤ a := by unfold a; omega
    have hd : List.Sublist (y.drop a) (y.drop F) := by
      rw [show a = F+(a-F) by omega,← List.drop_drop]
      exact List.drop_sublist _ _
    exact List.Pairwise.sublist (hd.append_left _) hy
  · intro p u j hj
    have hm := congrArg Multiset.card (front_eq j hj)
    dsimp only [head] at hm
    rw [Multiset.card_add,Multiset.coe_card,Multiset.coe_card,List.length_take,List.length_take,
      min_eq_left (show F ≤ y.length by omega),min_eq_left (fit j)] at hm
    rw [hm,eq]
    obtain ⟨h1,h2⟩ := hb.cuts p u _ (fit j)
    change (low p u (rest (b j)):ℝ) ≤ _ at h1
    change (high p u (head (b j)):ℝ) ≤ _ at h2
    rw [← rest_eq j hj,low_add] at h1
    rw [← front_eq j hj,high_add] at h2
    exact ⟨(Nat.cast_le.mpr (Nat.le_add_right _ _)).trans h1,
      (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans h2⟩
  · rw [eq,eqs]; exact hb.ends

end
end AKS701.Relay
