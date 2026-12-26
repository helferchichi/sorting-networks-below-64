import AKS701.WaveBorders

/-! Rank charges at the handoff. Pending low and high errors are counted
separately. The new test accounts for the mass already in each subtree. -/
namespace AKS701.Wave
open Circuit
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Param}
variable {n d t j : ℕ} {x : Node Z} {f : State Z (Z.b^d)} {o : Outputs Z (Z.b^d)}

theorem charge {a b z l m e x y w : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (he : (e:ℝ) ≤ Z.mu*c) (hx : (x:ℝ) ≤ Z.mu*c/4)
    (hy : (y:ℝ) ≤ Z.mu*c/4) (hl : l+y = m) (hs : z+(l+x) ≤ e+(b-a))
    (hv : a + j + m = b) (hw : (w:ℝ) ≤ Z.mu*c/2 + ((z-j:ℕ):ℝ)) :
    ((x+w:ℕ):ℝ) ≤ Z.mu*(2*c) := by
  have hm := mul_nonneg Z.mu_pos.le hc
  rw [Nat.cast_add]
  rcases le_total z j with hj|hj
  · rw [Nat.sub_eq_zero_of_le hj,Nat.cast_zero] at hw
    linarith
  · have ht : (x:ℝ) + ((z-j:ℕ):ℝ) ≤ (e:ℝ) + y := by
      exact_mod_cast (by omega : x + (z-j) ≤ e+y)
    linarith

theorem two_sides (p : Input n) (v : Out Z n) (j : ℕ) (hj : j ≤ Z.b)
    (H M L R : Data n) (a b c F : ℕ) (C : ℝ)
    (hc : 0 ≤ C)
    (he : H = M + (L+R)) (hspan : a+H.card = c)
    (hbox : F+(west v.dn j).card + (F+(east v.dn j).card) = M.card)
    (hg : a + (F+(west v.dn j).card) + L.card = b)
    (hl : (low p a H:ℝ) ≤ Z.mu*C) (hu : (high p c H:ℝ) ≤ Z.mu*C)
    (hx : (low p b R:ℝ) ≤ Z.mu*C/4) (hy : (high p b L:ℝ) ≤ Z.mu*C/4)
    (hsl : a ≤ b → low p b H ≤ low p a H + (b-a))
    (hsu : b ≤ c → high p b H ≤ high p c H + (c-b))
    (hm : low p b M = low p b v.all) (hb : Accuracy v F (Z.mu*C/2)) :
    ((low p b R + low p b (east v.dn j):ℕ):ℝ) ≤ Z.mu*(2*C) ∧
    ((high p b L + high p b (west v.dn j):ℕ):ℝ) ≤ Z.mu*(2*C) := by
  obtain ⟨hlo,hhi⟩ := hb p b j hj
  rw [← hm] at hlo hhi
  have hd := congrArg Multiset.card he
  rw [Multiset.card_add,Multiset.card_add] at hd
  have hr : b + (F+(east v.dn j).card) + R.card = c := by omega
  have hel := hsl (by omega)
  have heu := hsu (by omega)
  have hloH : low p b H = low p b M + (low p b L + low p b R) := by rw [he,low_add,low_add]
  have hhiH : high p b H = high p b M + (high p b R + high p b L) := by
    rw [he,high_add,high_add,add_comm (high p b L)]
  rw [hloH] at hel
  rw [hhiH] at heu
  have hzero : F+(west v.dn j).card-low p b M = high p b M-(F+(east v.dn j).card) :=
    by have := low_high p b M; omega
  rw [hzero] at hhi
  exact ⟨charge (Z := Z) hc hl hx hy (low_high p b L) hel hg hlo,
    charge (Z := Z) hc hu hy hx ((add_comm _ _).trans (low_high p b R)) heu hr hhi⟩

theorem Play.cross (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (sh : Sharp d t f) (hb : Launched d t f) (hs : Splits Z d t x.length) :
    Tests d (t+1) (t+1) 0 (move o) x := by
  intro p j hj
  let b := border d (t+1) x j
  obtain ⟨hl,hu⟩ := sh.exterior hs.1 p
  obtain ⟨hx,hy⟩ := sh.pending st h hs.2 p j hj
  rw [side_cap hs.1,Nat.cast_mul,Z.side] at hx hy
  have hh := two_sides p (o x) j hj (heap d f x) (f x).live
    (west (family d f x 0) j) (east (family d f x 0) j)
    (lower d t x) b (upper d t x) (fringe Z d t x.length) (cap Z d t x.length)
    (by positivity) (heap_decomp st h.toWindow x j) (st.length hs.1)
    (q.blocks hs j) (q.geometry st h hs hj) hl hu hx hy
    (fun h' => (hb.unique st h.toWindow x p h').1)
    (fun h' => (hb.unique st h.toWindow x p h').2) (q.node x false p b)
    ((q x).split hs).accurate
  have hleft : high p b (west (family d (move o) x 0) j) =
      high p b (west (family d f x 0) j) + high p b (west (o x).dn j) :=
    q.enter_group st h hs.1.2.2 (before Z.b j) true p b
  have hright : low p b (east (family d (move o) x 0) j) =
      low p b (east (family d f x 0) j) + low p b (east (o x).dn j) :=
    q.enter_group st h hs.1.2.2 (after Z.b j) false p b
  unfold b at hleft hright
  rw [down_cap hs.1,Nat.cast_mul,Nat.cast_ofNat,pow_zero,mul_one,hleft,hright]
  exact hh

theorem Play.sharp (q : Play d t f o) (st : Stock d t f) (h : Step Z d t)
    (sh : Sharp d t f) (hb : Launched d t f) : Sharp d (t+1) (move o) := by
  refine ⟨?_,q.odd st h sh⟩
  intro x ha r
  cases r with
  | zero =>
    by_cases hs : Splits Z d t x.length
    · exact q.cross st h sh hb hs
    · exact q.quiet st h sh ha hs
  | succ r => exact q.positive_even st h sh ha r

structure Valid (Z : Param) (d t : ℕ) (f : State Z (Z.b^d)) : Prop where
  stock : Stock d t f
  sharp : Sharp d t f
  built : Launched d t f

theorem Valid.next (H : Large Z) (v : Valid Z d t f) (h : Step Z d t) : ∃ g, Valid Z d (t+1) g := by
  obtain ⟨o,q⟩ := v.stock.play H h
  exact ⟨move o,q.stock v.stock h,q.sharp v.stock h v.sharp v.built,q.advance v.stock h v.built⟩

theorem evolve (H : Large Z) (hd : 64 ≤ d) (first : ∃ f, Valid Z d 1 f) (ht : 1 ≤ t) (he : t ≤ finish d) :
    ∃ f, Valid Z d t f := by
  induction t,ht using Nat.le_induction with
  | base => exact first
  | succ t ht ih =>
    obtain ⟨f,v⟩ := ih (by omega)
    exact v.next H ⟨⟨hd,ht,by omega⟩,he⟩

end
end AKS701.Wave
