import AKS701.Borders

/-! The main cut proof on actual keys. Both directions use the
shifted estimate of Cut.shifted_cut. The derivation subtracts the mass already
present inside the tested subtrees before applying the splitter bound. -/
namespace AKS701.Tree
open Circuit Cut
noncomputable section
variable {n d t j : ℕ} {x : Node} {f : State (8^d)} {o : Outputs (8^d)}

theorem charge {a b z l m e x y w : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (he : (e:ℝ) ≤ μ*c) (hx : (x:ℝ) ≤ μ*(8*c)*ρ)
    (hy : (y:ℝ) ≤ μ*(8*c)*ρ) (hl : l+y = m) (hs : z+(l+x) ≤ e+(b-a))
    (hv : a + j + m = b) (hw : (w:ℝ) ≤ bulk c + max (μ*c) ((z-j:ℕ):ℝ)) :
    ((x+w:ℕ):ℝ) ≤ μ*(2*c) := by
  have hh : Balance e x y z j m (b-a) := ⟨by omega,by omega,by omega⟩
  exact shifted_cut hc he hx hy hh hw

theorem two_sides (p : Input n) (v : Out n) (j : ℕ) (hj : j ≤ 8)
    (H M L R : Data n) (a b c F : ℕ) (C : ℝ)
    (hc : 0 ≤ C)
    (he : H = M + (L+R)) (hspan : a+H.card = c)
    (hbox : F+(leftSum v.dn j).card + (F+(rightSum v.dn j).card) = M.card)
    (hg : a + (F+(leftSum v.dn j).card) + L.card = b)
    (hl : (low p a H:ℝ) ≤ μ*C) (hu : (high p c H:ℝ) ≤ μ*C)
    (hx : (low p b R:ℝ) ≤ μ*(8*C)*ρ) (hy : (high p b L:ℝ) ≤ μ*(8*C)*ρ)
    (hsl : a ≤ b → low p b H ≤ low p a H + (b-a))
    (hsu : b ≤ c → high p b H ≤ high p c H + (c-b))
    (hm : low p b M = low p b v.all) (hb : Accuracy v F (bulk C) (μ*C)) :
    ((low p b R + low p b (rightSum v.dn j):ℕ):ℝ) ≤ μ*(2*C) ∧
    ((high p b L + high p b (leftSum v.dn j):ℕ):ℝ) ≤ μ*(2*C) := by
  obtain ⟨hlo,hhi⟩ := hb p b j hj
  rw [← hm] at hlo hhi
  have hd := congrArg Multiset.card he
  rw [Multiset.card_add,Multiset.card_add] at hd
  have hr : b + (F+(rightSum v.dn j).card) + R.card = c := by omega
  have hel := hsl (by omega)
  have heu := hsu (by omega)
  have hloH : low p b H = low p b M + (low p b L + low p b R) := by rw [he,low_add,low_add]
  have hhiH : high p b H = high p b M + (high p b R + high p b L) := by
    rw [he,high_add,high_add,add_comm (high p b L)]
  rw [hloH] at hel
  rw [hhiH] at heu
  have hzero : F+(leftSum v.dn j).card-low p b M = high p b M-(F+(rightSum v.dn j).card) :=
    by have := low_high p b M; omega
  rw [hzero] at hhi
  exact ⟨charge hc hl hx hy (low_high p b L) hel hg hlo,
    charge hc hu hy hx ((add_comm _ _).trans (low_high p b R)) heu hr hhi⟩

theorem Play.cross (q : Play d t f o) (st : Stock d t f) (h : Step d t)
    (sh : Sharp d t f) (hb : Launched d t f) (hs : Splits d t x.length) :
    Tests d (t+1) (t+1) 0 (move o) x := by
  intro p j hj
  let b := border d (t+1) x j
  obtain ⟨hl,hu⟩ := sh.exterior hs.1 p
  obtain ⟨hx,hy⟩ := sh.pending st h hs.2 p j hj
  rw [side_cap hs.1,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  have hh := two_sides p (o x) j hj (heap d f x) (f x).live
    (leftSum (family d f x 0) j) (rightSum (family d f x 0) j)
    (lower d t x) b (upper d t x) (fringe d t x.length) (cap d t x.length)
    (by positivity) (heap_decomp st h.toWindow x j) (st.length hs.1)
    (q.blocks hs j) (q.geometry st h hs hj) hl hu hx hy
    (fun h' => (hb.unique st h.toWindow x p h').1)
    (fun h' => (hb.unique st h.toWindow x p h').2) (q.node x false p b)
    ((q x).split hs).accurate
  have hleft : high p b (leftSum (family d (move o) x 0) j) =
      high p b (leftSum (family d f x 0) j) + high p b (leftSum (o x).dn j) :=
    q.enter_group st h hs.1.2.2 (before 8 j) true p b
  have hright : low p b (rightSum (family d (move o) x 0) j) =
      low p b (rightSum (family d f x 0) j) + low p b (rightSum (o x).dn j) :=
    q.enter_group st h hs.1.2.2 (after 8 j) false p b
  unfold b at hleft hright
  rw [down_cap hs.1,Nat.cast_mul,Nat.cast_ofNat,pow_zero,mul_one,hleft,hright]
  exact hh

theorem Play.sharp (q : Play d t f o) (st : Stock d t f) (h : Step d t)
    (sh : Sharp d t f) (hb : Launched d t f) : Sharp d (t+1) (move o) := by
  refine ⟨?_,q.odd st h sh⟩
  intro x ha r
  cases r with
  | zero =>
    by_cases hs : Splits d t x.length
    · exact q.cross st h sh hb hs
    · exact q.quiet st h sh ha hs
  | succ r => exact q.positive_even st h sh ha r

structure Valid (d t : ℕ) (f : State (8^d)) : Prop where
  stock : Stock d t f
  sharp : Sharp d t f
  built : Launched d t f

theorem Valid.next (v : Valid d t f) (h : Step d t) : ∃ g, Valid d (t+1) g := by
  obtain ⟨o,q⟩ := v.stock.play h
  exact ⟨move o,q.stock v.stock h,q.sharp v.stock h v.sharp v.built,q.advance v.stock h v.built⟩

theorem evolve (hd : 10 ≤ d) (first : ∃ f, Valid d 1 f) (ht : 1 ≤ t) (he : t ≤ finalTime d) :
    ∃ f, Valid d t f := by
  induction t,ht using Nat.le_induction with
  | base => exact first
  | succ t ht ih =>
    obtain ⟨f,v⟩ := ih (by omega)
    exact v.next ⟨⟨hd,ht,by omega⟩,he⟩

end
end AKS701.Tree
