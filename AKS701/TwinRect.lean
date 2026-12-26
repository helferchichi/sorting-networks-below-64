import AKS701.TwinErrors
import AKS701.Mixed

/-!
# Dispatch of the two populations

Truncate each family of q sorted source columns to a whole number of
four-key groups per source. The spare keys use two consecutive stripes
of the same cyclic allocation. The actual destination heights, including
these spare keys, are balanced for each family and for their union.
-/
namespace AKS701.Circuit
open Finset Shuffle
noncomputable section
variable {q n m a s u t b : ℕ} {D U : Data n}
  {L : Layout q (2*q) 2} {xs ys : PairRows q}
set_option maxHeartbeats 1000000

theorem extract_full (_hq : 0 < q) (hd : Sliced q D)
    (hx : m = D.card/(4*q)+D.card/(4*q)) :
    ∃ (X : Matrix n q) (R : Data n), total X + R = D ∧ R.card = D.card%(4*q) ∧
      (∀ i, Ordered (X i)) ∧ ∀ i, (X i).length = m*2 := by
  obtain ⟨Y,he,hb,ho⟩ := hd
  have hw : amount (heights Y) = D.card := (total_card _).symm.trans (congrArg _ he)
  have hf : m*2*q ≤ amount (heights Y) := by
    rw [hw,hx,show (D.card/(4*q)+D.card/(4*q))*2*q = 4*q*(D.card/(4*q)) by ring]
    exact Nat.mul_div_le _ _
  let X (i : Fin q) := (Y i).take (m*2)
  let R := ∑ i, ((Y i).drop (m*2) : Data n)
  have hs : total X + R = D := by
    rw [← he,total,total,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [Multiset.coe_add]; simp only [X,List.take_append_drop]
  have hl (i : Fin q) : (X i).length = m*2 :=
    (List.length_take).trans (min_eq_left (uniform_floor hb hf i))
  refine ⟨X,R,hs,?_,fun i => List.Pairwise.take (ho i),hl⟩
  have hu : (total X).card = 4*q*(D.card/(4*q)) := by
    simp only [total,Multiset.card_sum,Multiset.coe_card,hl,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul,hx]
    ring
  have hh := congrArg Multiset.card hs
  rw [Multiset.card_add,hu] at hh
  have := Nat.mod_add_div D.card (4*q)
  omega

abbrev Bundle (n w : ℕ) := Fin w → Data n

def sizes {w : ℕ} (Z : Bundle n w) : Heights w := fun j => (Z j).card

def two_more (L : Layout q (2*q) 2) (xs : PairRows q) (u : Heights (2*q)) :=
  ∃ v, Profile L xs v ∧ ∀ j, v j ≤ u j ∧ u j ≤ v j + 2

theorem together {v w z : Heights (2*q)} (hv : two_more L xs v) (hw : two_more L ys w)
    (he : ∀ j, v j + w j = z j) : TwinProfile L xs ys z := by
  obtain ⟨a,ha,ha'⟩ := hv
  obtain ⟨b,hb,hb'⟩ := hw
  apply twin_profile ha hb
  intro j
  have := ha' j
  have := hb' j
  rw [← he j]; omega

structure Portion (L : Layout q (2*q) 2) (xs : PairRows q) (D : Data n) (a : ℕ)
    (Z : Bundle n (2*q)) : Prop where
  mass : ∑ j, Z j = D
  shape : ∀ j, sizes Z j = xs.length + stripe (2*q) a (a+D.card%(4*q)) j
  lower : ∀ p b, two_more L xs (fun j => low p b (Z j))
  upper : ∀ p b, two_more L.flip xs.reverse (fun j => high p b (Z j))

theorem Portion.bal {Z : Bundle n (2*q)} (h : Portion L xs D a Z) :
    Balanced (sizes Z) := by
  intro i j
  rw [h.shape,h.shape]
  have := stripe_even (Nat.le_add_right a (D.card%(4*q))) i j
  omega

theorem Portion.fit {Z : Bundle n (2*q)} (h : Portion L xs D a Z)
    (hf : D.card ≤ m*(2*q)) : ∀ j, (Z j).card ≤ m := by
  apply uniform_ceiling h.bal
  rw [← h.mass,Multiset.card_sum] at hf
  exact hf

theorem portion (L : Layout q (2*q) 2) (hq : 0 < q) (hd : Sliced q D)
    (hx : xs.length = D.card/(4*q)+D.card/(4*q)) (a : ℕ) :
    ∃ Z, Portion L xs D a Z := by
  obtain ⟨X,R,hm,hr,ho,hl⟩ := extract_full hq hd hx
  have hc : Rect X (xs.length*2) := ⟨ho,fun i => (hl i).le,
    fun i j => by simp only [heights,hl]; omega⟩
  let T := toColumn L xs X
  have ht (j : Fin (2*q)) : (T j).card = xs.length := by
    have hu := column_shape L xs ho
    have ha := short_prefix L xs (heights X) {j} hc.fit
    have hb := full_prefix L xs (heights X) {j} le_rfl (fun i => (hl i).ge)
    rw [hu] at ha hb
    simp only [part,sum_singleton,card_singleton,Nat.cast_one,mul_one] at ha hb
    exact_mod_cast le_antisymm ha hb
  let l := stripe (2*q) a (a+D.card%(4*q))
  have hu : amount l = R.card := by
    rw [hr,stripe_total (by omega) (by omega),Nat.add_sub_cancel_left]
  obtain ⟨E,hE,hl'⟩ := arrange_any R l hu
  have he (j) : (E j).length ≤ 2 := by
    have hf := Nat.mod_lt D.card (by omega : 0 < 4*q)
    rw [← hr,← hu] at hf
    exact (congrFun hl' j).trans_le (uniform_ceiling (m := 2)
      (stripe_even (by omega)) (by unfold l at hf; omega) j)
  have hlo (p b) : Matches L xs (lows p b X) (fun j => low p b (T j)) := by
    intro S
    rw [columns_low _ _ ho,part,Nat.cast_sum]
  refine ⟨fun j => T j + (E j : Data n),?_,?_,?_,?_⟩
  · rw [sum_add_distrib,show ∑ j, T j = total X from all_columns L xs hc]
    exact (congrArg (total X + ·) hE).trans hm
  · intro j
    change (T j + (E j : Data n)).card = _
    rw [Multiset.card_add,Multiset.coe_card,ht]
    exact congrArg (xs.length + ·) (congrFun hl' j)
  · intro p b
    refine ⟨_,⟨_,hlo p b⟩,?_⟩
    intro j
    have hj := low_le p b (E j)
    rw [Multiset.coe_card] at hj
    simp only [low_add]
    have := he j
    omega
  · intro p b
    have hrev := reverse_matches (hlo p b) fun j => (low_le p b (T j)).trans (ht j).le
    refine ⟨_,⟨_,hrev⟩,?_⟩
    intro j
    have hj := high_le p b (E j)
    rw [Multiset.coe_card] at hj
    simp only [high_add]
    have hh := low_high p b (T j)
    have := ht j
    have := he j
    omega

variable {Z W : Bundle n (2*q)}

theorem Portion.both (hd : Portion L xs D 0 Z)
    (hu : Portion L ys U (D.card%(4*q)) W) :
    Balanced (fun i => (Z i).card + (W i).card) := by
  let a := D.card%(4*q)
  let b := U.card%(4*q)
  have he (j) : (Z j).card + (W j).card =
      xs.length + ys.length + stripe (2*q) 0 (a+b) j := by
    change sizes Z j + sizes W j = _
    rw [hd.shape,hu.shape,zero_add,← stripe_join (Nat.zero_le a) (Nat.le_add_right a b)]
    unfold a b; omega
  intro i j
  simp only [he]
  have := stripe_even (Nat.zero_le (a+b)) i j
  omega

theorem Portion.combined (hd : Portion L xs D 0 Z)
    (hu : Portion L ys U (D.card%(4*q)) W) (hf : D.card+U.card ≤ 2^19*q) :
    ∀ i, (Z i).card + (W i).card ≤ 2^18 := by
  apply uniform_ceiling (hd.both hu)
  rw [amount,sum_add_distrib,← Multiset.card_sum,← Multiset.card_sum,hd.mass,hu.mass]
  omega

theorem sortWith (S : Sorter m b) (M : Data n) (h : M.card ≤ m) (t : ℕ) :
    ∃ y : Packet n, Ordered y ∧ Build (stamp t M) (stamp (t+b) y) := by
  obtain ⟨v,hv,_⟩ := prepare_eq M.toList (m := m) (by simpa using h)
  rw [Multiset.coe_toList] at hv
  rw [← hv]
  exact ordered_output S.1 v t S.2.1 (fun _ _ => S.2.2 Bool _)

theorem join_sorted (S : Sorter m b) (M N : Data n) (hf : M.card+N.card ≤ 2^18)
    (hm : M.card ≤ m) (hd : s+b+18 ≤ t) (hu : u+A 18+18 ≤ t) :
    ∃ y : Packet n, Ordered y ∧ Build (stamp s M + stamp u N) (stamp t y) := by
  obtain ⟨x,hx,hM⟩ := sortWith S M hm s
  obtain ⟨z,hz,hN⟩ := sort N (show N.card ≤ 2^18 by omega) u
  have hx' : M.card = x.length := hM.size
  have hz' : N.card = z.length := hN.size
  obtain ⟨y,hy,h⟩ := meet hx hz (by omega : x.length+z.length ≤ 2^18) hd hu
  exact ⟨y,hy,(hM.join hN).trans h⟩

theorem twin_rectangle (S : Sorter m b) (hq : 35 ≤ q) (hd : Sliced q D) (hu : Sliced q U)
    (hf : D.card+U.card ≤ 2^19*q) (hD : D.card ≤ m*(2*q))
    (hd' : s+b+18 ≤ t) (hu' : u+A 18+18 ≤ t) :
    ∃ Y : Matrix n (2*q), Rect Y (2^18) ∧ ShiftErrors Y (0.76*(658*q)) (658*q) ∧
      Ends Y (658*q) 468 ∧ Build (stamp s D + stamp u U) (stamp t (total Y)) := by
  have hs : D.card/(4*q)+U.card/(4*q) ≤ 2^17 := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < 4*q)
    rw [mul_add]
    have := Nat.mul_div_le D.card (4*q)
    have := Nat.mul_div_le U.card (4*q)
    omega
  obtain ⟨xs,ys,hx,hy,hg⟩ := fixed_twin (paired q) hq hs
  obtain ⟨Z,hz⟩ := portion (paired q) (by omega) hd hx 0
  obtain ⟨W,hw⟩ := portion (paired q) (by omega) hu hy (D.card%(4*q))
  have hfit := hz.combined hw hf
  choose Y ho hb using fun j => join_sorted S (Z j) (W j) (hfit j) (hz.fit hD j) hd' hu'
  have hh : (fun j => (Z j).card+(W j).card) = heights Y :=
    funext fun j => (hb j).two_size
  have hr : Rect Y (2^18) := by
    refine ⟨ho,?_,by rw [← hh]; exact hz.both hw⟩
    intro i
    exact (congrFun hh.symm i).trans_le (hfit i)
  have hl (p b) : TwinProfile (paired q) xs ys (lows p b Y) := by
    apply together (hz.lower p b) (hw.lower p b)
    intro j
    simpa using (hb j).erase_low p b
  have hh' (p b) : TwinProfile (paired q).flip xs.reverse ys.reverse (highs p b Y) := by
    apply together (hz.upper p b) (hw.upper p b)
    intro j
    simpa using (hb j).erase_high p b
  obtain ⟨h1,h2⟩ := errors_of_twin (by omega) hg ho hl hh'
  refine ⟨Y,hr,h1,h2,?_⟩
  rw [← hz.mass,← hw.mass,total,stamp_sum,stamp_sum,stamp_sum,← sum_add_distrib]
  exact Build.sum fun i _ => hb i

end
end AKS701.Circuit
