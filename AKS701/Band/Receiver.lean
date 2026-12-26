import AKS701.Band.Rows
import AKS701.Relay.Receiver

/-! ## Band: Sort -/

/-!
The column sorter and the earlier all-width logarithmic sorter are both
available at the interface. Use the better bound, with a floor that
keeps the column preparation mode distinct from the fast one.
-/
namespace AKS701.Relay.Band
open Law Circuit SortingDepth Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {Z : Param} {w m l k d t s u n F : ℕ}

def sortFee (w : ℕ) := max (10*w) (min (w*(w+1)/2-w/4) (584*w/3-2097))

theorem sortPower (hw : 28 ≤ w) :
    ∃ S : ComparatorNetwork (2^w), ComparatorNetwork.Sorts.{0} S ∧ S.depth ≤ sortFee w := by
  have hn : 2^27 < (2:ℕ)^w := Nat.pow_lt_pow_right (by decide) hw
  by_cases ha : w*(w+1)/2-w/4 ≤ 584*w/3-2097
  · obtain ⟨S,hs,ho⟩ := columnPow w
    rw [A_eq] at hs
    exact ⟨S,ho,by unfold sortFee; omega⟩
  obtain ⟨S,hs,ht⟩ := asymptotic_584 hn
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,Real.logb_rpow (by norm_num) (by norm_num)] at ht
  have hd : 3*(S.depth+2097) ≤ 584*w := by
    exact_mod_cast (by linarith : 3*((S.depth:ℝ)+2097) ≤ 584*w)
  exact ⟨S,hs,by unfold sortFee; omega⟩

theorem block_net (h : d ≤ 2^w) (hw : 28 ≤ w) :
    ∃ g : Bits (Fin d) → Bits (Fin d), Net (sortFee w) g ∧ ∀ x, Monotone (g x) := by
  obtain ⟨S,hs,hd⟩ := sortPower hw
  exact ⟨_,raw_net (S.restrictWires d h) ((restrictWires_depth_le _ _ _).trans hd),
    fun x => restrictWires_sorts _ _ _ (hs Bool) Bool x⟩

theorem columns (Z : Param) (hl : Z.block ≤ l) (hm : m ≤ 2*2^l) :
    ∃ g : Bits (Fin m) → Bits (Fin m), Ready Z l (sortFee Z.block) g := by
  let q := 2^(l+1-Z.block)
  let d := m/q
  have hq : 0 < q := by unfold q; positivity
  have hd : d ≤ 2^Z.block := by
    apply Nat.le_of_mul_le_mul_left _ hq
    apply (Nat.mul_div_le _ _).trans (hm.trans _)
    rw [show q = 2^(l+1-Z.block) from rfl,← pow_add,Nat.sub_add_cancel
      (by omega : Z.block ≤ l+1),pow_succ']
  obtain ⟨g,hg,ho⟩ := block_net hd (by unfold Param.block; omega)
  obtain ⟨s,hs,hc⟩ := stripe_cover hg ho q Z l
  apply shield (D := Fin (m%q)) (stripe_net hg q) hc
  · simp only [Fintype.card_fin,Fintype.card_prod]
    exact Nat.div_add_mod m q
  rw [Fintype.card_fin]
  apply le_trans _ (block_room hl)
  rw [two_mul,pow_add]
  have hd' : (d:ℝ) ≤ 2^Z.block := by exact_mod_cast hd
  have hh : (#s:ℝ) ≤ (d+1:ℝ)^q := by exact_mod_cast hs
  have ht : (2:ℝ) ≤ 2^Z.block+1 := by linarith [one_le_pow₀ (n := Z.block) (by norm_num : (1:ℝ) ≤ 2)]
  exact mul_le_mul (hh.trans (pow_le_pow_left₀ (by positivity) (by linarith) q))
    ((pow_le_pow_right₀ (by norm_num) (Nat.mod_lt m hq).le).trans
      (pow_le_pow_left₀ (by norm_num) ht q)) (by positivity) (by positivity)

theorem ongoing (H : Tests) (hc : Z.cut ≤ l)
    (x : Cell n) (hm : 0 < x.live.card) (hv : 4*x.live.card ≤ 2^l)
    (hf : F = 0 ∨ Z.g*F = 2^l) (hl : 2*F ≤ x.live.card)
    (hd : 4*Z.b*x.D.card ≤ 2^l)
    (hs : s+Z.fast+Z.polar ≤ t) (hu : u+Z.full+Z.polar ≤ t)
    (hb : l < Z.wide → u+sortFee Z.block+Z.polar ≤ t) :
    ∃ z : Packet n, Build (x.atTimes s u) (stamp t z) ∧ Local Z (2^l) F z := by
  have hv' := hv
  rw [Cell.live,Multiset.card_add] at hv'
  have ha : Mode Z l Z.fast x.D.card := Or.inr ⟨rfl,by simpa using Z.small_volume hd⟩
  obtain ⟨f,hf'⟩ := prepare H.comp ha hc (by omega)
  by_cases hw : Z.wide ≤ l
  · obtain ⟨g,hg'⟩ := prepare H.comp (Or.inl rfl : Mode Z l Z.full x.U.card) hw (by omega)
    exact staggered H.order hc x hm hv hf hl rfl (by unfold Param.full Param.fast; omega) hf' hg' hs hu
  obtain ⟨g,hg'⟩ := columns Z (by unfold Param.cut at hc; omega : Z.block ≤ l)
    (by omega : x.U.card ≤ 2*2^l)
  exact staggered H.order hc x hm hv hf hl rfl (by have h := le_max_left (10*Z.block) (min (Z.block*(Z.block+1)/2-Z.block/4) (584*Z.block/3-2097)); unfold sortFee Param.block Param.fast at *; omega) hf' hg' hs (hb (by omega))

theorem switch_receiver (x : Cell n) (hd : Sliced 1 x.D)
    (hv : x.live.card ≤ 2^k) (hw : 28 ≤ w) (hkw : k ≤ w)
    (hs : s+k ≤ t) (hu : u+(sortFee w+w) ≤ t) :
    ∃ y : Packet n, Ordered y ∧ Build (x.atTimes s u) (stamp t y) := by
  obtain ⟨z,hz,ho⟩ := hd.packet
  rw [Cell.live,Multiset.card_add] at hv
  have hw' : x.U.card ≤ 2^w := le_trans (by omega : x.U.card ≤ 2^k)
    (Nat.pow_le_pow_right (by decide) hkw)
  obtain ⟨v,hv',_⟩ := prepare_eq x.U.toList (m := 2^w) (by simpa using hw')
  rw [Multiset.coe_toList] at hv'
  obtain ⟨S,hS,hD⟩ := sortPower hw
  obtain ⟨a,ha,h⟩ := ordered_output S v u hD (fun _ _ => hS Bool _)
  rw [hv'] at h
  have hw : z.length + a.length ≤ 2^k := by
    have he : x.U.card = a.length := h.size
    rw [← Multiset.coe_card,hz]; omega
  obtain ⟨y,hy,he⟩ := meet ho ha hw hs (u := u+sortFee w) (by omega)
  rw [hz] at he
  exact ⟨y,hy,((Build.refl _).join h).trans he⟩

end
end AKS701.Relay.Band

/-! ## Band: Price -/

/-! One upward price per row, with a local allowance for oversize
downward merges at the end of a row. -/
namespace AKS701.Relay.Band
set_option maxHeartbeats 1600000
variable {Z : Param} {d t i r p m : ℕ}

def bits (Z : Param) (d t i : ℕ) := (lc Z d t i).toNat-2

theorem bit_spec (ha : On Z d t i) :
    Z.x ≤ bits Z d t i ∧ bits Z d t i ≤ Z.x*row d t i ∧ cap Z d t i = 4*2^bits Z d t i := by
  have := active_log ha; have := width ha; have := Z.x_eq
  refine ⟨by unfold bits; omega,by unfold bits; omega,?_⟩
  rw [cap,show 4 = (2:ℕ)^2 by decide,← pow_add]
  congr 1; unfold bits; omega

def price (Z : Param) (p m r : ℕ) :=
  if r < p then Z.mergeCost (Z.x*r)
  else if r = p then sortFee (Z.x*r)+Z.x*r
  else if r ≤ m then sortFee Z.block+Z.polar
  else Z.up

def acc (Z : Param) (p m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => acc Z p m j + (price Z p m (m-j) - Z.up)

def toll (Z : Param) (p m r : ℕ) := acc Z p m (m+1-r)

theorem toll_step (Z : Param) (hp : p ≤ m) (r : ℕ) :
    toll Z p m (r+1) + (price Z p m r - Z.up) = toll Z p m r := by
  by_cases hr : r ≤ m
  · rw [toll,toll,Nat.add_sub_add_right,show m+1-r = m-r+1 by omega,acc,Nat.sub_sub_self hr]
  · rw [price, if_neg (by omega), if_neg (by omega), if_neg hr,toll,toll,
      show m+1-(r+1) = 0 by omega,show m+1-r = 0 by omega]
    simp

theorem merger_le {k l : ℕ} (Z : Param) (h : k ≤ l) : Z.mergeCost k ≤ Z.mergeCost l :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)) _) h

def excess (Z : Param) (p : ℕ) := Z.x*p-Z.down
def boost (Z : Param) (p d t i : ℕ) :=
  if row d t i ≤ p then
    excess Z p * (28*(excess Z p:ℤ) + dial t i + 2*↑(p-row d t i)).toNat
  else 0

theorem up_service (Z : Param) (d t i : ℕ) [P : Plan Z d] (ha : On Z d (t+1) i) :
    toll Z P.p P.m (row d t (i+1)) +
        (price Z P.p P.m (row d (t+1) i)-Z.up) =
      toll Z P.p P.m (row d (t+1) i) ∧
    boost Z P.p d t (i+1) ≤ boost Z P.p d (t+1) i := by
  have := P.initial
  have := P.mid
  rcases row_up ha with he|⟨he,he'⟩
  · refine ⟨he ▸ toll_step Z P.mid _,?_⟩
    rw [boost,boost,he,dial_up]
    by_cases h : row d (t+1) i+1 ≤ P.p
    · rw [if_pos h,if_pos (by omega)]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [if_neg h]; omega
  · rw [he,he',price,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      boost,he,if_neg (by omega)]
    simp

theorem boost_large (Z : Param) (hp : row d t i ≤ p)
    (ha : On Z d t i) (hl : Z.down < bits Z d t i) :
    0 < 28*(excess Z p:ℤ) + dial t i + 2*↑(p-row d t i) ∧
    bits Z d t i ≤ Z.down + excess Z p := by
  have := frame ha
  have := Nat.mul_le_mul_left Z.x hp
  unfold bits at *; unfold excess; omega

theorem down_boost (Z : Param) (p : ℕ) (ha : On Z d (t+1) (i+1)) :
    boost Z p d t i ≤ boost Z p d (t+1) (i+1) ∧
    (row d (t+1) (i+1) ≤ p →
     boost Z p d t i + bits Z d (t+1) (i+1) ≤ Z.down + boost Z p d (t+1) (i+1)) := by
  by_cases hp : row d (t+1) (i+1) ≤ p
  · have he : row d t i ≤ p := by rwa [row_down] at hp
    have hn : boost Z p d t i ≤ boost Z p d (t+1) (i+1) := by
      rw [boost,boost,if_pos hp,if_pos he,dial_down,row_down]
      exact Nat.mul_le_mul_left _ (by omega)
    refine ⟨hn,fun _ => ?_⟩
    by_cases hl : Z.down < bits Z d (t+1) (i+1)
    · obtain ⟨hs,hv⟩ := boost_large Z hp ha hl
      rw [boost,boost,if_pos hp,if_pos he]
      rw [dial_down,row_down] at hs ⊢
      rw [show (28*(excess Z p:ℤ)+(dial t i+1)+2*↑(p-row d t i)).toNat =
           (28*(excess Z p:ℤ)+dial t i+2*↑(p-row d t i)).toNat+1 by omega,Nat.mul_succ]
      omega
    omega
  · rw [row_down] at hp
    rw [boost,if_neg hp,row_down]
    exact ⟨Nat.zero_le _,fun h => (hp h).elim⟩

end AKS701.Relay.Band

/-! ## Band: Clock -/

/-!
Each path crosses the expensive interface only once. Movement after
that interface is by exact mergers. The extra allowance for a large
downward merge is charged only near the bottom of the row.
-/
namespace AKS701.Relay.Band
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {Z : Param} {d t i : ℕ}

def slope (Z : Param) := 2*Z.down+Z.up
def fixed (Z : Param) (p m : ℕ) := Z.init + toll Z p m 2 +
  excess Z p * (28*excess Z p + 2*(p-2)) - (8*Z.down+4*Z.bias)

def clock (Z : Param) (d t i : ℕ) [P : Plan Z d] :=
  Z.init+Z.down*t+Z.bias*(t+2-i)+toll Z P.p P.m (row d t i)+boost Z P.p d t i
def send (Z : Param) (d t i : ℕ) [Plan Z d] := clock Z d t i
def fromTop (Z : Param) (d t i : ℕ) [Plan Z d] :=
  if t = 1 then Z.init else if i = 0 then 0 else clock Z d (t-1) (i-1)
def fromBot (Z : Param) (d t i : ℕ) [Plan Z d] :=
  if t = 1 then 0 else clock Z d (t-1) (i+1)
def budget (Z : Param) (d : ℕ) [P : Plan Z d] := slope Z*d + fixed Z P.p P.m
def Small (Z : Param) (d t i : ℕ) [P : Plan Z d] : Prop := row d t i ≤ P.p

variable [P : Plan Z d]
theorem down_time (h : Step Z d t) (_hs : Splits Z d t i) :
    fromTop Z d (t+1) (i+1) = send Z d t i := by
  have := h.start
  rw [fromTop,if_neg (by omega),if_neg (by omega)]; rfl

theorem up_time (h : Step Z d t) (i : ℕ) : fromBot Z d (t+1) i = send Z d t (i+1) := by
  have := h.start
  rw [fromBot,if_neg (by omega)]; rfl

theorem first_large (Z : Param) (hd : 64 ≤ d) : Z.wide ≤ (lc Z d 1 1).toNat := by
  rw [(start_boundary Z hd).2.2,show (d:ℤ)-1 = ↑(d-1:ℕ) by omega,← Nat.cast_mul]
  have := Z.start_width hd; omega

theorem clock_down (ha : On Z d (t+1) (i+1)) :
    clock Z d t i + Z.down ≤ clock Z d (t+1) (i+1) ∧
    (Small Z d (t+1) (i+1) →
      clock Z d t i + bits Z d (t+1) (i+1) ≤ clock Z d (t+1) (i+1)) := by
  rw [clock,clock,Nat.mul_succ,show t+1+2-(i+1) = t+2-i by omega,row_down]
  have h := down_boost Z P.p ha
  unfold Small; omega

theorem clock_up (ha : On Z d (t+1) i) :
    clock Z d t (i+1)+Z.up ≤ clock Z d (t+1) i ∧
    clock Z d t (i+1)+price Z P.p P.m (row d (t+1) i) ≤ clock Z d (t+1) i := by
  have hi : i ≤ t+1 := by have := ha.2.1; unfold bot phase at *; omega
  have hb : t+1+2-i = t+2-(i+1)+2 := by omega
  have hs := up_service Z d t i ha
  rw [clock,clock,hb,Nat.mul_succ,mul_add Z.bias]
  have := (show Z.up = Z.down+2*Z.bias from rfl)
  omega

theorem first_high (Z : Param) (d : ℕ) [P : Plan Z d] : P.m < row d 1 1 := by
  have := P.initial
  unfold row climb; omega

theorem times (h : Window Z d t) (ha : On Z d t i) :
    fromTop Z d t i + Z.down ≤ clock Z d t i ∧
    fromBot Z d t i + Z.up ≤ clock Z d t i ∧
    (t = 1 → fromTop Z d t i + Z.up ≤ clock Z d t i) ∧
    (Small Z d t i → fromTop Z d t i + bits Z d t i ≤ clock Z d t i) ∧
    fromBot Z d t i + price Z P.p P.m (row d t i) ≤ clock Z d t i := by
  have ht := h.start
  by_cases h1 : t = 1
  · subst t
    obtain rfl : i = 1 := by have := start_boundary Z h.large; unfold On at ha; omega
    have hh := first_high Z d
    have := P.mid
    rw [price,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp only [fromTop,fromBot,if_true,clock,mul_one,Param.up,Small,show 1+2-1 = (2:ℕ) by decide]
    omega
  cases t with
  | zero => omega
  | succ t =>
    rw [fromTop,if_neg h1,fromBot,if_neg h1,Nat.add_sub_cancel]
    obtain ⟨hu,he⟩ := clock_up ha
    suffices ((if i = 0 then 0 else clock Z d t (i-1))+Z.down ≤ clock Z d (t+1) i) ∧
        (Small Z d (t+1) i →
         (if i = 0 then 0 else clock Z d t (i-1)) + bits Z d (t+1) i ≤ clock Z d (t+1) i)
      from ⟨this.1,hu,fun h => (h1 h).elim,this.2,he⟩
    cases i with
    | zero =>
      rw [if_pos rfl,clock,Nat.mul_succ]
      refine ⟨by omega,fun hp => ?_⟩
      by_cases hl : Z.down < bits Z d (t+1) 0
      · obtain ⟨hh₁,hh₂⟩ := boost_large Z hp ha hl
        unfold Small at hp
        rw [boost,if_pos hp]
        have hb := Nat.le_mul_of_pos_right (excess Z P.p) (by omega : 0 < (28*(excess Z P.p:ℤ)+dial (t+1) 0+2*↑(P.p-row d (t+1) 0)).toNat)
        omega
      omega
    | succ i =>
      rw [if_neg (by omega),Nat.add_sub_cancel]
      exact clock_down ha

theorem turn_budget (h : Step Z d t) (ha : On Z d t i) (_ : Turns t i) :
    fromTop Z d t i ≤ send Z d t i ∧ fromBot Z d t i ≤ send Z d t i := by
  obtain ⟨hs,hu,_⟩ := times h.toWindow ha
  unfold send; omega

theorem finish_time (hd : 64 ≤ d) (ha : On Z d (finish d) i) :
    clock Z d (finish d) i ≤ budget Z d := by
  obtain ⟨hl,hb,he⟩ := stop_boundary Z hd
  obtain rfl : i = last d := by unfold On at ha; omega
  have hr : row d (finish d) (last d) = 2 := by unfold row climb last finish; omega
  have hi : dial (finish d) (last d) = 0 := by unfold dial last finish; omega
  have hd₁ : Z.down*finish d+8*Z.down = 3*(Z.down*d) := by
    rw [mul_comm 8,← mul_add,show finish d+8 = 3*d by unfold finish; omega]; ring
  have hd₂ : Z.bias*(finish d+2-last d)+4*Z.bias = 2*(Z.bias*d) := by
    rw [mul_comm 4,← mul_add,show finish d+2-last d+4 = 2*d by unfold finish last; omega]; ring
  have hs : slope Z*d = 3*(Z.down*d)+2*(Z.bias*d) := by
    rw [slope,Param.up]; ring
  rw [clock,boost,hr,if_pos (le_trans (by decide : 2 ≤ 3) P.stop),hi,add_zero,budget,hs,fixed]
  rw [show (28*(excess Z P.p:ℤ)+2*↑(P.p-2)).toNat = 28*excess Z P.p+2*(P.p-2) by omega]
  omega

end AKS701.Relay.Band

/-! ## Band: Receiver -/

/-! Actual local operations for each of the three size intervals. -/
namespace AKS701.Relay.Band
open Circuit
noncomputable section
set_option maxHeartbeats 1400000
variable {Z : Param} {d t i n F : ℕ}

def Grouped (Z : Param) (d t i : ℕ) [P : Plan Z d] (M : Data n) : Prop :=
  row d t i < P.p → Runs Z (bits Z d t i) M

variable [P : Plan Z d]

theorem exact_band (h : Window Z d t) (ha : On Z d t i) (x : Cell n)
    (hv : 4*x.live.card ≤ cap Z d t i) (hc : Small Z d t i)
    (hd : Sliced 1 x.D) (hr : Grouped Z d t i x.U) :
    ∃ y : Packet n, Ordered y ∧ Build (x.atTimes (fromTop Z d t i) (fromBot Z d t i))
        (stamp (clock Z d t i) y) := by
  obtain ⟨_,_,_,he,hb⟩ := times h ha
  obtain ⟨hx,hh,hw⟩ := bit_spec ha
  have hvol : x.live.card ≤ 2^bits Z d t i := by rw [hw] at hv; omega
  by_cases hcheap : row d t i < P.p
  · rw [price,if_pos hcheap] at hb
    exact merge_receiver x hd (hr hcheap) hvol (he hc)
      ((Nat.add_le_add_left (merger_le Z hh) _).trans hb)
  · rw [price,if_neg hcheap,if_pos (by unfold Small at hc; omega)] at hb
    have : 28 ≤ Z.x := by have := Z.y_min; unfold Param.x; omega
    exact switch_receiver x hd hvol (by omega) hh (he hc) hb

theorem receive (H : Tests) (h : Window Z d t) (ha : On Z d t i) (x : Cell n)
    (hv : 4*x.live.card ≤ cap Z d t i) (ht : 0 < x.live.card)
    (hd : Small Z d t i → Sliced 1 x.D) (hr : Grouped Z d t i x.U) (hw : t ≠ 1 → 4*Z.b*x.D.card ≤ cap Z d t i)
    (hf : F = 0 ∨ Z.g*F = cap Z d t i) (hl : 2*F ≤ x.live.card) :
    ∃ y : Packet n, Build (x.atTimes (fromTop Z d t i) (fromBot Z d t i))
      (stamp (send Z d t i) y) ∧ Local Z (cap Z d t i) F y ∧ (Small Z d t i → Ordered y) := by
  obtain ⟨hs,hu,h₁,_,hb⟩ := times h ha
  have hm := ht
  let L := (lc Z d t i).toNat
  have hfit := Z.up_fit
  by_cases hc : Small Z d t i
  · obtain ⟨y,ho,hbuild⟩ := exact_band h ha x hv hc (hd hc) hr
    have hl' : x.live.card = y.length := by simpa [Cell.live] using hbuild.two_size
    exact ⟨y,hbuild,ordered_local ho hf (hl.trans_eq hl'),fun _ => ho⟩
  have hh : Z.cut ≤ L := threshold ha (lt_of_not_ge hc) P.fast
  suffices ∃ y : Packet n, Build (x.atTimes (fromTop Z d t i) (fromBot Z d t i))
      (stamp (clock Z d t i) y) ∧ Local Z (cap Z d t i) F y by
    obtain ⟨y,hbuild,hlocal⟩ := this
    exact ⟨y,hbuild,hlocal,fun h => (hc h).elim⟩
  by_cases hfirst : t = 1
  · have hlarge : Z.wide ≤ L := by
      subst t
      obtain rfl : i = 1 := by have := start_boundary Z h.large; unfold On at ha; omega
      exact first_large Z h.large
    have := h₁ hfirst
    exact starter H hlarge x hm hv hf hl (by omega) (by omega)
  exact ongoing H hh x hm hv hf hl (hw hfirst) (by unfold Param.down at hs; omega)
    (by omega) (fun hlt => by
      have hm' : row d t i ≤ P.m := le_of_not_gt fun hs' => hlt.not_ge (threshold ha hs' P.full)
      unfold Small at hc
      rw [price,if_neg (by omega),if_neg (by omega),if_pos hm'] at hb
      rw [add_assoc]; exact hb)

theorem splitter (H : Tests) (h : Window Z d t) (ha : On Z d t i) (x : Cell n)
    (hv : 4*x.live.card ≤ cap Z d t i) (ht : 0 < x.live.card)
    (hd : Small Z d t i → Sliced 1 x.D) (hr : Grouped Z d t i x.U)
    (hw : t ≠ 1 → 4*Z.b*x.D.card ≤ cap Z d t i) (l : Fin Z.b → ℕ)
    (hs : fringe Z d t i+(∑ j, l j)+fringe Z d t i = x.live.card) :
    ∃ v : Out Z n, Build (x.atTimes (fromTop Z d t i) (fromBot Z d t i))
      (stamp (send Z d t i) v.all) ∧ CutOutput v Z (cap Z d t i) (fringe Z d t i) l (Small Z d t i) := by
  obtain ⟨y,hb,hc,ho⟩ := receive H h ha x hv ht hd hr hw (fringe_spec ha) (by omega)
  have hl : x.live.card = y.length := by simpa [Cell.live] using hb.two_size
  obtain ⟨v,he,hv'⟩ := readout hc ho l (hs.trans hl)
  exact ⟨v,by rw [he]; exact hb,hv'⟩
end
end AKS701.Relay.Band
