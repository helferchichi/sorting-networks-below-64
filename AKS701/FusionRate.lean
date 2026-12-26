import AKS701.FusionLayers

/-!
# The two-potential coefficient

One compression bit costs log(2)/(-log θ), one ordering bit costs
log(2)/(-log φ). Use h = t², charge t extra bits for the sparse loss
and round each entire height just once. The clock then costs at most
C·x + 21t + 1470 per radix level. For every ε > 0 we give a pointwise
cutoff, rather than inferring existence from a limsup inequality.
-/
namespace AKS701.Fused
open Stream Law Real SortingDepth Filter Finset
open AKS701.Grouped (a b cost comp_iff ord_iff comp_price ord_price)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 72000

def coefficient := 421/100*a+6*b

private theorem interval {x t l u : ℝ} (n : ℕ) (hx : 0 ≤ x) (hx' : x < 1)
    (he : log ((1+x)/(1-x)) = t)
    (hs : l < 2*(∑ i ∈ range n, x^(2*i+1) / (2*i+1)))
    (hu : 2*((∑ i ∈ range n, x^(2*i+1) / (2*i+1)) + x^(2*n+1)/(1-x^2)) < u) :
    l < t ∧ t < u := by
  have h₁ := sum_range_le_log_div hx hx' n
  have h₂ := log_div_le_sum_range_add hx hx' n
  rw [he] at h₁ h₂
  constructor <;> linarith only [h₁,h₂,hs,hu]

private theorem log_two :
    693147180559945309417232/1000000000000000000000000 < log 2 ∧
    log 2 < 693147180559945309417233/1000000000000000000000000 := by
  apply interval (x := 1/3) 29 (by norm_num) (by norm_num)
  · norm_num <;> rfl
  · norm_num [sum_range_succ]
  · norm_num [sum_range_succ]

private theorem log_comp :
    67850666908174441059232/1000000000000000000000000 < -log θ₀ ∧
    -log θ₀ < 67850666908174441059233/1000000000000000000000000 := by
  apply interval (x := 41/1209) 10 (by norm_num) (by norm_num)
  · rw [← log_inv]; norm_num [θ₀]
  · norm_num [sum_range_succ]
  · norm_num [sum_range_succ]

private theorem log_ord :
    188138442115519449566681/1000000000000000000000000 < -log φ₀ ∧
    -log φ₀ < 188138442115519449566682/1000000000000000000000000 := by
  apply interval (x := 343/3657) 14 (by norm_num) (by norm_num)
  · rw [← log_inv]; norm_num [φ₀]
  · norm_num [sum_range_succ]
  · norm_num [sum_range_succ]

/-- The last displayed decimal 65.113855058696 is slightly *below*
the analytic expression. It must not be rounded down for an upper bound. -/
theorem coefficient_interval :
    651138550586960003/10000000000000000 < coefficient ∧
    coefficient < 651138550586960004/10000000000000000 := by
  have ha : 1021577549853731879428/100000000000000000000 < a ∧
      a < 1021577549853731879429/100000000000000000000 := by
    have hp : 0 < -log θ₀ := by linarith [log_comp.1]
    rw [a,cost,lt_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith only [log_two.1,log_two.2,log_comp.1,log_comp.2]
  have hb : 368424003497564803106/100000000000000000000 < b ∧
      b < 368424003497564803107/100000000000000000000 := by
    have hp : 0 < -log φ₀ := by linarith [log_ord.1]
    rw [b,cost,lt_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith only [log_two.1,log_two.2,log_ord.1,log_ord.2]
  unfold coefficient
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem improvement :
    684236915828/1000000000000 < Grouped.previous - coefficient ∧
    Grouped.previous - coefficient < 684236915829/1000000000000 ∧
    Grouped.coefficient - coefficient = 11/900*a := by
  refine ⟨?_,?_,?_⟩
  · linarith only [Grouped.gains.1,coefficient_interval.2]
  · linarith only [Grouped.gains.2.1,coefficient_interval.1]
  · unfold Grouped.coefficient coefficient; ring

theorem short_lower (h : ℕ) : a*(221/25*h+15) ≤ a*(shortBits h:ℝ) := by
  have hh : (221:ℝ)*h+375 ≤ 25*shortBits h := by exact_mod_cast (short_spec h).1
  apply mul_le_mul_of_nonneg_left (by linarith only [hh]) (by linarith [comp_price.1])

theorem short_upper (h : ℕ) : a*(shortBits h:ℝ) ≤ a*(221/25*h+524/25) := by
  have hh : (25:ℝ)*shortBits h ≤ 221*h+524 := by exact_mod_cast (short_spec h).2
  apply mul_le_mul_of_nonneg_left (by linarith only [hh]) (by linarith [comp_price.1])

/-- The three required decay tests already force this much in the
specified clock. This concerns the charged price, never the actual
depth of the witness or the minimum over all sorting networks. -/
theorem strict_price (Q : Param) : coefficient < Stream.slope Q := by
  have hs : 1 ≤ √(3*((Q.h:ℝ)+5)) := Real.le_sqrt_of_sq_le
    (by linarith [Nat.cast_nonneg (α := ℝ) Q.h])
  have hθ : 0 ≤ θ₀^Q.fast := pow_nonneg (by norm_num [θ₀]) _
  have hf := (comp_iff Q.fast (shortBits Q.h)).mpr
    ((le_mul_of_one_le_right hθ hs).trans Q.card.short_ok)
  have hu := (comp_iff Q.full (16*Q.h+20)).mpr Q.card.full_ok
  have hp := (ord_iff Q.polar (16*Q.h+18)).mpr Q.card.order_ok
  push_cast at hf hu hp
  have hd : 2*(Q.fast:ℝ)+Q.full+3*Q.polar ≤ Q.slope := by
    exact_mod_cast (show 2*Q.fast+Q.full+3*Q.polar ≤ Q.slope by
      have := Q.up_fit
      unfold Param.slope Param.down
      omega)
  have he : (Q.x:ℝ)+4 = 8*Q.h := by
    exact_mod_cast (show Q.x+4 = 8*Q.h by
      have := Q.base
      unfold Param.x Param.y Param.z
      omega)
  have hm := congrArg (coefficient * ·) he
  have hx : (0:ℝ) < Q.x := by exact_mod_cast Q.x_pos
  rw [Stream.slope,lt_div_iff₀ hx]
  unfold coefficient at hm ⊢
  linarith only [short_lower Q.h,hf,hu,hp,hd,hm,comp_price.1,ord_price.1]

theorem clip {l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) (j i k : ℕ)
    (hi : (i:ℝ) ≤ l*j) (hk : u*j ≤ k) :
    i ≤ ⌈x*j⌉₊ ∧ ⌈x*j⌉₊ ≤ k := by
  have hj : (0:ℝ) ≤ j := by positivity
  have hi' := (hi.trans (mul_le_mul_of_nonneg_right hl hj)).trans (Nat.le_ceil _)
  exact ⟨by exact_mod_cast hi',Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_right hu hj).trans hk)⟩

def f (t : ℕ) := ⌈a*((shortBits (t^2)+t:ℕ):ℝ)⌉₊
def u (t : ℕ) := ⌈a*((16*t^2+20:ℕ):ℝ)⌉₊
def p (t : ℕ) := ⌈b*((16*t^2+18:ℕ):ℝ)⌉₊

private theorem prices_fit (t : ℕ) (ht : 64 ≤ t) : Box (t^2) (f t) (u t) (p t) := by
  have ht' : (64:ℝ) ≤ t := by exact_mod_cast ht
  have hsq : 64*(t:ℝ) ≤ (t:ℝ)^2 := by nlinarith
  have ha : 163/16 ≤ a := by linarith [comp_price.1]
  have ha' : a ≤ 41/4 := by linarith [comp_price.2]
  have hb : 29/8 ≤ b := by linarith [ord_price.1]
  have hb' : b ≤ 59/16 := by linarith [ord_price.2]
  have hmin : (221:ℝ)*(t:ℝ)^2+375 ≤ 25*shortBits (t^2) := by
    exact_mod_cast (short_spec (t^2)).1
  have hmax : (25:ℝ)*shortBits (t^2) ≤ 221*(t:ℝ)^2+524 := by
    exact_mod_cast (short_spec (t^2)).2
  have hf := clip ha ha' (shortBits (t^2)+t) (90*t^2) (93*t^2+196)
    (by push_cast; linarith) (by push_cast; linarith)
  have hu := clip ha ha' (16*t^2+20) (163*t^2) (165*t^2+207)
    (by push_cast; linarith) (by push_cast; linarith)
  have hp := clip hb hb' (16*t^2+18) (58*t^2) (59*t^2+67)
    (by push_cast; linarith) (by push_cast; linarith)
  exact ⟨hf.1,hf.2,hu.1,hu.2,hp.1,hp.2⟩

private theorem room_for_sqrt (t : ℕ) (ht : 64 ≤ t) :
    √(3*((↑(t^2:ℕ):ℝ)+5)) ≤ 2^t := by
  have h : 3*(t^2+5) ≤ (2^t)^2 := by
    induction t,ht using Nat.le_induction with
    | base => decide
    | succ t h ih => rw [pow_succ (2:ℕ) t]; nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity)]
  exact_mod_cast h

/-- The real logarithms just select three integers. The resulting
card again carries proofs of the new three decay inequalities. -/
def precise (t : ℕ) (ht : 64 ≤ t) : Param where
  h := t^2
  base := by nlinarith
  card := {
    fast := f t
    full := u t
    polar := p t
    box := prices_fit t ht
    short_ok := by
      have h := (comp_iff (f t) (shortBits (t^2)+t)).mp (Nat.le_ceil _)
      apply (mul_le_mul h (room_for_sqrt t ht) (sqrt_nonneg _) (dy_pos _).le).trans
      rw [dy_add,mul_assoc,mul_comm (dy t),dy_cancel,mul_one]
    full_ok := (comp_iff (u t) (16*t^2+20)).mp (Nat.le_ceil _)
    order_ok := (ord_iff (p t) (16*t^2+18)).mp (Nat.le_ceil _) }

theorem radix (t : ℕ) (ht : 64 ≤ t) : ((precise t ht).x:ℝ)+4 = 8*(t:ℝ)^2 := by
  have h : (precise t ht).x+4 = 8*t^2 := by
    change 2*(4*t^2-2)+4 = 8*t^2
    have : 2 ≤ t^2 := by nlinarith
    omega
  exact_mod_cast h

theorem level_price (t : ℕ) (ht : 64 ≤ t) :
    ((precise t ht).slope:ℝ) ≤ coefficient*(precise t ht).x+21*t+1470 := by
  let Q := precise t ht
  have ha : 0 ≤ a := by linarith [comp_price.1]
  have hb : 0 ≤ b := by linarith [ord_price.1]
  have hf : (Q.fast:ℝ) ≤ a*((shortBits (t^2)+t:ℕ):ℝ)+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hu : (Q.full:ℝ) ≤ a*((16*t^2+20:ℕ):ℝ)+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hp : (Q.polar:ℝ) ≤ b*((16*t^2+18:ℕ):ℝ)+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  push_cast at hf hu hp
  have hq : (Q.slope:ℝ) ≤ 2*Q.fast+Q.full+3*Q.polar+366 := by
    exact_mod_cast (show Q.slope ≤ 2*Q.fast+Q.full+3*Q.polar+366 by
      have := Q.sizes
      have := Q.tax_le
      unfold Param.slope Param.down
      omega)
  have he : coefficient*((Q.x:ℝ)+4) = coefficient*(8*(t:ℝ)^2) :=
    congrArg (coefficient * ·) (radix t ht)
  have had : 2*a*(t:ℝ) ≤ 21*t := mul_le_mul_of_nonneg_right
    (by linarith [comp_price.2] : 2*a ≤ 21) (by positivity)
  have hshort := short_upper (t^2)
  push_cast at hshort
  change (Q.slope:ℝ) ≤ coefficient*Q.x+21*t+1470
  unfold coefficient at he ⊢
  linarith only [hf,hu,hp,hq,he,had,hshort,comp_price.2,ord_price.2]

theorem approach (t : ℕ) (ht : 64 ≤ t) :
    Stream.slope (precise t ht) ≤ coefficient+6/t := by
  let Q := precise t ht
  have ht' : (64:ℝ) ≤ t := by exact_mod_cast ht
  have hx : (0:ℝ) < Q.x := by exact_mod_cast Q.x_pos
  have he : (Q.x:ℝ)+4 = 8*(t:ℝ)^2 := radix t ht
  have hsmall : 21*(t:ℝ)+1470 ≤ 6/t*Q.x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : (0:ℝ) < t)]
    nlinarith
  change (Q.slope:ℝ)/Q.x ≤ _
  rw [div_le_iff₀ hx,add_mul]
  have hq : (Q.slope:ℝ) ≤ coefficient*Q.x+21*t+1470 := level_price t ht
  linarith only [hq,hsmall]

def pick (ε : ℝ) := precise (⌈12/ε⌉₊+64) (by omega)
def logCut (ε : ℝ) :=
  max (63*((pick ε).x:ℝ)+1) (2*Stream.offset (pick ε)/ε)

theorem pick_price (ε : ℝ) (hε : 0 < ε) :
    Stream.slope (pick ε) ≤ coefficient+ε/2 := by
  have hdiv : 6/((↑(⌈12/ε⌉₊+64:ℕ)):ℝ) ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    have hh := (div_le_iff₀ hε).mp (Nat.le_ceil (12/ε))
    push_cast
    linarith
  exact (approach _ (by omega : 64 ≤ ⌈12/ε⌉₊+64)).trans (by gcongr)

/-- Exact infimum of the schedule prices A/x defined in Stream.Bound.
No lower bound on the sorting problem is asserted. -/
theorem price_infimum : IsGLB (Set.range Stream.slope) coefficient := by
  constructor
  · rintro _ ⟨Q,rfl⟩
    exact (strict_price Q).le
  · intro c hc
    by_contra! h
    have hh : c ≤ Stream.slope (pick (c-coefficient)) := hc ⟨_,rfl⟩
    linarith only [h,hh,pick_price (c-coefficient) (sub_pos.mpr h)]

def overhead (ε : ℝ) := max (Stream.offset (pick ε)) (196*(63*((pick ε).x : ℝ)))

/-- Each fixed positive slack, however small, gives a single constant
overhead for all positive widths. The schedule depends on ε, not on n. -/
theorem affine_above (ε : ℝ) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    Achieved n ((coefficient+ε)*Real.logb 2 n+overhead ε) := by
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  rcases lt_or_ge (63*((pick ε).x:ℝ)) (Real.logb 2 n) with h|h
  · apply (Stream.at_log (pick ε) h).weaken
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((pick_price ε hε).trans (by linarith)) hL) (le_max_left _ _)
  · apply (achieved_584 n hn).weaken
    have hc : 0 ≤ coefficient+ε := by linarith [coefficient_interval.1]
    have he : 196*(63*((pick ε).x:ℝ)) ≤ overhead ε := le_max_right _ _
    linarith only [h,hL,he,mul_nonneg hc hL]

def cert_above (ε : ℝ) (hε : 0 < ε) :
    UpperBoundCertificate (coefficient+ε) (overhead ε) where
  threshold := 1
  network _ hn := affine_above ε hε hn

theorem limsup_bound :
    limsup (fun n : ℕ => (minimum n:ℝ) / Real.logb 2 n) atTop ≤ coefficient :=
  le_of_forall_pos_le_add fun ε hε => (cert_above ε hε).limsup_bound

theorem epsilon_bound (ε : ℝ) (hε : 0 < ε) {n : ℕ} (hn : logCut ε ≤ Real.logb 2 n) :
    Achieved n ((coefficient+ε)*Real.logb 2 n) := by
  have hs := pick_price ε hε
  obtain ⟨hl,hr⟩ := max_le_iff.mp hn
  apply (Stream.at_log (pick ε) (n := n) (by linarith)).weaken
  have := (div_le_iff₀ hε).mp hr
  linarith [mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ Real.logb 2 n)]

theorem eventual_networks (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Achieved n ((coefficient+ε)*Real.logb 2 n) := by
  have h : Tendsto (fun n : ℕ => Real.logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (logCut ε))] with n hn
  exact epsilon_bound ε hε hn

theorem eventual (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (minimum n:ℝ) ≤ (coefficient+ε)*Real.logb 2 n := by
  filter_upwards [eventual_networks ε hε] with n hn
  exact hn.minimum

end
end AKS701.Fused
