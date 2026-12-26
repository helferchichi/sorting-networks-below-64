import AKS701.FineRate

/-!
# A limit on what height rounding can do

This is ONLY a lower bound on the cost formula used to certify a depth
upper bound. No lower bound on networks or on their actual depths is
involved. The square-root loss in the short test forces a
logarithmic surcharge. The exact-sort tariff makes the intercept linear
in the log radix. Their tradeoff persists even if h depends on the width.
-/
namespace AKS701.Refined.Envelope
open Loom Law Real SortingDepth
open AKS701.Grouped (a b cost comp_iff ord_iff comp_price ord_price)
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def scale (L : ℝ) := √(L*(1+Real.logb 2 (1+L)/128))
def price (Q : Param) (L : ℝ) := Loom.slope Q*L+Loom.offset Q
/-- Give away the full rounding allowance. Unlike price, this
relaxation is NOT asserted to be an achievable depth upper bound. -/
def relaxed (Q : Param) (L : ℝ) := Loom.slope Q*L+Q.fixed

theorem relaxed_le_price (Q : Param) (L : ℝ) : relaxed Q L ≤ price Q L := by
  unfold relaxed price Loom.offset
  exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))

/-- Compare even to the whole-level charge, without the affine padding.
The left-hand side is a lower estimate on that charge, NOT on depth. -/
theorem relaxed_le_power (Q : Param) (L : ℝ) (d : ℕ) (hd : L ≤ (Q.x:ℝ)*d) :
    relaxed Q L ≤ (Q.slope:ℝ)*d+Q.fixed := by
  have hx : (0:ℝ) < Q.x := by exact_mod_cast Q.x_pos
  unfold relaxed Loom.slope
  apply add_le_add _ le_rfl
  rw [div_mul_eq_mul_div,div_le_iff₀ hx]
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) Q.slope)]

private theorem ramp_floor (x m : ℕ) (hp : 259*x ≤ 16*m) : 2435*x ≤ 16*ramp x m 17 := by
  have hm : 16*x ≤ m := by omega
  have he (k : ℕ) (hk : k ≤ 16) : 2*ramp x m k = k*(k+1)*x := by
    induction k with
    | zero => simp [ramp]
    | succ k ih =>
      rw [ramp,min_eq_right ((Nat.mul_le_mul_right x hk).trans hm)]
      nlinarith only [ih (by omega)]
  have := he 16 le_rfl
  rw [show 17 = 16+1 by decide,ramp]
  omega

open Loom.Param in
theorem fixed_floor (Q : Param) : 41000*Q.x ≤ Q.fixed := by
  have h₀ := Q.base
  have hc := Q.limits
  have hu := Q.up_bounds
  have hd := Q.down_bounds
  have hm : 1155 ≤ Q.mild := by
    apply Nat.le_of_mul_le_mul_right _ Q.jump_pos
    have := Q.mild_time
    unfold Loom.Param.block jump x y z at *
    omega
  have hp : 259*Q.jump ≤ 16*(Q.pivot-Q.tailLog) := by
    unfold pivot cut jump tailLog Loom.Param.block x y z
    omega
  have hr := ramp_floor Q.jump (Q.pivot-Q.tailLog) hp
  have he := Nat.mul_le_mul_left (Q.steep-17*197) (by omega : 16*Q.jump ≤ Q.pivot-Q.tailLog)
  rw [show (Q.steep-17*197)*(16*Q.jump) = 16*((Q.steep-17*197)*Q.jump) by ring,
    Nat.sub_mul] at he
  have he' := Q.steep_time
  have hw := Nat.mul_le_mul_right ((Q.peak-Q.tailLog)-(Q.pivot-Q.tailLog)) hm
  have hb : Q.up = Q.down+2*Q.bias := rfl
  rw [fixed,fee,exactFee]
  unfold peak pivot wide cut jump tailLog Loom.Param.block init x y z at *
  omega

theorem intercept_floor (Q : Param) : 41000*(Q.x:ℝ) ≤ Loom.offset Q := by
  unfold Loom.offset
  exact_mod_cast (fixed_floor Q).trans (Nat.le_add_right Q.fixed Q.slope)

theorem affine_price (Q : Param) {n : ℕ} (hn : 1 ≤ n) :
    Achieved n (price Q (Real.logb 2 n)) := by
  rcases lt_or_ge (63*(Q.x:ℝ)) (Real.logb 2 n) with h|h
  · exact Loom.at_log Q h
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hs : 0 ≤ Loom.slope Q := by unfold Loom.slope; positivity
  apply (achieved_584 n hn).weaken
  unfold price
  linarith only [h,hL,intercept_floor Q,mul_nonneg hs hL]

private theorem fast_floor (Q : Param) :
    a*(2*(shortBits Q.h:ℝ)+Real.logb 2 (3*((Q.h:ℝ)+5))) ≤ 2*Q.fast := by
  have hθ : 0 < θ₀ := by norm_num [θ₀]
  have ht : 0 < -Real.log θ₀ := neg_pos.mpr (Real.log_neg hθ (by norm_num [θ₀]))
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := Real.log_le_log (by positivity) Q.card.short_ok
  rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt (by positivity),
    Real.log_pow,dy,Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_pow] at he
  rw [a,cost,div_mul_eq_mul_div,div_le_iff₀ ht,mul_add,Real.logb,mul_div_cancel₀ _ hb.ne',
    Param.fast]
  linarith only [he]

theorem log_upper (L : ℝ) (hL : 0 ≤ L) : Real.logb 2 (1+L) ≤ 2*L := by
  rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1+L by linarith)
  have hb : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [hl,mul_le_mul_of_nonneg_right hb hL]

/-- A single lower charge also valid in any of the other three
branches. This uses their actual constants, not just the exponent
of the eventual fourth branch. -/
private theorem short_log (Q : Param) :
    a*(940/107*Q.h+67/5)+102/25*Real.logb 2 Q.x ≤ a*(shortBits Q.h:ℝ) := by
  let v := Real.logb 2 Q.x
  have hx : (1:ℝ) ≤ Q.x := by exact_mod_cast Q.x_pos
  have hv : 0 ≤ v := Real.logb_nonneg (by norm_num) hx
  have hh : (8:ℝ) ≤ Q.h := by exact_mod_cast Q.base
  have hr : (Q.x:ℝ)+4 = 8*Q.h := by
    exact_mod_cast (show Q.x+4 = 8*Q.h by
      have := Q.base; unfold Param.x Param.y Param.z; omega)
  have hL (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (hu : (Q.x:ℝ) ≤ (2:ℝ)^k*(1+t)) :
      v ≤ k+2*t := by
    have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith) hu
    rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow] at he
    norm_num at he
    exact he.trans (by linarith only [log_upper t ht])
  have h₁ : v ≤ Q.h/4+4 := by
    have hm := hL 6 ((Q.h:ℝ)/8-1) (by linarith) (by linarith)
    push_cast at hm; linarith
  have h₂ : v ≤ Q.h/8+7 := by
    have hm := hL 7 ((Q.h:ℝ)/16) (by positivity) (by linarith)
    push_cast at hm; linarith
  have h₃ : v ≤ entropyBits Q.h := by
    have hb : (8:ℝ)*Q.h+1 ≤ (2:ℝ)^(entropyBits Q.h) := by
      exact_mod_cast (show 8*Q.h+1 ≤ 2^entropyBits Q.h from Nat.le_pow_clog (by decide) _)
    have ht := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by linarith : (0:ℝ)<Q.x) ((show (Q.x:ℝ) ≤ 8*Q.h+1 by linarith).trans hb)
    rw [Real.logb_pow] at ht
    simpa using ht
  have hk : 84/107*Q.h+2/5*v-8/5 ≤ (liftBits Q.h:ℝ) := by
    unfold liftBits priorBits
    rw [Nat.cast_min,Nat.cast_min,Nat.cast_min]
    refine le_min (le_min (le_min ?_ ?_) ?_) ?_
    · have ht : (8:ℝ)*Q.h ≤ 9*(((8*Q.h+8)/9:ℕ):ℝ) := by
        exact_mod_cast (show 8*Q.h ≤ 9*((8*Q.h+8)/9) by omega)
      linarith only [h₁,ht,hh]
    · have ht : (21:ℝ)*Q.h+125 ≤ 25*(((21*Q.h+24)/25+5:ℕ):ℝ) := by
        exact_mod_cast (show 21*Q.h+125 ≤ 25*((21*Q.h+24)/25+5) by omega)
      linarith only [h₂,ht,hh]
    · have ht : (88:ℝ)*Q.h+45*entropyBits Q.h+1120 ≤ 112*childBits Q.h := by
        exact_mod_cast (show 88*Q.h+45*entropyBits Q.h+1120 ≤ 112*childBits Q.h by
          unfold childBits; omega)
      linarith only [h₃,ht,hv,hh]
    · have ht : (84:ℝ)*Q.h+43*entropyBits Q.h+2140 ≤ 107*fineBits Q.h := by
        exact_mod_cast (show 84*Q.h+43*entropyBits Q.h+2140 ≤ 107*fineBits Q.h by
          unfold fineBits; omega)
      linarith only [h₃,ht,hv]
  have hb : 940/107*Q.h+67/5+2/5*v ≤ (shortBits Q.h:ℝ) := by
    unfold shortBits; push_cast; linarith only [hk]
  have ha : 51/5 ≤ a := by linarith only [comp_price.1]
  change _ + 102/25*v ≤ _
  linarith only [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ a),
    mul_le_mul_of_nonneg_right ha hv]

theorem level_floor (Q : Param) :
    coefficient*Q.x+1156+459/25*Real.logb 2 Q.x ≤ (Q.slope:ℝ) := by
  let R : ℝ := 3*((Q.h:ℝ)+5)
  have hR : 0 < R := by unfold R; positivity
  have hx : (1:ℝ) ≤ Q.x := by exact_mod_cast Q.x_pos
  have hlog : 0 ≤ Real.logb 2 Q.x := Real.logb_nonneg (by norm_num) hx
  have hr : (Q.x:ℝ)+4 = 8*Q.h := by
    exact_mod_cast (show Q.x+4 = 8*Q.h by
      have := Q.base; unfold Param.x Param.y Param.z; omega)
  have hl : Real.logb 2 Q.x ≤ 2+Real.logb 2 R := by
    have hh : (Q.x:ℝ) ≤ (2:ℝ)^2*R := by
      unfold R; linarith [Nat.cast_nonneg (α := ℝ) Q.h]
    have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith) hh
    rw [Real.logb_mul (by norm_num) hR.ne',Real.logb_pow] at he
    norm_num at he
    exact he
  have ha : 51/5 ≤ a := by linarith [comp_price.1]
  have hf : a*(2*(shortBits Q.h:ℝ)+Real.logb 2 R) ≤ 2*Q.fast := fast_floor Q
  have hu := (comp_iff Q.full (16*Q.h+20)).mpr Q.card.full_ok
  have hp := (ord_iff Q.polar (16*Q.h+18)).mpr Q.card.order_ok
  push_cast at hu hp
  have hd : 2*(Q.fast:ℝ)+Q.full+3*Q.polar+240 ≤ Q.slope := by
    exact_mod_cast (show 2*Q.fast+Q.full+3*Q.polar+240 ≤ Q.slope by
      have := Q.up_fit
      have := Q.steep_range
      have := Q.tax_floor
      unfold Param.slope Param.down
      omega)
  have he := congrArg (coefficient * ·) hr
  unfold coefficient at he ⊢
  linarith only [short_log Q,hf,hu,hp,hd,he,comp_price.1,ord_price.1,
    mul_le_mul_of_nonneg_right ha hlog,
    mul_le_mul_of_nonneg_left hl (by linarith only [ha] : 0 ≤ a)]

private theorem log_trade {x L : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) :
    Real.logb 2 (1+L)*L ≤ (6+2*Real.logb 2 x)*L+(L/x)^2/32 := by
  have hx' : 0 < x := by linarith
  let t := L/(64*x^2)
  have ht : 0 ≤ t := by unfold t; positivity
  have h : 1+L ≤ (2:ℝ)^6*x^2*(1+t) := by
    have he : (2:ℝ)^6*x^2*t = L := by
      unfold t
      rw [show (2:ℝ)^6 = 64 by norm_num,mul_div_cancel₀ _ (by positivity)]
    rw [mul_add,he]
    nlinarith only [hx]
  have hk := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by norm_num) (by positivity),Real.logb_pow,Real.logb_pow] at hk
  norm_num at hk
  have h₂ : 2*t*L = (L/x)^2/32 := by unfold t; ring
  linarith only [h₂,mul_le_mul_of_nonneg_right hk hL,
    mul_le_mul_of_nonneg_right (log_upper t ht) hL]

/-- This lower estimate holds after discarding the whole rounding
allowance, and even when Q is chosen separately for each width. -/
theorem relaxed_floor (Q : Param) (L : ℝ) (hL : 0 ≤ L) :
    coefficient*L+13390*scale L ≤ relaxed Q L := by
  let x : ℝ := Q.x
  let y := L/x
  let v := Real.logb 2 x
  have hx : 1 ≤ x := by unfold x; exact_mod_cast Q.x_pos
  have hx' : 0 < x := by linarith
  have hy : 0 ≤ y := by unfold y; positivity
  have hv : 0 ≤ v := Real.logb_nonneg (by norm_num) hx
  have hk : 0 ≤ Real.logb 2 (1+L) := Real.logb_nonneg (by norm_num) (by linarith)
  have hxy : x*y = L := mul_div_cancel₀ _ hx'.ne'
  have hxyv := congrArg (· * v) hxy
  have hlog : Real.logb 2 (1+L)*L ≤ (6+2*v)*L+y^2/32 := log_trade hx hL
  have hf : 13390*scale L ≤ 1156*y+459/25*v*y+41000*x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,scale,Real.sq_sqrt (by positivity)]
    linarith only [hlog,hxy,hxyv,hL,sq_nonneg y,mul_nonneg hL hv,
      mul_nonneg hv (sq_nonneg y),sq_nonneg (1136*y+459/25*v*y-41000*x)]
  have hu : (Q.slope:ℝ)*y = Loom.slope Q * L := by
    unfold Loom.slope y x; ring
  have he : coefficient*x*y = coefficient*L := by rw [mul_assoc,hxy]
  have ha : coefficient*x+1156+459/25*v ≤ (Q.slope:ℝ) := level_floor Q
  have hb : 41000*x ≤ (Q.fixed:ℝ) := by unfold x; exact_mod_cast fixed_floor Q
  unfold relaxed
  linarith only [hf,hu,he,hb,mul_le_mul_of_nonneg_right ha hy]

theorem price_floor (Q : Param) (L : ℝ) (hL : 0 ≤ L) :
    coefficient*L+13390*scale L ≤ price Q L :=
  (relaxed_floor Q L hL).trans (relaxed_le_price Q L)

theorem power_floor (Q : Param) (L : ℝ) (hL : 0 ≤ L) (d : ℕ) (hd : L ≤ (Q.x:ℝ)*d) :
    coefficient*L+13390*scale L ≤ (Q.slope:ℝ)*d+Q.fixed :=
  (relaxed_floor Q L hL).trans (relaxed_le_power Q L d hd)

end
end AKS701.Refined.Envelope
