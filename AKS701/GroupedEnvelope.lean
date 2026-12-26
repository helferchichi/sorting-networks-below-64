import AKS701.GroupedFloor
import AKS701.GroupedBounds
import AKS701.RangeAudit

/-!
# A quantified remainder at the logarithmic coefficient

Write L = log₂ n, z = 1 + log₂(1+L)/225, s = sqrt(L*z).
For large s take h = ceil(s/46 + 1/2) and pay ceil(4*log₂(1+L)/15)
extra bits for the sparse comparison. The standard short tree is a
second valid choice; clipping at that height preserves the clock box.
For smaller s use the earlier bounds and five rational affine patches.
No selection is allowed to depend on input keys.
-/
namespace AKS701.Grouped
open Pulse Law Real SortingDepth
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 12000
variable {n : ℕ}

namespace Envelope

def short (h r : ℕ) := min (93*h+196) ⌈a*((shortBits h+r:ℕ):ℝ)⌉₊
def full (h : ℕ) := ⌈a*((16*h+20:ℕ):ℝ)⌉₊
def order (h : ℕ) := ⌈b*((16*h+18:ℕ):ℝ)⌉₊

private theorem in_box (h r : ℕ) : Box h (short h r) (full h) (order h) := by
  have ha : 163/16 ≤ a := by linarith [comp_price.1]
  have ha' : a ≤ 41/4 := by linarith [comp_price.2]
  have hb : 29/8 ≤ b := by linarith [ord_price.1]
  have hb' : b ≤ 59/16 := by linarith [ord_price.2]
  have hh := Nat.cast_nonneg (α := ℝ) h
  have hr := Nat.cast_nonneg (α := ℝ) r
  have hmin : (80:ℝ)*h+135 ≤ 9*shortBits h := by exact_mod_cast (short_spec h).1
  have h₁ : (↑(90*h:ℕ):ℝ) ≤ a*((shortBits h+r:ℕ):ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity))
    push_cast; linarith
  have hf : 90*h ≤ ⌈a*((shortBits h+r:ℕ):ℝ)⌉₊ := by exact_mod_cast h₁.trans (Nat.le_ceil _)
  have hu := clip ha ha' (16*h+20) (163*h) (165*h+207)
    (by push_cast; linarith) (by push_cast; linarith)
  have hp := clip hb hb' (16*h+18) (58*h) (59*h+67)
    (by push_cast; linarith) (by push_cast; linarith)
  exact ⟨le_min (by omega) hf,min_le_left _ _,hu.1,hu.2,hp.1,hp.2⟩

def adaptive (h r : ℕ) (hh : 128 ≤ h) (hr : √(3*((h:ℝ)+5)) ≤ 2^r) : Param where
  h := h
  base := by omega
  card := {
    fast := short h r
    full := full h
    polar := order h
    box := in_box h r
    short_ok := by
      unfold short
      rcases le_total (93*h+196) ⌈a*((shortBits h+r:ℕ):ℝ)⌉₊ with e|e
      · rw [min_eq_left e]
        exact (Heights.standard h).short_ok
      rw [min_eq_right e]
      have hc := (comp_iff ⌈a*((shortBits h+r:ℕ):ℝ)⌉₊ (shortBits h+r)).mp (Nat.le_ceil _)
      apply (mul_le_mul hc hr (sqrt_nonneg _) (dy_pos _).le).trans
      rw [dy_add,mul_assoc,mul_comm (dy r),dy_cancel,mul_one]
    full_ok := (comp_iff (full h) (16*h+20)).mp (Nat.le_ceil _)
    order_ok := (ord_iff (order h) (16*h+18)).mp (Nat.le_ceil _) }

open Pulse.Param in
theorem fees (Q : Param) (hh : 128 ≤ Q.h) :
    Q.tax ≤ 252 ∧ Q.fixed+Q.slope ≤ 45000*Q.x := by
  have hc := Q.limits
  have hu := Q.up_bounds
  have hs : Q.steep ≤ 3510 := by
    apply Range66.ceil_bound Q.jump_pos
    unfold cut Pulse.Param.block jump x y z
    omega
  have hm : Q.mild ≤ 1175 := by
    apply Range66.ceil_bound Q.jump_pos
    unfold Pulse.Param.block jump x y z
    omega
  have hg : Q.gain ≤ 4 := by
    have hl : 1020 ≤ Q.jump := by unfold jump x y z; omega
    apply Range66.ceil_bound (by omega : 0 < Q.jump-1)
    omega
  have ht : Q.tax ≤ 252 := by
    apply Range66.ceil_bound (by decide : 0 < 14)
    omega
  have ha : Q.slope ≤ 66*Q.x+1317 := by have := Q.slope_le; omega
  refine ⟨ht,?_⟩
  have h₁ := Nat.mul_le_mul_right (Q.pivot-Q.tailLog) (Nat.sub_le_sub_right hs (17*197))
  have h₂ := Nat.mul_le_mul_right ((Q.peak-Q.tailLog)-(Q.pivot-Q.tailLog)) hm
  have h₃ := Nat.mul_le_mul_right (Q.peak-Q.tailLog) hg
  have h₄ := Range66.ramp_cap Q.jump (Q.pivot-Q.tailLog) 17
  rw [fixed,fee,exactFee]
  unfold peak pivot wide cut jump tailLog Pulse.Param.block init x y z at *
  omega

theorem level (h r : ℕ) (hh : 128 ≤ h) (hr : √(3*((h:ℝ)+5)) ≤ 2^r) :
    ((adaptive h r hh hr).slope:ℝ) ≤ coefficient*(adaptive h r hh hr).x+21*r+1248 := by
  let Q := adaptive h r hh hr
  have ha : 0 ≤ a := by linarith [comp_price.1]
  have hb : 0 ≤ b := by linarith [ord_price.1]
  have hm : (Q.fast:ℝ) ≤ ↑⌈a*((shortBits h+r:ℕ):ℝ)⌉₊ := by
    exact Nat.cast_le.mpr (min_le_right _ _)
  have hf := hm.trans (Nat.ceil_lt_add_one (by positivity)).le
  have hu : (Q.full:ℝ) ≤ a*((16*h+20:ℕ):ℝ)+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hp : (Q.polar:ℝ) ≤ b*((16*h+18:ℕ):ℝ)+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  push_cast at hf hu hp
  have hq : (Q.slope:ℝ) ≤ 2*Q.fast+Q.full+3*Q.polar+253 := by
    exact_mod_cast (show Q.slope ≤ 2*Q.fast+Q.full+3*Q.polar+253 by
      have := Q.sizes
      have := (fees Q hh).1
      unfold Param.slope Param.down
      omega)
  have hx : (Q.x:ℝ)+4 = 8*h := by
    exact_mod_cast (show Q.x+4 = 8*h by change 2*(4*h-2)+4 = 8*h; omega)
  have he := congrArg (coefficient * ·) hx
  have had : 2*a*(r:ℝ) ≤ 21*r := mul_le_mul_of_nonneg_right
    (by linarith [comp_price.2] : 2*a ≤ 21) (by positivity)
  change (Q.slope:ℝ) ≤ coefficient*Q.x+21*r+1248
  unfold coefficient at he ⊢
  linarith only [short_upper h,hf,hu,hp,hq,he,had,comp_price.2,ord_price.2]

/-- The coarser intercept in the adaptive estimate. -/
theorem affine (Q : Param) (hh : 128 ≤ Q.h) (hn : 1 ≤ n) :
    Achieved n (Pulse.slope Q * Real.logb 2 n + 45000*Q.x) := by
  have hf : Pulse.offset Q ≤ 45000*Q.x := by
    unfold Pulse.offset; exact_mod_cast (fees Q hh).2
  exact (affine_price Q hn).weaken (add_le_add le_rfl hf)

private theorem log_lower_at {L : ℝ} (k : ℕ) (hl : (2:ℝ)^k ≤ 1+L) :
    (k:ℝ) ≤ Real.logb 2 (1+L) := by
  have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hl
  rw [Real.logb_pow] at he
  simpa using he

/-! These obstructions are to a cost formula only. The lower estimate
does not even require the padding for the last partial level. It does
not rule out improving an actual circuit or changing the clock. -/

open Filter in
theorem no_fixed_relaxed (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : Param,
      coefficient*Real.logb 2 n+B < relaxed Q (Real.logb 2 n) := by
  have h : Tendsto (fun n : ℕ => Real.logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop ((|B|+1)^2))] with n hn
  let L := Real.logb 2 n
  change (|B|+1)^2 ≤ L at hn
  have hL : 0 ≤ L := (sq_nonneg _).trans hn
  have hk : 0 ≤ Real.logb 2 (1+L) := Real.logb_nonneg (by norm_num) (by linarith)
  have hs : |B|+1 ≤ scale L := Real.le_sqrt_of_sq_le
    (by linarith only [hn,mul_nonneg hL hk])
  intro Q
  exact lt_of_lt_of_le (by linarith only [hs,le_abs_self B,abs_nonneg B])
    (relaxed_floor Q L hL)

open Filter in
theorem no_fixed_price (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : Param,
      coefficient*Real.logb 2 n+B < price Q (Real.logb 2 n) := by
  filter_upwards [no_fixed_relaxed B] with n hn Q
  exact (hn Q).trans_le (relaxed_le_price Q _)

theorem relaxed_zero_66 (Q : Param) (L : ℝ) (hL : 0 < L) (h : relaxed Q L ≤ 66*L) :
    364153143 < L := by
  let k := Real.logb 2 (1+L)
  have hk : 0 ≤ k := Real.logb_nonneg (by norm_num) (by linarith)
  have hd : 13700*scale L ≤ (7612854629886/10000000000000)*L := by
    linarith only [h,relaxed_floor Q L hL.le,
      mul_le_mul_of_nonneg_right coefficient_interval.1.le hL.le]
  have hsq : (13700*scale L)^2 ≤ ((7612854629886/10000000000000)*L)^2 :=
    pow_le_pow_left₀ (by unfold scale; positivity) hd 2
  have he : (scale L)^2 = L*(1+k/225) := Real.sq_sqrt (by positivity)
  rw [mul_pow,he] at hsq
  have ha : (13700:ℝ)^2*(1+k/225) ≤ (7612854629886/10000000000000:ℝ)^2*L := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [hsq]
  have hk' : (28:ℝ) ≤ k := by
    have hl : (2:ℝ)^28 ≤ 1+L := by linarith only [ha,hk]
    simpa only [Nat.cast_ofNat] using log_lower_at 28 hl
  linarith only [ha,hk']

theorem relaxed_offset_66 (Q : Param) :
    66*91000000+68750522 < relaxed Q 91000000 := by
  have hk : (26:ℝ) ≤ Real.logb 2 (1+91000000) := by
    simpa only [Nat.cast_ofNat] using
      log_lower_at (L := 91000000) 26 (by norm_num)
  have hs : 10075 ≤ scale 91000000 := by
    unfold scale
    apply Real.le_sqrt_of_sq_le
    calc
      (10075:ℝ)^2 ≤ 91000000*(1+26/225) := by norm_num
      _ ≤ 91000000*(1+Real.logb 2 (1+91000000)/225) := by gcongr
  linarith only [hs,relaxed_floor Q 91000000 (by norm_num),coefficient_interval.1]

theorem price_zero_66 (Q : Param) (L : ℝ) (hL : 0 < L) (h : price Q L ≤ 66*L) :
    364153143 < L :=
  relaxed_zero_66 Q L hL ((relaxed_le_price Q L).trans h)

theorem price_offset_66 (Q : Param) :
    66*91000000+68750522 < price Q 91000000 :=
  (relaxed_offset_66 Q).trans_le (relaxed_le_price Q _)

theorem power_zero_66 (Q : Param) (L : ℝ) (hL : 0 < L) (d : ℕ)
    (hd : L ≤ (Q.x:ℝ)*d) (h : (Q.slope:ℝ)*d+Q.fixed ≤ 66*L) :
    364153143 < L :=
  relaxed_zero_66 Q L hL ((relaxed_le_power Q L d hd).trans h)

theorem power_offset_66 (Q : Param) (d : ℕ) (hd : 91000000 ≤ (Q.x:ℝ)*d) :
    66*91000000+68750522 < (Q.slope:ℝ)*d+Q.fixed :=
  (relaxed_offset_66 Q).trans_le (relaxed_le_power Q _ d hd)

/-- The all-real price estimate does not rely on a rounding convention
for log₂ n. It can be paired with price_floor before choosing a network. -/
theorem price_upper (L : ℝ) (hL : 0 ≤ L) (hs : 5900 ≤ scale L) :
    ∃ Q : Param, price Q L ≤ coefficient*L+15200*scale L := by
  let s := scale L
  let k := Real.logb 2 (1+L)
  change 5900 ≤ s at hs
  have hk : 0 ≤ k := Real.logb_nonneg (by norm_num) (by linarith)
  have hsq : s^2 = L*(1+k/225) := Real.sq_sqrt (by positivity)
  have hs₀ : 0 ≤ s := by linarith only [hs]
  let m := ⌈s/46+1/2⌉₊
  let r := ⌈4*k/15⌉₊
  have hmu : (m:ℝ) < s/46+1/2+1 := Nat.ceil_lt_add_one (by positivity)
  have hml : s/46+1/2 ≤ (m:ℝ) := Nat.le_ceil _
  have hru : (r:ℝ) < 4*k/15+1 := Nat.ceil_lt_add_one (by positivity)
  have hrl : 4*k/15 ≤ (r:ℝ) := Nat.le_ceil _
  have hm : 128 ≤ m := by exact_mod_cast (by linarith only [hs,hml] : (128:ℝ) ≤ m)
  have hr : √(3*((m:ℝ)+5)) ≤ 2^r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity)]
    apply le_trans (by linarith only [hmu,hs] : 3*((m:ℝ)+5) ≤ s)
    apply le_of_sq_le_sq _ (by positivity)
    rw [hsq,← pow_mul,← pow_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (by linarith : L ≤ 1+L) (by positivity))
    apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
    rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow]
    norm_num
    change k + _ ≤ _
    linarith only [hrl,hk,log_upper (k/225) (by positivity)]
  let Q := adaptive m r hm hr
  have hx : 0 < (Q.x:ℝ) := by exact_mod_cast Q.x_pos
  have he : (Q.x:ℝ)+4 = 8*(m:ℝ) := by
    exact_mod_cast (show Q.x+4 = 8*m by change 2*(4*m-2)+4 = 8*m; omega)
  have hx₁ : 8*s/46 ≤ (Q.x:ℝ) := by linarith only [he,hml]
  have hx₂ : (Q.x:ℝ) ≤ 8*s/46+8 := by linarith only [he,hmu]
  have ht : (Q.slope:ℝ) ≤ coefficient*Q.x+1270*(1+k/225) := by
    have hh : (Q.slope:ℝ) ≤ coefficient*Q.x+21*r+1248 := level m r hm hr
    linarith only [hh,hru,hk]
  have hc : Pulse.slope Q * L ≤ coefficient*L + 7303*s := by
    rw [Pulse.slope,div_mul_eq_mul_div,div_le_iff₀ hx]
    linarith only [mul_le_mul_of_nonneg_right ht hL,
      mul_le_mul_of_nonneg_right hx₁ hs₀,hsq,mul_nonneg hx.le hs₀]
  have hf : Pulse.offset Q ≤ 45000*Q.x := by
    unfold Pulse.offset; exact_mod_cast (fees Q hm).2
  refine ⟨Q,?_⟩
  change Pulse.slope Q*L+Pulse.offset Q ≤ coefficient*L+15200*s
  linarith only [hc,hf,hx₂,hs]

private theorem relay_line (Q : Relay.Param) (x j c : ℕ)
    (ok : Q.x = x ∧ Q.slope = j ∧ Q.fixed+Q.slope = c)
    (h : 63*(x:ℝ) < Real.logb 2 n) :
    Achieved n ((j:ℝ)/x*Real.logb 2 n+c) := by
  have hv := Relay.at_log Q (n := n) (by rw [ok.1]; exact h)
  rw [Relay.slope,Relay.offset,← Nat.cast_add,ok.2.2,ok.1,ok.2.1] at hv
  exact hv

private theorem pulse_line (Q : Param) (x j c : ℕ)
    (ok : Q.x = x ∧ Q.slope = j ∧ Q.fixed+Q.slope = c)
    (h : 63*(x:ℝ) < Real.logb 2 n) :
    Achieved n ((j:ℝ)/x*Real.logb 2 n+c) := by
  have hv := Pulse.at_log Q (n := n) (by rw [ok.1]; exact h)
  rw [Pulse.slope,Pulse.offset,← Nat.cast_add,ok.2.2,ok.1,ok.2.1] at hv
  exact hv

private theorem small (hn : 1 ≤ n) (s : ℝ) (hs₀ : 0 ≤ s) (hs : s ≤ 5900)
    (hsq : s^2 = Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/225)) :
    Achieved n (coefficient*Real.logb 2 n+15200*s) := by
  let L := Real.logb 2 n
  let k := Real.logb 2 (1+L)
  let t := √L
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hk : 0 ≤ k := Real.logb_nonneg (by norm_num) (by linarith)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have he : t^2 = L := Real.sq_sqrt hL
  change s^2 = L*(1+k/225) at hsq
  have hcoef : (6523/100)*L ≤ coefficient*L :=
    mul_le_mul_of_nonneg_right (by linarith [coefficient_interval.1]) hL
  have hts : t ≤ s := by
    apply le_of_sq_le_sq _ hs₀
    linarith only [he,hsq,mul_nonneg hL hk]
  rcases le_total t 100 with h|h
  · apply (achieved_584 n hn).weaken
    change (584/3:ℝ)*L ≤ coefficient*L+15200*s
    linarith only [he,hcoef,hts,ht,mul_le_mul_of_nonneg_right h ht]
  have hk₁ : (13:ℝ) ≤ k := by
    have hl : (2:ℝ)^13 ≤ 1+L := by nlinarith only [he,h]
    simpa only [Nat.cast_ofNat] using log_lower_at 13 hl
  have h₁ : 15610*t ≤ 15200*s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,he,hsq]
    linarith only [hL,mul_le_mul_of_nonneg_left hk₁ hL]
  rcases le_total t 130 with h'|h'
  · apply (Range66.sqrt_66 hn).weaken
    change 66*L+15500*t ≤ coefficient*L+15200*s
    linarith only [he,hcoef,h₁,ht,mul_le_mul_of_nonneg_right h' ht]
  rcases le_total t 490 with hu|hl
  · have hq := relay_line (n := n) ⟨5,by decide⟩ 40 3606 1555985 (by decide)
      (by change _ < L; norm_num; nlinarith only [he,h'])
    apply hq.weaken
    push_cast
    change _ ≤ coefficient*L+15200*s
    linarith only [he,hcoef,h₁,h',hu,mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hu)]
  have hk₂ : (17:ℝ) ≤ k := by
    have hw : (2:ℝ)^17 ≤ 1+L := by nlinarith only [he,hl]
    simpa only [Nat.cast_ofNat] using log_lower_at 17 hw
  have h₂ : 15750*t ≤ 15200*s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,he,hsq]
    linarith only [hL,mul_le_mul_of_nonneg_left hk₂ hL]
  rcases le_total t 1550 with hu|hl'
  · have hq := relay_line (n := n) ⟨17,by decide⟩ 136 9905 5601142 (by decide)
      (by change _ < L; norm_num; nlinarith only [he,hl])
    apply hq.weaken
    push_cast
    change _ ≤ coefficient*L+15200*s
    linarith only [he,hcoef,h₂,hl,hu,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have hk₃ : (21:ℝ) ≤ k := by
    have hw : (2:ℝ)^21 ≤ 1+L := by nlinarith only [he,hl']
    simpa only [Nat.cast_ofNat] using log_lower_at 21 hw
  have h₃ : 15850*t ≤ 15200*s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,he,hsq]
    linarith only [hL,mul_le_mul_of_nonneg_left hk₃ hL]
  rcases le_total t 2110 with hu|hv
  · have hq := relay_line (n := n) ⟨27,by decide⟩ 216 15182 10751101 (by decide)
      (by change _ < L; norm_num; nlinarith only [he,hl'])
    apply hq.weaken
    push_cast
    change _ ≤ coefficient*L+15200*s
    linarith only [he,hcoef,h₃,hl',hu,mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hu)]
  rcases le_total t 3360 with hu|hw
  · have hq := pulse_line (n := n) (Pulse.Grouped.schedule 58 5464 9685 3486 128 968 (by decide))
      460 31325 20570819 (by decide) (by change _ < L; norm_num; nlinarith only [he,hv])
    apply hq.weaken
    push_cast
    change _ ≤ coefficient*L+15200*s
    linarith only [he,hcoef,h₃,hv,hu,mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hu)]
  have hu : t ≤ 5900 := hts.trans hs
  have hq := pulse_line (n := n) (Pulse.Grouped.schedule 99 9186 16387 5903 128 1061 (by decide))
    788 52718 34191634 (by decide) (by change _ < L; norm_num; nlinarith only [he,hw])
  apply hq.weaken
  push_cast
  change _ ≤ coefficient*L+15200*s
  linarith only [he,hcoef,h₃,hw,hu,mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hu)]

theorem bound (hn : 1 ≤ n) :
    Achieved n (coefficient*Real.logb 2 n +
      15200*√(Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/225))) := by
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hk : 0 ≤ Real.logb 2 (1+Real.logb 2 n) := Real.logb_nonneg (by norm_num) (by linarith)
  let s := scale (Real.logb 2 n)
  have he : s^2 = Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/225) :=
    Real.sq_sqrt (by positivity)
  rcases le_total s 5900 with h|h
  · exact small hn s (Real.sqrt_nonneg _) h he
  obtain ⟨Q,hq⟩ := price_upper _ hL h
  exact (affine_price Q hn).weaken hq

end Envelope
end
end AKS701.Grouped
