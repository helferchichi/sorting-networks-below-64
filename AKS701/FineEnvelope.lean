import AKS701.FineFloor
import AKS701.ChildEnvelope

/-!
# A quantified remainder at the logarithmic coefficient

Write L = log₂ n, k = log₂(1+L) and s = sqrt(L*(1+k/128)).
For s ≥ 300000 take h = ceil(s/43+1/2), r = ceil(65k/256-7/4).
Then 2^(2r) covers 3(h+5) and the entropy cost J is at most 2r+2.
For smaller s use the three-branch envelope.
No selection is allowed to depend on input keys.
-/
namespace AKS701.Refined
open Loom Law Real SortingDepth
open AKS701.Grouped (a b comp_iff ord_iff comp_price ord_price)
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
  have ha : 51/5 ≤ a := by linarith [comp_price.1]
  have ha' : a ≤ 41/4 := by linarith [comp_price.2]
  have hb : 29/8 ≤ b := by linarith [ord_price.1]
  have hb' : b ≤ 59/16 := by linarith [ord_price.2]
  have hh := Nat.cast_nonneg (α := ℝ) h
  have hr := Nat.cast_nonneg (α := ℝ) r
  have hmin : (940:ℝ)*h+1605 ≤ 107*shortBits h := by exact_mod_cast (short_spec h).1
  have h₁ : (↑(179*h:ℕ):ℝ) ≤ 2*a*((shortBits h+r:ℕ):ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
    push_cast; linarith
  have hf : 179*h ≤ 2*⌈a*((shortBits h+r:ℕ):ℝ)⌉₊ := by
    have hc := mul_le_mul_of_nonneg_left (Nat.le_ceil (a*((shortBits h+r:ℕ):ℝ)))
      (by norm_num : (0:ℝ) ≤ 2)
    rw [← mul_assoc] at hc
    exact_mod_cast h₁.trans hc
  have hu := clip ha ha' (16*h+20) (163*h) (165*h+207)
    (by push_cast; linarith) (by push_cast; linarith)
  have hp := clip hb hb' (16*h+18) (58*h) (59*h+67)
    (by push_cast; linarith) (by push_cast; linarith)
  exact ⟨by unfold short; omega,min_le_left _ _,hu.1,hu.2,hp.1,hp.2⟩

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

private theorem ramp_cap (x m k : ℕ) : 2*Loom.ramp x m k ≤ k*(k+1)*x := by
  induction k with
  | zero => simp [Loom.ramp]
  | succ k ih =>
    rw [Loom.ramp]
    nlinarith only [ih, min_le_right m ((k+1)*x)]

open Loom.Param in
theorem fees (Q : Param) (hh : 128 ≤ Q.h) :
    Q.tax ≤ 252 ∧ Q.fixed+Q.slope ≤ 45000*Q.x := by
  have hc := Q.limits
  have hu := Q.up_bounds
  have hs : Q.steep ≤ 3510 := by
    apply Range66.ceil_bound Q.jump_pos
    unfold cut Loom.Param.block jump x y z
    omega
  have hm : Q.mild ≤ 1175 := by
    apply Range66.ceil_bound Q.jump_pos
    unfold Loom.Param.block jump x y z
    omega
  have hg : Q.gain ≤ 4 := by
    have hl : 1020 ≤ Q.jump := by unfold jump x y z; omega
    apply Range66.ceil_bound (by omega : 0 < Q.jump-1)
    omega
  have ht : Q.tax ≤ 252 := by
    apply Range66.ceil_bound (by decide : 0 < 14)
    omega
  have hd := Q.down_bounds
  have ha : Q.slope ≤ 66*Q.x+1317 := by unfold Param.slope x y z; omega
  refine ⟨ht,?_⟩
  have h₁ := Nat.mul_le_mul_right (Q.pivot-Q.tailLog) (Nat.sub_le_sub_right hs (17*197))
  have h₂ := Nat.mul_le_mul_right ((Q.peak-Q.tailLog)-(Q.pivot-Q.tailLog)) hm
  have h₃ := Nat.mul_le_mul_right (Q.peak-Q.tailLog) hg
  have h₄ := ramp_cap Q.jump (Q.pivot-Q.tailLog) 17
  rw [fixed,fee,exactFee]
  unfold peak pivot wide cut jump tailLog Loom.Param.block init x y z at *
  omega

theorem level (h r : ℕ) (hh : 128 ≤ h) (hr : √(3*((h:ℝ)+5)) ≤ 2^r) :
    ((adaptive h r hh hr).slope:ℝ) ≤ coefficient*(adaptive h r hh hr).x+21*r+33/4*entropyBits h+1659 := by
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
  change (Q.slope:ℝ) ≤ coefficient*Q.x+21*r+33/4*entropyBits h+1659
  unfold coefficient at he ⊢
  linarith only [short_upper h,hf,hu,hp,hq,he,had,comp_price.2,ord_price.2]

/-- The coarser intercept in the adaptive estimate. -/
theorem affine (Q : Param) (hh : 128 ≤ Q.h) (hn : 1 ≤ n) :
    Achieved n (Loom.slope Q * Real.logb 2 n + 45000*Q.x) := by
  have hf : Loom.offset Q ≤ 45000*Q.x := by
    unfold Loom.offset; exact_mod_cast (fees Q hh).2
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

/-- A lower bound on k from the scale, not from a rounded logarithm
of the width. Used for the adaptive tail. -/
private theorem scale_log {L s : ℝ} (n : ℕ) (hL : 0 ≤ L)
    (he : s^2 = L*(1+Real.logb 2 (1+L)/128))
    (hs : (2:ℝ)^n*(1+(n:ℝ)/128) ≤ s^2) : (n:ℝ) ≤ Real.logb 2 (1+L) := by
  by_contra! h
  have hi : 1+L < (2:ℝ)^n := lt_of_not_ge (fun h' => not_lt_of_ge (log_lower_at n h') h)
  have ha := mul_le_mul_of_nonneg_left h.le hL
  have hb := mul_lt_mul_of_pos_right (by linarith only [hi] : L < (2:ℝ)^n)
    (by positivity : (0:ℝ) < 1+(n:ℝ)/128)
  linarith only [ha,hb,he,hs]

/-- An upper price for every sufficiently large real L. The same
parameter r pays for the square root and bounds the entropy logarithm. -/
theorem price_upper (L : ℝ) (hL : 0 ≤ L) (hs : 300000 ≤ scale L) :
    ∃ Q : Param, price Q L ≤ coefficient*L+16730*scale L := by
  let s := scale L
  let k := Real.logb 2 (1+L)
  change 300000 ≤ s at hs
  have hk : 0 ≤ k := Real.logb_nonneg (by norm_num) (by linarith)
  have hsq : s^2 = L*(1+k/128) := Real.sq_sqrt (by positivity)
  have hk' : 36 ≤ k := by
    simpa only [Nat.cast_ofNat] using scale_log 36 hL hsq
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 300000) hs 2))
  have hs₀ : 0 ≤ s := by linarith only [hs]
  let m := ⌈s/43+1/2⌉₊
  let r := ⌈65*k/256-7/4⌉₊
  have hmu : (m:ℝ) < s/43+1/2+1 := Nat.ceil_lt_add_one (by positivity)
  have hml : s/43+1/2 ≤ (m:ℝ) := Nat.le_ceil _
  have hru : (r:ℝ) < 65*k/256-7/4+1 := Nat.ceil_lt_add_one (by linarith only [hk'])
  have hrl : 65*k/256-7/4 ≤ (r:ℝ) := Nat.le_ceil _
  have hm : 128 ≤ m := by exact_mod_cast (by linarith only [hs,hml] : (128:ℝ) ≤ m)
  have hb : s^2 ≤ (2:ℝ)^7*((2:ℝ)^(2*r))^2 := by
    rw [hsq,← pow_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (by linarith : L ≤ 1+L) (by positivity))
    apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow]
    norm_num
    change k + Real.logb 2 (1+k/128) ≤ 7 + 2*(r:ℝ)*2
    have hlg : Real.logb 2 (1+k/128) ≤ 2*(k/128) := log_upper (k/128) (by positivity)
    calc
      _ ≤ k + 2*(k/128) := by gcongr
      _ = 7 + 2*(65*k/256-7/4)*2 := by ring
      _ ≤ 7 + 2*(r:ℝ)*2 := by gcongr
  have ha : 3*((m:ℝ)+5) ≤ 2^(2*r) := by
    have hx : 3*((m:ℝ)+5) ≤ s/12 := by linarith only [hmu,hs]
    apply hx.trans
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hb,sq_nonneg s]
  have hr : √(3*((m:ℝ)+5)) ≤ 2^r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),← pow_mul,mul_comm r]
    exact ha
  have hJ : (entropyBits m:ℝ) ≤ 2*r+2 := by
    have hi : (8:ℝ)*m+1 ≤ 2^(2*r+2) := by
      rw [pow_add]; linarith only [ha,Nat.cast_nonneg (α := ℝ) m]
    have hj : entropyBits m ≤ 2*r+2 := Nat.clog_le_of_le_pow (by exact_mod_cast hi)
    exact_mod_cast hj
  let Q := adaptive m r hm hr
  have hx : 0 < (Q.x:ℝ) := by exact_mod_cast Q.x_pos
  have he : (Q.x:ℝ)+4 = 8*(m:ℝ) := by
    exact_mod_cast (show Q.x+4 = 8*m by change 2*(4*m-2)+4 = 8*m; omega)
  have hx₁ : 8*s/43 ≤ (Q.x:ℝ) := by linarith only [he,hml]
  have hx₂ : (Q.x:ℝ) ≤ 8*s/43+8 := by linarith only [he,hmu]
  have ht : (Q.slope:ℝ) ≤ coefficient*Q.x+1554*(1+k/128) := by
    have hh : (Q.slope:ℝ) ≤ coefficient*Q.x+21*r+33/4*entropyBits m+1659 := level m r hm hr
    linarith only [hh,hru,hJ,hk']
  have hc : Loom.slope Q * L ≤ coefficient*L + 8353*s := by
    rw [Loom.slope,div_mul_eq_mul_div,div_le_iff₀ hx]
    linarith only [mul_le_mul_of_nonneg_right ht hL,
      mul_le_mul_of_nonneg_right hx₁ hs₀,hsq,mul_nonneg hx.le hs₀]
  have hf : Loom.offset Q ≤ 45000*Q.x := by
    unfold Loom.offset; exact_mod_cast (fees Q hm).2
  refine ⟨Q,?_⟩
  change Loom.slope Q*L+Loom.offset Q ≤ coefficient*L+16730*s
  linarith only [hc,hf,hx₂,hs]

/-- Use the previous three-way construction for the initial range.
The cost of changing its coefficient to ours is at most 600 scale units. -/
private theorem small (hn : 1 ≤ n) (s : ℝ) (hs₀ : 0 ≤ s) (hs : s ≤ 300000)
    (hsq : s^2 = Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128)) :
    Achieved n (coefficient*Real.logb 2 n+16730*s) := by
  let L := Real.logb 2 n
  let k := Real.logb 2 (1+L)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hk : 0 ≤ k := Real.logb_nonneg (by norm_num) (by linarith)
  change s^2 = L*(1+k/128) at hsq
  have hb : Charged.coefficient - coefficient ≤ 2/1000 := by
    linarith only [Charged.coefficient_interval.2,coefficient_interval.1]
  apply (Charged.Envelope.bound hn).weaken
  change Charged.coefficient*L+16000*√(L*(1+k/128)) ≤ coefficient*L+16730*s
  rw [←hsq,Real.sqrt_sq hs₀]
  linarith only [mul_le_mul_of_nonneg_right hb hL,hs₀,hsq,mul_nonneg hL hk,
    mul_le_mul_of_nonneg_right hs hs₀]

theorem bound (hn : 1 ≤ n) :
    Achieved n (coefficient*Real.logb 2 n +
      16730*√(Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128))) := by
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hk : 0 ≤ Real.logb 2 (1+Real.logb 2 n) := Real.logb_nonneg (by norm_num) (by linarith)
  let s := scale (Real.logb 2 n)
  have he : s^2 = Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128) :=
    Real.sq_sqrt (by positivity)
  rcases le_total s 300000 with h|h
  · exact small hn s (Real.sqrt_nonneg _) h he
  obtain ⟨Q,hq⟩ := price_upper _ hL h
  exact (affine_price Q hn).weaken hq

end Envelope
end
end AKS701.Refined
