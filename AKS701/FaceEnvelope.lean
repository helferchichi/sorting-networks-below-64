import AKS701.FaceRate

/-!
# Width-adaptive two-step bound

L = log₂ n, k = log₂(1+L), s = sqrt(L*(1+k/128)).
For s ≥ 210000 use h = ceil(s/41+1/2), r = ceil(65k/256-7/4).
For intermediate widths a finite chain of closed intervals is checked
using integer endpoints and convexity. No comparison outcome is used
to select the parameter card.
-/
namespace AKS701.Separated
open Shuttle Law Real SortingDepth
open Shuttle.Grouped (schedule)
open AKS701.Grouped (b ord_iff ord_price)
open AKS701.Refined.Envelope (log_upper)
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 9500
set_option exponentiation.threshold 14000
variable {n : ℕ}

namespace Envelope

def scale (L : ℝ) := √(L*(1+Real.logb 2 (1+L)/128))
def short (h r : ℕ) := min (93*h+196) ⌈a*((shortBits h+r:ℕ):ℝ)⌉₊
def full (h : ℕ) := ⌈a*((16*h+20:ℕ):ℝ)⌉₊
def order (h : ℕ) := ⌈b*((16*h+18:ℕ):ℝ)⌉₊

private theorem in_box (h r : ℕ) : Box h (short h r) (full h) (order h) := by
  have ha : 159/16 ≤ a := by linarith [comp_price.1]
  have ha' : a ≤ 10 := by linarith [comp_price.2]
  have hb : 29/8 ≤ b := by linarith [ord_price.1]
  have hb' : b ≤ 59/16 := by linarith [ord_price.2]
  have hh := Nat.cast_nonneg (α := ℝ) h
  have hr := Nat.cast_nonneg (α := ℝ) r
  have hmin : (1744:ℝ)*h+2970 ≤ 198*shortBits h := by exact_mod_cast (short_spec h).1
  have h₁ : (↑(174*h:ℕ):ℝ) ≤ 2*a*((shortBits h+r:ℕ):ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
    push_cast; linarith
  have hf : 174*h ≤ 2*⌈a*((shortBits h+r:ℕ):ℝ)⌉₊ := by
    have hc := mul_le_mul_of_nonneg_left (Nat.le_ceil (a*((shortBits h+r:ℕ):ℝ)))
      (by norm_num : (0:ℝ) ≤ 2)
    rw [← mul_assoc] at hc
    exact_mod_cast h₁.trans hc
  have hu := clip ha ha' (16*h+20) (159*h) (165*h+207)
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

private theorem ramp_cap (x m k : ℕ) : 2*Shuttle.ramp x m k ≤ k*(k+1)*x := by
  induction k with
  | zero => simp [Shuttle.ramp]
  | succ k ih =>
    rw [Shuttle.ramp]
    nlinarith only [ih, min_le_right m ((k+1)*x)]


open Shuttle.Param in
theorem fees (Q : Param) (hh : 4096 ≤ Q.h) (hf : Q.fast ≤ 88*Q.h) (hu' : Q.full ≤ 160*Q.h) :
    Q.tax ≤ 238 ∧ Q.fixed+Q.slope ≤ 40600*Q.x := by
  have hc := Q.limits
  have hu := Q.up_bounds
  have hb := Q.up_fit
  have hs : Q.steep ≤ 3324 := by
    apply Range66.ceil_bound Q.jump_pos
    unfold cut Shuttle.Param.block jump x y z
    omega
  have hm : Q.mild ≤ 1158 := by
    apply Range66.ceil_bound Q.jump_pos
    unfold Shuttle.Param.block jump x y z
    omega
  have hg : Q.gain ≤ 1 := by
    have hl : 32764 ≤ Q.jump := by unfold jump x y z; omega
    apply Range66.ceil_bound (by omega : 0 < Q.jump-1)
    omega
  have ht : Q.tax ≤ 238 := by
    apply Range66.ceil_bound (by decide : 0 < 14)
    omega
  have hd := Q.down_bounds
  have ha : Q.slope ≤ 65*Q.x := by
    have := Q.sizes
    unfold Param.slope down x y z; omega
  refine ⟨ht,?_⟩
  have h₁ := Nat.mul_le_mul_right (Q.pivot-Q.tailLog) (Nat.sub_le_sub_right hs (16*197))
  have h₂ := Nat.mul_le_mul_right ((Q.peak-Q.tailLog)-(Q.pivot-Q.tailLog)) hm
  have h₃ := Nat.mul_le_mul_right (Q.peak-Q.tailLog) hg
  have h₄ := ramp_cap Q.jump (Q.pivot-Q.tailLog) 16
  rw [fixed,fee,exactFee]
  unfold peak pivot wide cut jump tailLog Shuttle.Param.block init x y z at *
  omega

theorem level (h r : ℕ) (hh : 4096 ≤ h) (hr : √(3*((h:ℝ)+5)) ≤ 2^r)
    (hr' : 100*(r:ℝ) ≤ h) (hJ : (entropyBits h:ℝ) ≤ 2*r+2) :
    let Q := adaptive h r (by omega) hr
    (Q.slope:ℝ) ≤ coefficient*Q.x+20*r+8*entropyBits h+1675 ∧
    Shuttle.offset Q ≤ 40600*Q.x := by
  let Q := adaptive h r (by omega) hr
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
  have hd : (4096:ℝ) ≤ h := by exact_mod_cast hh
  have hx : (Q.x:ℝ)+4 = 8*h := by
    exact_mod_cast (show Q.x+4 = 8*h by change 2*(4*h-2)+4 = 8*h; omega)
  have he := congrArg (coefficient * ·) hx
  have had : 2*a*(r:ℝ) ≤ 20*r := mul_le_mul_of_nonneg_right
    (by linarith [comp_price.2] : 2*a ≤ 20) (by positivity)
  have hprice := mul_le_mul_of_nonneg_right comp_price.2 (Nat.cast_nonneg (α := ℝ) h)
  have hf' : Q.fast ≤ 88*h := by
    have : (Q.fast:ℝ) ≤ 88*h := by
      linarith only [hf,short_upper h,hJ,hr',hprice,comp_price.2,hd,had]
    exact_mod_cast this
  have hu' : Q.full ≤ 160*h := by
    have : (Q.full:ℝ) ≤ 160*h := by linarith only [hu,hprice,comp_price.2,hd]
    exact_mod_cast this
  obtain ⟨ht,ho⟩ := fees Q hh hf' hu'
  have hq : (Q.slope:ℝ) ≤ 2*Q.fast+Q.full+3*Q.polar+239 := by
    exact_mod_cast (show Q.slope ≤ 2*Q.fast+Q.full+3*Q.polar+239 by
      have := Q.sizes
      unfold Param.slope Param.down
      omega)
  refine ⟨?_,?_⟩
  · change (Q.slope:ℝ) ≤ coefficient*Q.x+20*r+8*entropyBits h+1675
    unfold coefficient at he ⊢
    linarith only [short_upper h,hf,hu,hp,hq,he,had,comp_price.2,ord_price.2]
  · change Shuttle.offset Q ≤ 40600*Q.x
    unfold Shuttle.offset
    exact_mod_cast ho

private theorem log_lower_at {L : ℝ} (k : ℕ) (hl : (2:ℝ)^k ≤ 1+L) :
    (k:ℝ) ≤ Real.logb 2 (1+L) := by
  have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hl
  rw [Real.logb_pow] at he
  simpa using he

private theorem scale_log {L s : ℝ} (n : ℕ) (hL : 0 ≤ L)
    (he : s^2 = L*(1+Real.logb 2 (1+L)/128))
    (hs : (2:ℝ)^n*(1+(n:ℝ)/128) ≤ s^2) : (n:ℝ) ≤ Real.logb 2 (1+L) := by
  by_contra! h
  have hi : 1+L < (2:ℝ)^n := lt_of_not_ge (fun h' => not_lt_of_ge (log_lower_at n h') h)
  have ha := mul_le_mul_of_nonneg_left h.le hL
  have hb := mul_lt_mul_of_pos_right (by linarith only [hi] : L < (2:ℝ)^n)
    (by positivity : (0:ℝ) < 1+(n:ℝ)/128)
  linarith only [ha,hb,he,hs]


private theorem large (hn : 1 ≤ n) (hL : 0 ≤ Real.logb 2 n)
    (hs : 210000 ≤ scale (Real.logb 2 n)) :
    Achieved n (coefficient*Real.logb 2 n+16050*scale (Real.logb 2 n)) := by
  let L := Real.logb 2 n
  let s := scale L
  let k := Real.logb 2 (1+L)
  change 210000 ≤ s at hs
  have hk : 0 ≤ k := Real.logb_nonneg (by norm_num) (by linarith)
  have hsq : s^2 = L*(1+k/128) := Real.sq_sqrt (by positivity)
  have hk' : 35 ≤ k := by
    simpa only [Nat.cast_ofNat] using scale_log 35 hL hsq
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 210000) hs 2))
  have hs₀ : 0 ≤ s := by linarith only [hs]
  let m := ⌈s/41+1/2⌉₊
  let r := ⌈65*k/256-7/4⌉₊
  have hmu : (m:ℝ) < s/41+1/2+1 := Nat.ceil_lt_add_one (by positivity)
  have hml : s/41+1/2 ≤ (m:ℝ) := Nat.le_ceil _
  have hru : (r:ℝ) < 65*k/256-7/4+1 := Nat.ceil_lt_add_one (by linarith only [hk'])
  have hrl : 65*k/256-7/4 ≤ (r:ℝ) := Nat.le_ceil _
  have hm : 4096 ≤ m := by exact_mod_cast (by linarith only [hs,hml] : (4096:ℝ) ≤ m)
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
  let Q := adaptive m r (by omega) hr
  have hx : 0 < (Q.x:ℝ) := by exact_mod_cast Q.x_pos
  have he : (Q.x:ℝ)+4 = 8*(m:ℝ) := by
    exact_mod_cast (show Q.x+4 = 8*m by change 2*(4*m-2)+4 = 8*m; omega)
  have hx₁ : 8*s/41 ≤ (Q.x:ℝ) := by linarith only [he,hml]
  have hx₂ : (Q.x:ℝ) ≤ 8*s/41+8 := by linarith only [he,hmu]
  have hrs : 100*(r:ℝ) ≤ m := by
    have ht : 1+(s+1)/262144 > 0 := by positivity
    have hi : 1+L ≤ ((2:ℝ)^18*(1+(s+1)/262144))^2 := by
      nlinarith only [hsq,hs₀,mul_nonneg hL hk]
    have hj := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hi
    rw [Real.logb_pow,Real.logb_mul (by positivity) ht.ne',Real.logb_pow] at hj
    norm_num at hj
    change k ≤ 2*(18+Real.logb 2 (1+(s+1)/262144)) at hj
    linarith only [hj,log_upper ((s+1)/262144) (by positivity),hs,hru,hml]
  have hh : (Q.slope:ℝ) ≤ coefficient*Q.x+20*r+8*entropyBits m+1675 ∧
      Shuttle.offset Q ≤ 40600*Q.x := level m r hm hr hrs hJ
  have ht : (Q.slope:ℝ) ≤ coefficient*Q.x+1570*(1+k/128) := by
    linarith only [hh.1,hru,hJ,hk']
  have hc : Shuttle.slope Q * L ≤ coefficient*L + 8047*s := by
    rw [Shuttle.slope,div_mul_eq_mul_div,div_le_iff₀ hx]
    linarith only [mul_le_mul_of_nonneg_right ht hL,
      mul_le_mul_of_nonneg_right hx₁ hs₀,hsq,mul_nonneg hx.le hs₀]
  change Achieved n (coefficient*L+16050*s)
  rcases lt_or_ge (63*(Q.x:ℝ)) L with h|h
  · apply (Shuttle.at_log Q h).weaken
    change Shuttle.slope Q*L+Shuttle.offset Q ≤ _
    linarith only [hc,hh.2,hx₂,hs]
  apply (achieved_584 n hn).weaken
  change 584/3*L ≤ _
  have hp : 0 ≤ coefficient := by linarith [coefficient_interval.1]
  linarith only [h,hx₂,hs,mul_nonneg hp hL]

private theorem small (hn : 1 ≤ n) (s : ℝ) (hs₀ : 0 ≤ s) (hs : s ≤ 730)
    (he : s^2 = Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128)) :
    Achieved n (coefficient*Real.logb 2 n+16050*s) := by
  let L := Real.logb 2 n
  let k := Real.logb 2 (1+L)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hk : 0 ≤ k := Real.logb_nonneg (by norm_num) (by linarith)
  change s^2 = L*(1+k/128) at he
  have hβ := mul_le_mul_of_nonneg_right
    (by linarith only [coefficient_interval.1] : 66-coefficient ≤ 2132/1000) hL
  apply (Range66.sqrt_66 hn).weaken
  change 66*L+15500*√L ≤ coefficient*L+16050*s
  rcases le_total s 250 with h|h
  · have hh : L ≤ s^2 := by linarith only [he,mul_nonneg hL hk]
    have hw := Real.sqrt_le_iff.mpr ⟨hs₀,hh⟩
    linarith only [hw,hβ,hh,hs₀,mul_le_mul_of_nonneg_right h hs₀]
  rcases le_total s 300 with h'|h'
  · have hk' : 15 ≤ k := by
      simpa only [Nat.cast_ofNat] using scale_log 15 hL he
        (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 250) h 2))
    have hh : 143*L ≤ 128*s^2 := by
      linarith only [he,mul_le_mul_of_nonneg_left hk' hL]
    have hw : √L ≤ 947/1000*s := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by linarith only [hh,sq_nonneg s]⟩
    linarith only [hw,hβ,hh,hs₀,mul_le_mul_of_nonneg_right h' hs₀]
  have hk' : 16 ≤ k := by
    simpa only [Nat.cast_ofNat] using scale_log 16 hL he
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 300) h' 2))
  have hh : 144*L ≤ 128*s^2 := by
    linarith only [he,mul_le_mul_of_nonneg_left hk' hL]
  have hw : √L ≤ 943/1000*s := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [hh,sq_nonneg s]⟩
  linarith only [hw,hβ,hh,hs₀,mul_le_mul_of_nonneg_right hs hs₀]

/-- The sign of the quadratic coefficient is checked explicitly. -/
def endpoint (Q : Param) (k t : ℕ) : Prop :=
  128*1000*Q.slope*t^2 + (128+k)*1000*Q.x*(Q.fixed+Q.slope) ≤
  128*63868*Q.x*t^2 + (128+k)*1000*Q.x*16050*t

def Fits (Q : Param) (k l u : ℕ) : Prop :=
  Shuttle.Grouped.Pays Q Q.slope Q.x (Q.fixed+Q.slope) 0 ∧
  63868*Q.x ≤ 1000*Q.slope ∧
  2^k*(128+k) ≤ 128*l^2 ∧ endpoint Q k l ∧ endpoint Q k u

instance (Q : Param) (k l u : ℕ) : Decidable (Fits Q k l u) := by
  unfold Fits endpoint; infer_instance

private theorem chord {a b c l u s : ℝ} (ha : 0 ≤ a) (hl : l ≤ s) (hu : s ≤ u)
    (h₁ : a*l^2+b ≤ c*l) (h₂ : a*u^2+b ≤ c*u) : a*s^2+b ≤ c*s := by
  rcases (hl.trans hu).eq_or_lt with h|h
  · rwa [le_antisymm (hu.trans_eq h.symm) hl]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
  linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hl),
    mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hl))
      (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h.le))]

theorem patch (Q : Param) (k l u : ℕ) (ok : Fits Q k l u)
    (hn : 1 ≤ n) (hL : 0 ≤ Real.logb 2 n) {s : ℝ}
    (he : s^2 = Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128))
    (hl : (l:ℝ) ≤ s) (hu : s ≤ u) :
    Achieved n (coefficient*Real.logb 2 n+16050*s) := by
  obtain ⟨hpay,hpos,hlog,h₁,h₂⟩ := ok
  let L := Real.logb 2 n
  have hlg : (2:ℝ)^k*(128+(k:ℝ)) ≤ 128*(l:ℝ)^2 := by exact_mod_cast hlog
  have hk := scale_log k hL he (by
    linarith only [hlg,pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) l) hl 2])
  have hl' : (128+k)*L ≤ 128*s^2 := by
    linarith only [he,mul_le_mul_of_nonneg_left hk hL]
  let d := 1000*(Q.slope:ℝ)-63868*Q.x
  let z := (128+(k:ℝ))*1000*Q.x
  have hd : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hpos)
  have hw (j : ℕ) (hj : endpoint Q k j) :
      128*d*(j:ℝ)^2 + z*((Q.fixed:ℝ)+Q.slope) ≤ z*16050*j := by
    have hr : 128*1000*(Q.slope:ℝ)*j^2+(128+k)*1000*Q.x*((Q.fixed:ℝ)+Q.slope) ≤
        128*63868*Q.x*(j:ℝ)^2+(128+k)*1000*Q.x*16050*j := by
      unfold endpoint at hj
      exact_mod_cast hj
    unfold z d; linarith only [hr]
  have hh := chord (mul_nonneg (by norm_num) hd) hl hu (hw l h₁) (hw u h₂)
  have hi : d*L+1000*Q.x*((Q.fixed:ℝ)+Q.slope) ≤ 1000*Q.x*16050*s := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 128+k)
    unfold z at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hl' hd]
  apply (Shuttle.Grouped.all_sizes Q Q.slope Q.x (Q.fixed+Q.slope) hpay hn).weaken
  have hx : (0:ℝ) < Q.x := by exact_mod_cast Q.x_pos
  have he' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (by linarith only [coefficient_interval.1] : 63868/1000 ≤ coefficient) hL) hx.le
  rw [Nat.cast_add,div_mul_eq_mul_div,← le_sub_iff_add_le,div_le_iff₀ hx]
  unfold d at hi
  linarith only [hi,he']

def mid18 : Param := schedule 18 1790 3062 1128 128 782 (by decide)
def mid34 : Param := schedule 34 3225 5606 2071 128 880 (by decide)
def mid74 : Param := schedule 74 6808 11967 4429 128 1010 (by decide)
def mid127 : Param := schedule 127 11552 20395 7553 128 1105 (by decide)
def mid169 : Param := schedule 169 15262 27074 10029 128 1156 (by decide)
def mid206 : Param := schedule 206 18503 32957 12210 128 1192 (by decide)
def mid265 : Param := schedule 265 23673 42339 15688 128 1237 (by decide)
def mid359 : Param := schedule 359 31904 57287 21229 128 1292 (by decide)
def mid505 : Param := schedule 505 44688 80504 29835 128 1355 (by decide)
def mid741 : Param := schedule 741 65353 118033 43747 128 1425 (by decide)
def mid1113 : Param := schedule 1113 97925 177188 65676 128 1500 (by decide)
def mid1728 : Param := schedule 1728 151766 274985 101929 128 1581 (by decide)
def mid2699 : Param := schedule 2699 236775 429392 159167 128 1663 (by decide)
def mid4197 : Param := schedule 4197 367919 667603 247471 128 1744 (by decide)

theorem bound (hn : 1 ≤ n) :
    Achieved n (coefficient*Real.logb 2 n +
      16050*√(Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128))) := by
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hk : 0 ≤ Real.logb 2 (1+Real.logb 2 n) := Real.logb_nonneg (by norm_num) (by linarith)
  let s := scale (Real.logb 2 n)
  have he : s^2 = Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128) :=
    Real.sq_sqrt (by positivity)
  rcases le_total s 730 with h|h₀
  · exact small hn s (Real.sqrt_nonneg _) h he
  rcases le_total s 1155 with h|h₀
  · exact patch mid18 18 730 1155
      (by decide +kernel) hn hL he (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h)
  rcases le_total s 2397 with h|h₀
  · exact patch mid34 20 1155 2397
      (by decide +kernel) hn hL he (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h)
  rcases le_total s 4702 with h|h₀
  · exact patch mid74 22 2397 4702
      (by decide +kernel) hn hL he (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h)
  rcases le_total s 6354 with h|h₀
  · exact patch mid127 24 4702 6354
      (by decide +kernel) hn hL he (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h)
  rcases le_total s 7739 with h|h₀
  · exact patch mid169 25 6354 7739
      (by decide +kernel) hn hL he (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h)
  rcases le_total s 9551 with h|h₀
  · exact patch mid206 25 7739 9551
      (by decide +kernel) hn hL he (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h)
  rcases le_total s 12686 with h|h₀
  · exact patch mid265 26 9551 12686
      (by decide +kernel) hn hL he (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h)
  rcases le_total s 17329 with h|h₀
  · exact patch mid359 26 12686 17329
      (by decide +kernel) hn hL he (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h)
  rcases le_total s 25065 with h|h₀
  · exact patch mid505 27 17329 25065
      (by decide +kernel) hn hL he (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h)
  rcases le_total s 37067 with h|h₀
  · exact patch mid741 28 25065 37067
      (by decide +kernel) hn hL he (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h)
  rcases le_total s 56793 with h|h₀
  · exact patch mid1113 30 37067 56793
      (by decide +kernel) hn hL he (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h)
  rcases le_total s 88791 with h|h₀
  · exact patch mid1728 31 56793 88791
      (by decide +kernel) hn hL he (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h)
  rcases le_total s 138536 with h|h₀
  · exact patch mid2699 32 88791 138536
      (by decide +kernel) hn hL he (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h)
  rcases le_total s 210000 with h|h₀
  · exact patch mid4197 33 138536 210000
      (by decide +kernel) hn hL he (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h)
  exact large hn hL h₀

end Envelope
end
end AKS701.Separated
