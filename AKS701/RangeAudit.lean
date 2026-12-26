import AKS701.Pulse.Bound
import AKS701.Band.Bound
import AKS701.Ranges
import AKS701.Frontier

/-!
# Pointwise, finite-prefix and eventual depth certificates

This entry point derives actual networks for all sufficiently large n at
coefficient 66 plus any positive slack. It does not infer eventual
boundedness from a real limsup. The joint table below uses literal
integer widths and has its own physical comparator interpretation.
-/
namespace AKS701.Range66
open SortingDepth Filter
universe u
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {n : ℕ}

def chooseParam (ε : ℝ) : Pulse.Param := Pulse.standard (⌈358/ε⌉₊+8) (by omega)

def logCut (ε : ℝ) : ℝ :=
  max (63*((chooseParam ε).x:ℝ)+1) (2*Pulse.offset (chooseParam ε)/ε)

theorem epsilon_66 (ε : ℝ) (hε : 0 < ε) (hn : logCut ε ≤ Real.logb 2 n) :
    Achieved n ((66+ε)*Real.logb 2 n) := by
  let Q := chooseParam ε
  have hx : (0:ℝ) < Q.x := by exact_mod_cast Q.x_pos
  have hy : 8*(⌈358/ε⌉₊:ℝ) ≤ Q.x := by
    exact_mod_cast (by change 8*⌈358/ε⌉₊ ≤ 2*(4*(⌈358/ε⌉₊+8)-2); omega : 8*⌈358/ε⌉₊ ≤ Q.x)
  have hh := (div_le_iff₀ hε).mp (Nat.le_ceil (358/ε))
  have hs : Pulse.slope Q ≤ 66+ε/2 := by
    rw [Pulse.slope,div_le_iff₀ hx]
    have ha : (Q.slope:ℝ) ≤ 66*Q.x+1065+Q.tax := by exact_mod_cast Q.slope_le
    linarith [show (Q.tax:ℝ) ≤ 365 by exact_mod_cast Q.tax_le,
      mul_le_mul_of_nonneg_right hy hε.le]
  change max (63*(Q.x:ℝ)+1) (2*Pulse.offset Q/ε) ≤ _ at hn
  obtain ⟨hl,hr⟩ := max_le_iff.mp hn
  apply (Pulse.at_log Q (n := n) (by linarith)).weaken
  have := (div_le_iff₀ hε).mp hr
  linarith [mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ Real.logb 2 n)]

theorem eventual_networks_66 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Achieved n ((66+ε)*Real.logb 2 n) := by
  have h : Tendsto (fun n : ℕ => Real.logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (logCut ε))] with n hn
  exact epsilon_66 ε hε hn

theorem eventual_66 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (minimum n:ℝ) ≤ (66+ε)*Real.logb 2 n := by
  filter_upwards [eventual_networks_66 ε hε] with n hn
  exact hn.minimum

theorem verified_66 (ε : ℝ) (hε : 0 < ε) (hn : logCut ε ≤ Real.logb 2 n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ (66+ε)*Real.logb 2 n ∧
      (∀ layer ∈ L, (∀ p ∈ layer, p.1 < p.2) ∧
        layer.Pairwise fun p q =>
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∀ (α : Type u) [LinearOrder α] (v : Fin n → α),
        let y := L.flatten.foldl (fun x p k =>
          if k = p.1 then min (x p.1) (x p.2)
          else if k = p.2 then max (x p.1) (x p.2)
          else x k) v
        (∀ i j, i ≤ j → y i ≤ y j) ∧
          ∃ π : Equiv.Perm (Fin n), ∀ i, y i = v (π i) :=
  Achieved.wires.{u} (epsilon_66 ε hε hn)

theorem log_threshold {k n : ℕ} (h : 2^k ≤ n) :
    (k : ℝ) ≤ Real.logb 2 n := by
  have hpow : (2:ℝ)^k ≤ (n:ℝ) := by exact_mod_cast h
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity) hpow
  rw [Real.logb_pow] at hl
  norm_num at hl
  exact hl

/-!
Two short transitions outside the main high-precision regime. The
all-width constant follows by using the negative offset before 9570.
-/

private theorem band194 : Relay.Band.Fits ⟨5,by decide⟩ 25 33 194 9570 11440 240 286 := by decide
private theorem band190a : Relay.Band.Fits ⟨5,by decide⟩ 25 33 190 9934 11440 249 286 := by decide
private theorem band190b : Relay.Band.Fits ⟨5,by decide⟩ 25 34 190 10418 56280 261 1407 := by decide

theorem log190 (h : 9934 ≤ Real.logb 2 n) : Achieved n (190*Real.logb 2 n) := by
  have ht : ((11531:ℕ):ℝ) ≤ Real.logb 2 n →
      Achieved n (((190:ℕ):ℝ)*Real.logb 2 n) := by
    intro hl
    have hh : 11531 ≤ Real.logb 2 n := by simpa only [Nat.cast_ofNat] using hl
    apply (Relay.Band.at_180 hh).weaken
    push_cast; linarith
  have h₂ := Relay.Band.bridge band190b (k := 11531) (by decide) ht
  have h₁ := Relay.Band.bridge band190a (k := 10418) (by decide) h₂
  simpa only [Nat.cast_ofNat] using h₁ (by simpa only [Nat.cast_ofNat] using h)

theorem log194 (h : 9570 ≤ Real.logb 2 n) : Achieved n (194*Real.logb 2 n) := by
  have ht : ((9934:ℕ):ℝ) ≤ Real.logb 2 n →
      Achieved n (((194:ℕ):ℝ)*Real.logb 2 n) := by
    intro hl
    have hh : 9934 ≤ Real.logb 2 n := by simpa only [Nat.cast_ofNat] using hl
    apply (log190 hh).weaken
    push_cast; linarith
  have h₁ := Relay.Band.bridge band194 (k := 9934) (by decide) ht
  simpa only [Nat.cast_ofNat] using h₁ (by simpa only [Nat.cast_ofNat] using h)

theorem depth_194 (h : 2^9570 ≤ n) : Achieved n (194*Real.logb 2 n) :=
  log194 (by simpa only [Nat.cast_ofNat] using log_threshold h)

theorem depth_190 (h : 2^9934 ≤ n) : Achieved n (190*Real.logb 2 n) :=
  log190 (by simpa only [Nat.cast_ofNat] using log_threshold h)

/-- The exact rational number 3889/20 equals 194.45. -/
theorem uniform_3889 (hn : 1 ≤ n) : (minimum n:ℝ) ≤ 3889/20*Real.logb 2 n := by
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  rcases le_total (9570:ℝ) (Real.logb 2 n) with h|h
  · exact (log194 h).minimum.trans (by linarith)
  by_cases hh : 2285 ≤ n
  · exact (minimum_offset_584 n hh).trans (by linarith)
  exact (minimum_15 n hn (by omega)).trans (by linarith)

theorem depth_180 (h : 2^11531 ≤ n) : Achieved n (180*Real.logb 2 n) :=
  Relay.Band.at_180 (by simpa only [Nat.cast_ofNat] using log_threshold h)

theorem depth_150 (h : 2^16925 ≤ n) : Achieved n (150*Real.logb 2 n) :=
  Relay.Band.at_150 (by simpa only [Nat.cast_ofNat] using log_threshold h)

theorem depth_120 (h : 2^31763 ≤ n) : Achieved n (120*Real.logb 2 n) :=
  Relay.Band.at_120 (by simpa only [Nat.cast_ofNat] using log_threshold h)

theorem depth_100 (h : 2^80498 ≤ n) : Achieved n (100*Real.logb 2 n) :=
  Relay.Band.at_100 (by simpa only [Nat.cast_ofNat] using log_threshold h)

theorem depth_99 (h : 2^85350 ≤ n) : Achieved n (99*Real.logb 2 n) :=
  Relay.Band.at_99 (by simpa only [Nat.cast_ofNat] using log_threshold h)

theorem depth_95 (h : 2^118033 ≤ n) : Achieved n (95*Real.logb 2 n) :=
  Relay.Band.at_95 (by simpa only [Nat.cast_ofNat] using log_threshold h)

theorem depth_90 (h : 2^174018 ≤ n) : Achieved n (90*Real.logb 2 n) :=
  Relay.Band.at_90 (by simpa only [Nat.cast_ofNat] using log_threshold h)

theorem depth_85 (h : 2^291924 ≤ n) : Achieved n (85*Real.logb 2 n) :=
  Relay.Band.at_85 (by simpa only [Nat.cast_ofNat] using log_threshold h)

theorem depth_84 (h : 2^338121 ≤ n) : Achieved n (84*Real.logb 2 n) :=
  Relay.Band.at_84 (by simpa only [Nat.cast_ofNat] using log_threshold h)

theorem depth_80 (h : 2^603800 ≤ n) : Achieved n (80*Real.logb 2 n) :=
  Relay.Band.at_80 (by simpa only [Nat.cast_ofNat] using log_threshold h)

theorem depth_75 (h : 2^1917608 ≤ n) : Achieved n (75*Real.logb 2 n) :=
  Relay.Band.at_75 (by simpa only [Nat.cast_ofNat] using log_threshold h)

theorem depth_70 (h : 2^14715327 ≤ n) : Achieved n (70*Real.logb 2 n) :=
  Pulse.at_70 (by simpa only [Nat.cast_ofNat] using log_threshold h)

theorem depth_68 (h : 2^57234837 ≤ n) : Achieved n (68*Real.logb 2 n) :=
  Pulse.at_68 (by simpa only [Nat.cast_ofNat] using log_threshold h)

theorem depth_67 (h : 2^225716890 ≤ n) : Achieved n (67*Real.logb 2 n) :=
  Pulse.at_67 (by simpa only [Nat.cast_ofNat] using log_threshold h)

/-!
A continuous bound for all widths, not just the listed coefficients.
Use the secant of a quadratic on each middle interval. For large widths
choose h by rounding in units of sqrt(log₂ n). All certificate endpoints
in this section are for s = sqrt(log₂ n), not for log₂ n.
-/

private def Patch (x a b l u : ℕ) : Prop :=
  l < u ∧ 63*x < l^2 ∧ 66*x ≤ a ∧
  a*l^2 + b*x ≤ 66*x*l^2 + 15500*x*l ∧
  a*u^2 + b*x ≤ 66*x*u^2 + 15500*x*u

private instance (x a b l u : ℕ) : Decidable (Patch x a b l u) := by
  unfold Patch; infer_instance

private theorem chord {x a b l u : ℕ} (hx : 0 < x) (hp : Patch x a b l u)
    {L : ℝ} (hL : 0 ≤ L) (hl : l ≤ Real.sqrt L) (hu : Real.sqrt L ≤ u) :
    63*(x:ℝ) < L ∧ (a:ℝ)/x*L+b ≤ 66*L+15500*Real.sqrt L := by
  obtain ⟨hlu,hx',ha,h₁,h₂⟩ := hp
  let s := Real.sqrt L
  have hsq : s^2 = L := Real.sq_sqrt hL
  have hl' : (l:ℝ) ≤ s := hl
  have hu' : s ≤ (u:ℝ) := hu
  have he : 63*(x:ℝ) < (l:ℝ)^2 := by exact_mod_cast hx'
  refine ⟨he.trans_le ?_,?_⟩
  · rw [← hsq]; exact pow_le_pow_left₀ (by positivity) hl' 2
  have hm : (l:ℝ) < u := by exact_mod_cast hlu
  have hc : 66*(x:ℝ) ≤ a := by exact_mod_cast ha
  let f (t : ℝ) := (a:ℝ)*t^2+b*(x:ℝ) - (66*(x:ℝ)*t^2+15500*x*t)
  have fl : f l ≤ 0 := by unfold f; apply sub_nonpos.mpr; exact_mod_cast h₁
  have fu : f u ≤ 0 := by unfold f; apply sub_nonpos.mpr; exact_mod_cast h₂
  have hf : f s ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr hm)
    have h₃ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu') fl
    have h₄ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl') fu
    have h₅ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hm.le))
      (mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hu'))
    unfold f at *
    linarith only [h₃,h₄,h₅]
  unfold f at hf
  rw [hsq] at hf
  rw [← le_sub_iff_add_le, div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast hx : (0:ℝ)<x)]
  change _ ≤ (66*L+15500*s-b)*(x:ℝ)
  linarith only [hf]

private theorem relayPatch (Z : Relay.Param) {l u : ℕ}
    (hp : Patch Z.x Z.slope (Z.fixed+Z.slope) l u) (hL : 0 ≤ Real.logb 2 n)
    (hl : (l:ℝ) ≤ Real.sqrt (Real.logb 2 n)) (hu : Real.sqrt (Real.logb 2 n) ≤ (u:ℝ)) :
    Achieved n (66*Real.logb 2 n+15500*Real.sqrt (Real.logb 2 n)) := by
  obtain ⟨hs,hc⟩ := chord Z.x_pos hp hL hl hu
  rw [Nat.cast_add] at hc
  exact (Relay.at_log Z hs).weaken hc

private theorem pulsePatch (Z : Pulse.Param) {l u : ℕ}
    (hp : Patch Z.x Z.slope (Z.fixed+Z.slope) l u) (hL : 0 ≤ Real.logb 2 n)
    (hl : (l:ℝ) ≤ Real.sqrt (Real.logb 2 n)) (hu : Real.sqrt (Real.logb 2 n) ≤ (u:ℝ)) :
    Achieved n (66*Real.logb 2 n+15500*Real.sqrt (Real.logb 2 n)) := by
  obtain ⟨hs,hc⟩ := chord Z.x_pos hp hL hl hu
  rw [Nat.cast_add] at hc
  exact (Pulse.at_log Z hs).weaken hc

theorem ceil_bound {a b c : ℕ} (hb : 0 < b) (h : a ≤ c*b) :
    Pulse.ceiling a b ≤ c := by
  have := (Pulse.ceiling_spec a hb).2
  by_contra! he
  have hh := Nat.mul_le_mul_right b (show c+1 ≤ Pulse.ceiling a b from he)
  rw [Nat.succ_mul] at hh; omega

theorem ramp_cap (x m k : ℕ) : 2*Pulse.ramp x m k ≤ k*(k+1)*x := by
  induction k with
  | zero => simp [Pulse.ramp]
  | succ k ih =>
    rw [Pulse.ramp]
    nlinarith only [ih, min_le_right m ((k+1)*x)]

open Pulse.Param in
private theorem uniform_fees (Z : Pulse.Param) (hh : 128 ≤ Z.h)
    (hstandard : Z.card = Pulse.Heights.standard Z.h) :
    Z.slope ≤ 66*Z.x+1317 ∧ Z.fixed+Z.slope ≤ 44000*Z.x := by
  have hf : Z.fast = 93*Z.h+196 := by rw [fast,hstandard]; rfl
  have hu : Z.full = 165*Z.h+207 := by rw [full,hstandard]; rfl
  have hp : Z.polar = 59*Z.h+67 := by rw [polar,hstandard]; rfl
  have hb : Z.bias = 36*Z.h+6 := by rw [bias,hu,hf]; omega
  have hd : Z.down = 152*Z.h+263 := by rw [down,hf,hp]; omega
  have hv : Z.up = 224*Z.h+275 := by rw [up,hd,hb]; omega
  have hs : Z.steep ≤ 3510 := by
    apply ceil_bound Z.jump_pos
    rw [hv,cut,hf]
    unfold Pulse.Param.block jump x y z; omega
  have hm : Z.mild ≤ 1175 := by
    apply ceil_bound Z.jump_pos
    rw [hv,hp]
    unfold Pulse.Param.block jump x y z; omega
  have hg : Z.gain ≤ 4 := by
    have hl : 1020 ≤ Z.jump := by unfold jump x y z; omega
    apply ceil_bound (by omega : 0 < Z.jump-1)
    omega
  have ht : Z.tax ≤ 252 := by
    apply ceil_bound (by decide : 0 < 14)
    omega
  have ha : Z.slope ≤ 66*Z.x+1317 := by have := Z.slope_le; omega
  refine ⟨ha,?_⟩
  have h₁ := Nat.mul_le_mul_right (Z.pivot-Z.tailLog) (Nat.sub_le_sub_right hs (17*197))
  have h₂ := Nat.mul_le_mul_right ((Z.peak-Z.tailLog)-(Z.pivot-Z.tailLog)) hm
  have h₃ := Nat.mul_le_mul_right (Z.peak-Z.tailLog) hg
  have h₄ := ramp_cap Z.jump (Z.pivot-Z.tailLog) 17
  rw [fixed,fee,exactFee]
  unfold peak pivot wide cut jump tailLog Pulse.Param.block init x y z at *
  omega

private theorem uniform_tail (hL : 0 ≤ Real.logb 2 n) (hs : 5900 ≤ Real.sqrt (Real.logb 2 n)) :
    Achieved n (66*Real.logb 2 n+15500*Real.sqrt (Real.logb 2 n)) := by
  let s := Real.sqrt (Real.logb 2 n)
  change 5900 ≤ s at hs
  have hs₀ : 0 ≤ s := by linarith
  have hsq : s^2 = Real.logb 2 n := Real.sq_sqrt hL
  let m := ⌈s/46+1/2⌉₊
  have hu : (m:ℝ) < s/46+1/2+1 := Nat.ceil_lt_add_one (by positivity)
  have hl : s/46+1/2 ≤ (m:ℝ) := Nat.le_ceil _
  have hm : 128 ≤ m := by exact_mod_cast (by linarith : (128:ℝ) ≤ m)
  let Q : Pulse.Param := Pulse.standard m (by omega)
  have he : (Q.x:ℝ)+4 = 8*(m:ℝ) := by
    exact_mod_cast (show Q.x+4 = 8*m from by change 2*(4*m-2)+4 = 8*m; omega)
  have hx : 0 < (Q.x:ℝ) := by exact_mod_cast Q.x_pos
  have hx₁ : 8*s/46 ≤ (Q.x:ℝ) := by linarith
  have hx₂ : (Q.x:ℝ) ≤ 8*s/46+8 := by linarith
  obtain ⟨ha,hb⟩ := uniform_fees Q hm rfl
  have hf : Pulse.offset Q ≤ 44000*Q.x := by unfold Pulse.offset; exact_mod_cast hb
  have ht : (Q.slope:ℝ) ≤ 66*Q.x+1317 := by exact_mod_cast ha
  have hcut : 63*(Q.x:ℝ) < Real.logb 2 n := by
    linarith only [hx₂,hs,hsq,mul_le_mul_of_nonneg_right hs hs₀]
  apply (Pulse.at_log Q hcut).weaken
  have hc : Pulse.slope Q*Real.logb 2 n ≤ 66*Real.logb 2 n + 7580*s := by
    rw [Pulse.slope,div_mul_eq_mul_div,div_le_iff₀ hx]
    linarith only [mul_le_mul_of_nonneg_right ht hL,
      mul_le_mul_of_nonneg_right hx₁ hs₀,hsq,hL]
  change _ ≤ 66*Real.logb 2 n+15500*s
  linarith only [hc,hf,hx₂,hs]

/-- A single square-root remainder valid for every positive integer width. -/
theorem sqrt_66 (hn : 1 ≤ n) :
    Achieved n (66*Real.logb 2 n+15500*Real.sqrt (Real.logb 2 n)) := by
  let s := Real.sqrt (Real.logb 2 n)
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have he : s^2 = Real.logb 2 n := Real.sq_sqrt hL
  rcases le_total s 120 with h|h
  · apply (achieved_584 n hn).weaken
    change _ ≤ 66*Real.logb 2 n+15500*s
    linarith only [he,hs,mul_le_mul_of_nonneg_right h hs]
  rcases le_total s 130 with h'|h'
  · have hv : 11531 ≤ Real.logb 2 n := by linarith only [he,h,mul_le_mul_of_nonneg_right h hs]
    apply (Relay.Band.at_180 hv).weaken
    change _ ≤ 66*Real.logb 2 n+15500*s
    linarith only [he,hs,mul_le_mul_of_nonneg_right h' hs]
  rcases le_total s 450 with e|e
  · exact relayPatch ⟨5,by decide⟩ (l := 130) (u := 450) (by decide) hL
      (by simpa only [Nat.cast_ofNat] using h') (by simpa only [Nat.cast_ofNat] using e)
  rcases le_total s 1500 with f|f
  · exact relayPatch ⟨16,by decide⟩ (l := 450) (u := 1500) (by decide) hL
      (by simpa only [Nat.cast_ofNat] using e) (by simpa only [Nat.cast_ofNat] using f)
  rcases le_total s 2800 with g|g
  · exact relayPatch ⟨32,by decide⟩ (l := 1500) (u := 2800) (by decide) hL
      (by simpa only [Nat.cast_ofNat] using f) (by simpa only [Nat.cast_ofNat] using g)
  rcases le_total s 3000 with i|i
  · exact pulsePatch (Pulse.standard 63 (by decide)) (l := 2800) (u := 3000) (by decide) hL
      (by simpa only [Nat.cast_ofNat] using g) (by simpa only [Nat.cast_ofNat] using i)
  rcases le_total s 3500 with j|j
  · exact pulsePatch (Pulse.standard 70 (by decide)) (l := 3000) (u := 3500) (by decide) hL
      (by simpa only [Nat.cast_ofNat] using i) (by simpa only [Nat.cast_ofNat] using j)
  rcases le_total s 4400 with k|k
  · exact pulsePatch (Pulse.standard 85 (by decide)) (l := 3500) (u := 4400) (by decide) hL
      (by simpa only [Nat.cast_ofNat] using j) (by simpa only [Nat.cast_ofNat] using k)
  rcases le_total s 5900 with t|t
  · exact pulsePatch (Pulse.standard 110 (by decide)) (l := 4400) (u := 5900) (by decide) hL
      (by simpa only [Nat.cast_ofNat] using k) (by simpa only [Nat.cast_ofNat] using t)
  exact uniform_tail hL t

theorem by_slack (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε)
    (h : (15500/ε)^2 ≤ Real.logb 2 n) :
    Achieved n ((66+ε)*Real.logb 2 n) := by
  apply (sqrt_66 hn).weaken
  have hl : 0 ≤ Real.logb 2 n := le_trans (sq_nonneg _) h
  have hm := (div_le_iff₀ hε).mp (Real.le_sqrt_of_sq_le h)
  have ht := mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg (Real.logb 2 n))
  rw [mul_right_comm, Real.mul_self_sqrt hl] at ht
  linarith

/-- The elementary column family covers a finite prefix for every real
coefficient obtained by casting a natural number at least 15. -/
theorem column_prefix (hn : 1 ≤ n) (c : ℕ) (hc : 15 ≤ c) (hu : n ≤ 2^(2*c-2)) :
    (minimum n:ℝ) ≤ c*Real.logb 2 n := by
  by_cases hs : n ≤ 2^28
  · apply (minimum_15 n hn hs).trans
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  let b := Nat.clog 2 n
  have hb : 28 < b := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (not_le.mp hs)
  have hh : b ≤ 2*c-2 := Nat.clog_le_of_le_pow hu
  have hp : b*(b+1)+4*c ≤ 2*(c*b)+b+4 := by
    nlinarith [show b+2 ≤ 2*c by omega]
  have hd : (column n).depth ≤ A b := column_depth_le_budget n
  rw [A_eq] at hd
  have he : (column n).depth ≤ c*(b-1) := by rw [Nat.mul_sub,mul_one]; omega
  apply Achieved.minimum
  refine ⟨column n,column_sorts n,?_⟩
  have hr : ((column n).depth:ℝ) ≤ c*((b-1:ℕ):ℝ) := by exact_mod_cast he
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one] at hr
  have hx := log_lower (k := 1) (by decide : 1 < 2) (by decide) (show 1 < n by omega)
  norm_num at hx
  exact hr.trans (mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg _))

theorem prefix85 (hn : 1 ≤ n) (hu : n ≤ 2^168) :
    (minimum n:ℝ) ≤ 85*Real.logb 2 n := by
  simpa only [Nat.cast_ofNat] using column_prefix hn 85 (by decide) hu

/-- This form uses only wire pairs and the usual compare-exchange semantics. -/
theorem verified_sqrt_66 (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      (L.length : ℝ) ≤ 66*Real.logb 2 n+15500*Real.sqrt (Real.logb 2 n) ∧
      (∀ layer ∈ L, (∀ p ∈ layer, p.1 < p.2) ∧
        layer.Pairwise fun p q =>
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∀ (α : Type u) [LinearOrder α] (v : Fin n → α),
        let y := L.flatten.foldl (fun x p k =>
          if k = p.1 then min (x p.1) (x p.2)
          else if k = p.2 then max (x p.1) (x p.2)
          else x k) v
        (∀ i j, i ≤ j → y i ≤ y j) ∧
          ∃ π : Equiv.Perm (Fin n), ∀ i, y i = v (π i) :=
  Achieved.wires.{u} (sqrt_66 hn)

/-- Every applicable clause holds for the same network. Each endpoint is inclusive. -/
def Table (n : ℕ) (d : ℝ) : Prop :=
  (n ≤ 2^28 → d ≤ 15*Real.logb 2 n) ∧
  (n ≤ 2^168 → d ≤ 85*Real.logb 2 n) ∧
  (n ≤ 2^196 → d ≤ 99*Real.logb 2 n) ∧
  (∀ c : ℕ, 15 ≤ c → n ≤ 2^(2*c-2) → d ≤ c*Real.logb 2 n) ∧
  (d ≤ 66*Real.logb 2 n + 15500*Real.sqrt (Real.logb 2 n)) ∧
  (d ≤ 3889/20*Real.logb 2 n) ∧
  (d ≤ 584/3*Real.logb 2 n) ∧
  (2285 ≤ n → d ≤ 584/3*Real.logb 2 n - 2097) ∧
  (2^9570 ≤ n → d ≤ 194*Real.logb 2 n) ∧
  (2^9934 ≤ n → d ≤ 190*Real.logb 2 n) ∧
  (2^11531 ≤ n → d ≤ 180*Real.logb 2 n) ∧
  (2^16925 ≤ n → d ≤ 150*Real.logb 2 n) ∧
  (2^31763 ≤ n → d ≤ 120*Real.logb 2 n) ∧
  (2^80498 ≤ n → d ≤ 100*Real.logb 2 n) ∧
  (2^85350 ≤ n → d ≤ 99*Real.logb 2 n) ∧
  (2^118033 ≤ n → d ≤ 95*Real.logb 2 n) ∧
  (2^174018 ≤ n → d ≤ 90*Real.logb 2 n) ∧
  (2^291924 ≤ n → d ≤ 85*Real.logb 2 n) ∧
  (2^338121 ≤ n → d ≤ 84*Real.logb 2 n) ∧
  (2^603800 ≤ n → d ≤ 80*Real.logb 2 n) ∧
  (2^1917608 ≤ n → d ≤ 75*Real.logb 2 n) ∧
  (2^14715327 ≤ n → d ≤ 70*Real.logb 2 n) ∧
  (2^57234837 ≤ n → d ≤ 68*Real.logb 2 n) ∧
  (2^225716890 ≤ n → d ≤ 67*Real.logb 2 n)

theorem rows (hn : 1 ≤ n) {d : ℝ} (hd : d ≤ (minimum n:ℝ)) : Table n d :=
  ⟨fun hu => hd.trans (minimum_15 n hn hu),
   fun hu => hd.trans (prefix85 hn hu),
   fun hu => hd.trans (minimum_99 n hn hu),
   fun c hc hu => hd.trans (column_prefix hn c hc hu),
   hd.trans (sqrt_66 hn).minimum,
   hd.trans (uniform_3889 hn),
   hd.trans (minimum_584 n hn),
   fun h => hd.trans (minimum_offset_584 n h),
   fun h => hd.trans (depth_194 h).minimum,
   fun h => hd.trans (depth_190 h).minimum,
   fun h => hd.trans (depth_180 h).minimum,
   fun h => hd.trans (depth_150 h).minimum,
   fun h => hd.trans (depth_120 h).minimum,
   fun h => hd.trans (depth_100 h).minimum,
   fun h => hd.trans (depth_99 h).minimum,
   fun h => hd.trans (depth_95 h).minimum,
   fun h => hd.trans (depth_90 h).minimum,
   fun h => hd.trans (depth_85 h).minimum,
   fun h => hd.trans (depth_84 h).minimum,
   fun h => hd.trans (depth_80 h).minimum,
   fun h => hd.trans (depth_75 h).minimum,
   fun h => hd.trans (depth_70 h).minimum,
   fun h => hd.trans (depth_68 h).minimum,
   fun h => hd.trans (depth_67 h).minimum⟩

theorem all_rows (n : ℕ) (hn : 1 ≤ n) : Table n (minimum n:ℝ) := rows hn le_rfl

/-- For each positive width there is one fixed list of layers meeting
every applicable row simultaneously. The list is chosen before the
ordered key type and input. The output is a sorted permutation. -/
theorem same_wiring (n : ℕ) (hn : 1 ≤ n) :
    ∃ L : List (List (Fin n × Fin n)),
      Table n (L.length : ℝ) ∧
      (∀ layer ∈ L, (∀ p ∈ layer, p.1 < p.2) ∧
        layer.Pairwise fun p q =>
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∀ (α : Type u) [LinearOrder α] (v : Fin n → α),
        let y := L.flatten.foldl (fun x p k =>
          if k = p.1 then min (x p.1) (x p.2)
          else if k = p.2 then max (x p.1) (x p.2)
          else x k) v
        (∀ i j, i ≤ j → y i ≤ y j) ∧
          ∃ π : Equiv.Perm (Fin n), ∀ i, y i = v (π i) := by
  classical
  obtain ⟨S, hs, he⟩ := Nat.find_spec (exists_sorting_depth n)
  have hd : S.depth = minimum n := he
  have ha : Achieved n (minimum n : ℝ) := ⟨S, hs, by rw [hd]⟩
  obtain ⟨L, hl, disjoint, sorts⟩ := Achieved.wires.{u} ha
  exact ⟨L, rows hn hl, disjoint, sorts⟩

end
end AKS701.Range66

/-! Automatic dependency guards. A changed axiom list makes the build fail. -/

/-- info: 'AKS701.Range66.log190' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.log190

/-- info: 'AKS701.Range66.log194' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.log194

/-- info: 'AKS701.Range66.depth_194' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_194

/-- info: 'AKS701.Range66.depth_190' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_190

/-- info: 'AKS701.Range66.uniform_3889' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.uniform_3889

/-- info: 'AKS701.Range66.sqrt_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.sqrt_66

/-- info: 'AKS701.Range66.by_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.by_slack

/-- info: 'AKS701.Range66.column_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.column_prefix

/-- info: 'AKS701.Range66.prefix85' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.prefix85

/-- info: 'AKS701.Range66.verified_sqrt_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.verified_sqrt_66

/-- info: 'AKS701.Range66.epsilon_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.epsilon_66

/-- info: 'AKS701.Range66.eventual_networks_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.eventual_networks_66

/-- info: 'AKS701.Range66.eventual_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.eventual_66

/-- info: 'AKS701.Range66.verified_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.verified_66

/-- info: 'AKS701.Range66.log_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.log_threshold

/-- info: 'AKS701.Range66.depth_180' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_180

/-- info: 'AKS701.Range66.depth_150' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_150

/-- info: 'AKS701.Range66.depth_120' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_120

/-- info: 'AKS701.Range66.depth_100' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_100

/-- info: 'AKS701.Range66.depth_99' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_99

/-- info: 'AKS701.Range66.depth_95' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_95

/-- info: 'AKS701.Range66.depth_90' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_90

/-- info: 'AKS701.Range66.depth_85' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_85

/-- info: 'AKS701.Range66.depth_84' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_84

/-- info: 'AKS701.Range66.depth_80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_80

/-- info: 'AKS701.Range66.depth_75' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_75

/-- info: 'AKS701.Range66.depth_70' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_70

/-- info: 'AKS701.Range66.depth_68' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_68

/-- info: 'AKS701.Range66.depth_67' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.depth_67

/-- info: 'AKS701.Range66.all_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.all_rows

/-- info: 'AKS701.Range66.same_wiring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Range66.same_wiring

/-- info: 'AKS701.minimum_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.minimum_15

/-- info: 'AKS701.minimum_99' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.minimum_99

/-- info: 'AKS701.minimum_584' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.minimum_584

/-- info: 'AKS701.minimum_offset_584' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.minimum_offset_584

/-- info: 'AKS701.Pulse.limsup_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Pulse.limsup_66

/-- info: 'AKS701.Pulse.network_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Pulse.network_power

/-- info: 'AKS701.Pulse.Param.slope_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Pulse.Param.slope_eq

/-- info: 'AKS701.Pulse.Param.tax_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Pulse.Param.tax_le

/-- info: 'AKS701.Relay.network_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Relay.network_power

/-- info: 'AKS701.Relay.Band.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Relay.Band.interval

/-- info: 'AKS701.Relay.Band.bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Relay.Band.bridge

/-- info: 'AKS701.Relay.Band.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Relay.Band.power

/-- info: 'AKS701.Relay.Band.evolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Relay.Band.evolve

/-- info: 'AKS701.Relay.Band.receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Relay.Band.receive

/-- info: 'AKS701.Relay.Band.finish_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Relay.Band.finish_time

/-- info: 'AKS701.Circuit.merge_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Circuit.merge_many

/-- info: 'AKS701.Achieved.wires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Achieved.wires

/-- info: 'AKS701.Law.Cert.compression_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.Cert.compression_test

/-- info: 'AKS701.Law.PolarCheck.ordering_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.PolarCheck.ordering_test

/-- info: 'AKS701.Law.Cert.checked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AKS701.Law.Cert.checked

/-- info: 'AKS701.Law.PolarCheck.checked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AKS701.Law.PolarCheck.checked
