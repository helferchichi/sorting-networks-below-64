import AKS701.Pulse.Finish
import AKS701.CertCover
import AKS701.PolarData
import AKS701.Pulse.Grouped

/-! ## Pulse: Bound -/

/-! Close the local premises and handle all positive integral widths
beyond the stated logarithmic cutoff, including nonpowers. -/
namespace AKS701.Pulse
open SortingDepth Filter
noncomputable section
set_option maxHeartbeats 1700000
variable {n : ℕ}

theorem tests_valid : Tests := ⟨Law.Cert.compression_test,Law.PolarCheck.ordering_test⟩

theorem network_power (Z : Param) {d : ℕ} (hd : 64 ≤ d) :
    ∃ S : ComparatorNetwork (Z.b^d), ComparatorNetwork.Sorts.{0} S ∧
      S.depth ≤ Z.slope*d+Z.fixed := power tests_valid hd

def slope (Z : Param) : ℝ := (Z.slope:ℝ)/Z.x
def offset (Z : Param) : ℝ := (Z.fixed:ℝ)+Z.slope

theorem arbitrary (Z : Param) (hn : Z.b^63 < n) :
    Achieved n (slope Z * Real.logb 2 n + offset Z) := by
  have hn1 : 1 < n := lt_of_le_of_lt (Nat.one_le_pow _ _ (Nat.zero_lt_of_lt Z.b_gt)) hn
  let d := Nat.clog Z.b n
  have hd : 64 ≤ d := (Nat.lt_clog_iff_pow_lt Z.b_gt).mpr hn
  have hle : n ≤ Z.b^d := Nat.le_pow_clog Z.b_gt n
  obtain ⟨S,hs,hD⟩ := power (Z := Z) tests_valid hd
  let T := S.restrictWires n hle
  refine ⟨T,restrictWires_sorts _ _ _ (hs Bool),?_⟩
  have hc : T.depth ≤ Z.slope*d+Z.fixed :=
    (restrictWires_depth_le _ _ _).trans hD
  have hr : (T.depth:ℝ) ≤ (Z.slope:ℝ)*d+Z.fixed := by exact_mod_cast hc
  have hp : (0:ℝ) < Z.x := by exact_mod_cast Z.x_pos
  have hg := mul_le_mul_of_nonneg_left (log_lower Z.b_gt (k := Z.x) rfl hn1).le
    (show 0 ≤ slope Z by unfold slope; positivity)
  have hw : slope Z * ((Z.x:ℝ)*((d:ℝ)-1)) = (Z.slope:ℝ)*((d:ℝ)-1) := by
    unfold slope; field_simp
  change slope Z * ((Z.x:ℝ)*((d:ℝ)-1)) ≤ _ at hg
  rw [hw] at hg
  unfold offset; linarith

def certificate (Z : Param) :
    UpperBoundCertificate (slope Z) (offset Z) where
  threshold := Z.b^63+1
  network _ hn := arbitrary Z hn

theorem at_log (Z : Param) (hn : 63*(Z.x:ℝ) < Real.logb 2 n) :
    Achieved n (slope Z * Real.logb 2 n + offset Z) := by
  apply arbitrary Z
  by_contra! he
  have hp : 0 < n := by
    by_contra! h
    have hx : n = 0 := by omega
    rw [hx, Nat.cast_zero,Real.logb_zero] at hn
    exact (not_lt_of_ge (by positivity)) hn
  have hw : (n:ℝ) ≤ 2^(Z.x*63) := by
    have hk : n ≤ 2^(Z.x*63) := by rw [pow_mul]; exact he
    exact_mod_cast hk
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hw
  rw [← Real.rpow_natCast,Real.logb_rpow (by norm_num) (by norm_num),Nat.cast_mul] at hh
  norm_num at hh; linarith


/-- Layers saved relative to the ungrouped base price, including
the one layer of possible parity slack on upward edges. -/
def Param.saving (Z : Param) :=
  2*(93*Z.h+196-Z.fast) + (165*Z.h+207-Z.full) + 3*(59*Z.h+67-Z.polar) +
    (Z.full+Z.polar+1-Z.up)

theorem Param.slope_eq (Z : Param) :
    Z.slope + Z.saving = 66*Z.x+1065+Z.tax := by
  have := Z.limits
  have := Z.sizes
  have := Z.base
  unfold Param.saving Param.slope Param.down Param.x Param.y Param.z
  omega

theorem Param.slope_le (Z : Param) : Z.slope ≤ 66*Z.x+1065+Z.tax := by
  have := Z.slope_eq; omega

theorem limsup_66 :
    limsup (fun n : ℕ => (minimum n:ℝ) / Real.logb 2 n) atTop ≤ 66 := by
  let R := limsup (fun n : ℕ => (minimum n:ℝ) / Real.logb 2 n) atTop
  by_contra! h
  change 66 < R at h
  obtain ⟨m,hm⟩ := exists_nat_gt (1430/(R-66))
  let Q : Param := standard (m+8) (by omega)
  have hh : R ≤ slope Q := (certificate Q).limsup_bound
  have hpos : (0:ℝ) < Q.x := by exact_mod_cast Q.x_pos
  have he : (m:ℝ) ≤ Q.x := by
    exact_mod_cast (by change m ≤ 2*(4*(m+8)-2); omega : m ≤ Q.x)
  have hlim := (div_lt_iff₀ (by linarith : 0 < R-66)).mp (hm.trans_le he)
  have hmul := (le_div_iff₀ hpos).mp hh
  have ha : (Q.slope:ℝ) ≤ 66*Q.x+1065+Q.tax := by exact_mod_cast Q.slope_le
  linarith [show (Q.tax:ℝ) ≤ 365 by exact_mod_cast Q.tax_le]

def Fits (Z : Param) (c L : ℕ) : Prop :=
  63*Z.x < L ∧ Z.slope ≤ c*Z.x ∧ Z.x*(Z.fixed+Z.slope)+Z.slope*L ≤ c*Z.x*L

instance (Z : Param) (c L : ℕ) : Decidable (Fits Z c L) := by unfold Fits; infer_instance

theorem reaches (Z : Param) {c L : ℕ} (hc : Fits Z c L) (h : (L:ℝ) ≤ Real.logb 2 n) :
    Achieved n ((c:ℝ)*Real.logb 2 n) := by
  obtain ⟨h₁,h₂,h₃⟩ := hc
  have hp : 63*(Z.x:ℝ) < L := by exact_mod_cast h₁
  apply (at_log Z (n := n) (hp.trans_le h)).weaken
  have hs : (Z.slope:ℝ) ≤ c*(Z.x:ℝ) := by exact_mod_cast h₂
  have ht : (Z.x:ℝ)*(Z.fixed+Z.slope:ℝ)+Z.slope*(L:ℝ) ≤ c*(Z.x:ℝ)*(L:ℝ) := by exact_mod_cast h₃
  have hx : (0:ℝ) < Z.x := by exact_mod_cast Z.x_pos
  unfold slope offset
  rw [← le_sub_iff_add_le,div_mul_eq_mul_div,div_le_iff₀ hx]
  linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]

end
end AKS701.Pulse

/-! ## Pulse: Thresholds -/

/-!
Explicit affine thresholds, using only natural number comparisons.
No evaluation of huge powers and no numerical rounding in the proof.
-/
namespace AKS701.Pulse
open SortingDepth
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {n : ℕ}

theorem fit_180 : Fits (standard 8 (by decide)) 180 47912 := by decide

theorem at_180 (h : 47912 ≤ Real.logb 2 n) : Achieved n (180*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_180 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_150 : Fits (standard 8 (by decide)) 150 71558 := by decide

theorem at_150 (h : 71558 ≤ Real.logb 2 n) : Achieved n (150*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_150 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_120 : Fits (standard 10 (by decide)) 120 137693 := by decide

theorem at_120 (h : 137693 ≤ Real.logb 2 n) : Achieved n (120*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_120 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_100 : Fits (standard 13 (by decide)) 100 288379 := by decide

theorem at_100 (h : 288379 ≤ Real.logb 2 n) : Achieved n (100*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_100 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_99 : Fits (standard 13 (by decide)) 99 303244 := by decide

theorem at_99 (h : 303244 ≤ Real.logb 2 n) : Achieved n (99*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_99 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_95 : Fits (standard 15 (by decide)) 95 376469 := by decide

theorem at_95 (h : 376469 ≤ Real.logb 2 n) : Achieved n (95*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_95 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_90 : Fits (standard 17 (by decide)) 90 520931 := by decide

theorem at_90 (h : 520931 ≤ Real.logb 2 n) : Achieved n (90*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_90 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_85 : Fits (standard 21 (by decide)) 85 785518 := by decide

theorem at_85 (h : 785518 ≤ Real.logb 2 n) : Achieved n (85*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_85 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_84 : Fits (standard 21 (by decide)) 84 865483 := by decide

theorem at_84 (h : 865483 ≤ Real.logb 2 n) : Achieved n (84*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_84 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_80 : Fits (standard 27 (by decide)) 80 1363196 := by decide

theorem at_80 (h : 1363196 ≤ Real.logb 2 n) : Achieved n (80*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_80 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_75 : Fits (standard 39 (by decide)) 75 3100641 := by decide

theorem at_75 (h : 3100641 ≤ Real.logb 2 n) : Achieved n (75*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_75 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_70 : Fits (standard 85 (by decide)) 70 14715327 := by decide

theorem at_70 (h : 14715327 ≤ Real.logb 2 n) : Achieved n (70*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_70 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_68 : Fits (standard 166 (by decide)) 68 57234837 := by decide

theorem at_68 (h : 57234837 ≤ Real.logb 2 n) : Achieved n (68*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_68 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_67 : Fits (standard 329 (by decide)) 67 225716890 := by decide

theorem at_67 (h : 225716890 ≤ Real.logb 2 n) : Achieved n (67*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_67 (by simpa only [Nat.cast_ofNat] using h)

end AKS701.Pulse

/-! ## Pulse: Payment -/

/-!
# From grouped heights to bounds for every integral width

The target is (a/b)·log₂(n) + c, valid from log₂(n) = k. Test the
slope, the price at k, and either the large-packet entry condition
or an independent payment for the short prefix. All these tests are
on natural numbers. The transfer below treats L as real, not integral.
-/
namespace AKS701.Pulse.Grouped
open SortingDepth
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {n : ℕ}

def Pays (Z : Param) (a b c k : ℕ) : Prop :=
  0 < b ∧ b*Z.slope ≤ a*Z.x ∧
  b*(Z.slope*k+(Z.fixed+Z.slope)*Z.x) ≤ a*Z.x*k+b*c*Z.x ∧
  (63*Z.x < k ∨ 196*(63*Z.x) ≤ c)

instance (Z : Param) (a b c k : ℕ) : Decidable (Pays Z a b c k) := by
  unfold Pays; infer_instance

theorem pay (Z : Param) (a b c k : ℕ) (ok : Pays Z a b c k)
    (hn : 1 ≤ n) (hk : (k:ℝ) ≤ Real.logb 2 n) :
    Achieved n ((a:ℝ)/b*Real.logb 2 n+c) := by
  obtain ⟨hb,hs,ht,hw⟩ := ok
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hx : (0:ℝ) < Z.x := by exact_mod_cast Z.x_pos
  have hL : 0 ≤ Real.logb 2 n := (Nat.cast_nonneg k).trans hk
  rcases lt_or_ge (63*(Z.x:ℝ)) (Real.logb 2 n) with hl|hl
  · have hs' : (b:ℝ)*Z.slope ≤ a*Z.x := by exact_mod_cast hs
    have ht' : (b:ℝ)*(Z.slope*(k:ℝ)+(Z.fixed+Z.slope:ℝ)*Z.x) ≤
        a*(Z.x:ℝ)*k+b*(c:ℝ)*Z.x := by exact_mod_cast ht
    have hv := mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hk)
    apply (at_log Z hl).weaken
    unfold slope offset
    field_simp
    linarith only [ht',hv]
  · have hsmall : (k:ℝ) ≤ 63*Z.x := hk.trans hl
    have he : 196*(63*Z.x) ≤ c := hw.resolve_left (not_lt.mpr (by exact_mod_cast hsmall))
    have he' : 196*(63*(Z.x:ℝ)) ≤ c := by exact_mod_cast he
    apply (achieved_584 n hn).weaken
    have ha : 0 ≤ (a:ℝ)/b*Real.logb 2 n := by positivity
    linarith only [hl,hL,he',ha]

theorem all_sizes (Z : Param) (a b c : ℕ) (ok : Pays Z a b c 0) (hn : 1 ≤ n) :
    Achieved n ((a:ℝ)/b*Real.logb 2 n+c) := by
  apply pay Z a b c 0 ok hn
  rw [Nat.cast_zero]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)

theorem from_power (Z : Param) (a b k : ℕ) (ok : Pays Z a b 0 k) (hn : 2^k ≤ n) :
    Achieved n ((a:ℝ)/b*Real.logb 2 n) := by
  have hn' : 1 ≤ n := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans hn
  have hp : (2:ℝ)^k ≤ n := by exact_mod_cast hn
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hp
  rw [Real.logb_pow] at hl
  have hk : (k:ℝ) ≤ Real.logb 2 n := by simpa using hl
  simpa only [Nat.cast_zero,add_zero] using pay Z a b 0 k ok hn' hk

end AKS701.Pulse.Grouped
