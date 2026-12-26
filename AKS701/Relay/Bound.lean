import AKS701.Relay.Finish
import AKS701.CertCover
import AKS701.PolarData

/-! ## Relay: Bound -/

/-! Close the local premises and handle all positive integral widths
beyond the stated logarithmic cutoff, including nonpowers. -/
namespace AKS701.Relay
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
end AKS701.Relay

/-! ## Relay: Thresholds -/

/-!
Explicit affine thresholds, using only natural number comparisons.
No evaluation of huge powers and no numerical rounding in the proof.
-/
namespace AKS701.Relay
open SortingDepth
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {n : ℕ}

theorem fit_180 : Fits ⟨5,by decide⟩ 180 17318 := by decide

theorem at_180 (h : 17318 ≤ Real.logb 2 n) : Achieved n (180*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_180 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_150 : Fits ⟨5,by decide⟩ 150 25999 := by decide

theorem at_150 (h : 25999 ≤ Real.logb 2 n) : Achieved n (150*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_150 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_120 : Fits ⟨5,by decide⟩ 120 52127 := by decide

theorem at_120 (h : 52127 ≤ Real.logb 2 n) : Achieved n (120*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_120 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_100 : Fits ⟨7,by decide⟩ 100 120994 := by decide

theorem at_100 (h : 120994 ≤ Real.logb 2 n) : Achieved n (100*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_100 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_99 : Fits ⟨8,by decide⟩ 99 128402 := by decide

theorem at_99 (h : 128402 ≤ Real.logb 2 n) : Achieved n (99*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_99 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_95 : Fits ⟨8,by decide⟩ 95 164524 := by decide

theorem at_95 (h : 164524 ≤ Real.logb 2 n) : Achieved n (95*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_95 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_90 : Fits ⟨10,by decide⟩ 90 240842 := by decide

theorem at_90 (h : 240842 ≤ Real.logb 2 n) : Achieved n (90*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_90 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_85 : Fits ⟨12,by decide⟩ 85 392192 := by decide

theorem at_85 (h : 392192 ≤ Real.logb 2 n) : Achieved n (85*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_85 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_84 : Fits ⟨12,by decide⟩ 84 439730 := by decide

theorem at_84 (h : 439730 ≤ Real.logb 2 n) : Achieved n (84*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_84 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_80 : Fits ⟨15,by decide⟩ 80 763011 := by decide

theorem at_80 (h : 763011 ≤ Real.logb 2 n) : Achieved n (80*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_80 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_75 : Fits ⟨22,by decide⟩ 75 2131365 := by decide

theorem at_75 (h : 2131365 ≤ Real.logb 2 n) : Achieved n (75*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    reaches _ (n := n) fit_75 (by simpa only [Nat.cast_ofNat] using h)

end AKS701.Relay
