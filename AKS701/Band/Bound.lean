import AKS701.Band.Finish
import AKS701.Relay.Bound

/-! ## Band: Bound -/

/-!
# Exact integer certificates for finite intervals

The power d₀ is the last one not covered simply by the bound at the
left limit of its radix interval. For d ≤ d₀ we check the announced
cutoff K. For d ≥ d₀+1 we check the left limit at d₀+1 and the slope.
The size limit on the plan is a separate inequality, not an assumption
that the finite-interval recipe works eventually.
-/
namespace AKS701.Relay.Band
open SortingDepth
noncomputable section
set_option maxHeartbeats 1600000
variable {Z : Param} {p m c K U d₀ J d n : ℕ}

def Fits (Z : Param) (p m c K U d₀ J : ℕ) : Prop :=
  63*Z.x < K ∧ 3 ≤ p ∧ p ≤ m ∧ m ≤ 62 ∧
  28*Z.cut + J ≤ 28*(Z.x*(p+1)+2)+(p+1) ∧
  28*Z.wide + J ≤ 28*(Z.x*(m+1)+2)+(m+1) ∧
  U ≤ Z.x*J ∧
  slope Z ≤ c*Z.x ∧
  slope Z*d₀ + fixed Z p m ≤ c*K ∧
  slope Z*(d₀+1) + fixed Z p m ≤ c*Z.x*d₀

instance (Z : Param) (p m c K U d₀ J : ℕ) : Decidable (Fits Z p m c K U d₀ J) := by
  unfold Fits; infer_instance

theorem Fits.power (hf : Fits Z p m c K U d₀ J) (hd : 64 ≤ d) (hj : d ≤ J) :
    ∃ S : ComparatorNetwork (Z.b^d), ComparatorNetwork.Sorts.{0} S ∧
      S.depth ≤ slope Z*d+fixed Z p m := by
  obtain ⟨_,hp,hm,hk,ha,hb,_⟩ := hf
  letI : Plan Z d := ⟨p,m,hp,hm,by omega,by omega,by omega⟩
  exact Band.power Relay.tests_valid hd

theorem Fits.cost (hf : Fits Z p m c K U d₀ J) (hd : d₀ < d) :
    slope Z*d + fixed Z p m ≤ c*Z.x*(d-1) := by
  obtain ⟨_,_,_,_,_,_,_,hs,_,hh⟩ := hf
  have ht := Nat.mul_le_mul_right (d-1-d₀) hs
  simp only [Nat.mul_sub,mul_one] at ht
  rw [Nat.mul_succ] at hh
  rw [Nat.mul_sub _ d 1,mul_one]
  have hv := Nat.mul_le_mul_left (slope Z) (show d₀+1 ≤ d from hd)
  rw [Nat.mul_succ] at hv
  have hu := Nat.mul_le_mul_left (c*Z.x) (show d₀ ≤ d-1 by omega)
  rw [Nat.mul_sub,mul_one] at hu
  omega

theorem interval (hf : Fits Z p m c K U d₀ J)
    (hlo : (K:ℝ) ≤ Real.logb 2 n) (hhi : Real.logb 2 n ≤ (U:ℝ)) :
    Achieved n ((c:ℝ)*Real.logb 2 n) := by
  have h₁ : 63*(Z.x:ℝ) < K := by exact_mod_cast hf.1
  have hx : 63*(Z.x:ℝ) < Real.logb 2 n := h₁.trans_le hlo
  have hn : Z.b^63 < n := by
    by_contra! he
    have hp : 0 < n := by
      by_contra! h
      rw [show n = 0 by omega,Nat.cast_zero,Real.logb_zero] at hx
      exact (not_lt_of_ge (by positivity)) hx
    have hw : (n:ℝ) ≤ 2^(Z.x*63) := by
      have hk : n ≤ 2^(Z.x*63) := by rw [pow_mul]; exact he
      exact_mod_cast hk
    have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hw
    rw [← Real.rpow_natCast,Real.logb_rpow (by norm_num) (by norm_num),Nat.cast_mul] at hh
    norm_num at hh; linarith
  have hn1 : 1 < n := lt_of_le_of_lt (Nat.one_le_pow _ _ (Nat.zero_lt_of_lt Z.b_gt)) hn
  let d := Nat.clog Z.b n
  have hd : 64 ≤ d := (Nat.lt_clog_iff_pow_lt Z.b_gt).mpr hn
  have hg : (Z.x:ℝ)*((d:ℝ)-1) < Real.logb 2 n := log_lower Z.b_gt (k := Z.x) rfl hn1
  have hj : d ≤ J := by
    have hu : (U:ℝ) ≤ (Z.x:ℝ)*J := by exact_mod_cast hf.2.2.2.2.2.2.1
    by_contra! he
    have hl : (J:ℝ)+1 ≤ d := by exact_mod_cast he
    have := mul_le_mul_of_nonneg_left (show (J:ℝ) ≤ d-1 by linarith) (Nat.cast_nonneg (α := ℝ) Z.x)
    linarith
  obtain ⟨S,hs,hD⟩ := hf.power hd hj
  have hle : n ≤ Z.b^d := Nat.le_pow_clog Z.b_gt n
  let T := S.restrictWires n hle
  have hw : T.depth ≤ slope Z*d+fixed Z p m := (restrictWires_depth_le _ _ _).trans hD
  refine ⟨T,restrictWires_sorts _ _ _ (hs Bool),?_⟩
  rcases le_or_gt d d₀ with he|he
  · have hh : T.depth ≤ c*K :=
      hw.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _).trans hf.2.2.2.2.2.2.2.2.1)
    exact (show (T.depth:ℝ) ≤ c*(K:ℝ) by exact_mod_cast hh).trans
      (mul_le_mul_of_nonneg_left hlo (by positivity))
  · have hh : (T.depth:ℝ) ≤ c*(Z.x:ℝ)*((d-1:ℕ):ℝ) := by
      exact_mod_cast hw.trans (hf.cost he)
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hg.le (by positivity))

theorem bridge (hf : Fits Z p m c K U d₀ J) {k : ℕ} (hk : k ≤ U)
    (large : (k:ℝ) ≤ Real.logb 2 n → Achieved n ((c:ℝ)*Real.logb 2 n))
    (hlo : (K:ℝ) ≤ Real.logb 2 n) : Achieved n ((c:ℝ)*Real.logb 2 n) := by
  rcases le_total (k:ℝ) (Real.logb 2 n) with h|h
  · exact large h
  · exact interval hf hlo (h.trans (by exact_mod_cast hk))

end
end AKS701.Relay.Band

/-! ## Band: Thresholds -/

/-!
The finite ranges are stitched to the unconditional Relay thresholds.
Every join is an integer inequality checked by the kernel. No table
uses optimality or a numerical estimate of a logarithm.
-/
namespace AKS701.Relay.Band
open SortingDepth
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {n : ℕ}

theorem fit_85_306773 : Fits ⟨11,by decide⟩ 22 31 85 306773 463584 3487 5268 := by decide

theorem fit_85_291924 : Fits ⟨10,by decide⟩ 22 31 85 291924 325120 3650 4064 := by decide

theorem at_85 (h : 291924 ≤ Real.logb 2 n) : Achieved n (85*Real.logb 2 n) := by
  have h392192 : ((392192:ℕ):ℝ) ≤ Real.logb 2 n →
      Achieved n (((85:ℕ):ℝ)*Real.logb 2 n) := by
    simpa only [Nat.cast_ofNat] using Relay.at_85 (n := n)
  have h306773 := bridge fit_85_306773 (k := 392192) (by decide) h392192
  have h291924 := bridge fit_85_291924 (k := 306773) (by decide) h306773
  simpa only [Nat.cast_ofNat] using h291924 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_99_90913 : Fits ⟨6,by decide⟩ 25 34 99 90913 157584 1895 3283 := by decide

theorem fit_99_85350 : Fits ⟨6,by decide⟩ 24 33 99 85350 93024 1779 1938 := by decide

theorem at_99 (h : 85350 ≤ Real.logb 2 n) : Achieved n (99*Real.logb 2 n) := by
  have h128402 : ((128402:ℕ):ℝ) ≤ Real.logb 2 n →
      Achieved n (((99:ℕ):ℝ)*Real.logb 2 n) := by
    simpa only [Nat.cast_ofNat] using Relay.at_99 (n := n)
  have h90913 := bridge fit_99_90913 (k := 128402) (by decide) h128402
  have h85350 := bridge fit_99_85350 (k := 90913) (by decide) h90913
  simpa only [Nat.cast_ofNat] using h85350 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_84_340828 : Fits ⟨11,by decide⟩ 22 31 84 340828 463584 3874 5268 := by decide

theorem fit_84_338121 : Fits ⟨12,by decide⟩ 21 30 84 338121 363168 3523 3783 := by decide

theorem at_84 (h : 338121 ≤ Real.logb 2 n) : Achieved n (84*Real.logb 2 n) := by
  have h439730 : ((439730:ℕ):ℝ) ≤ Real.logb 2 n →
      Achieved n (((84:ℕ):ℝ)*Real.logb 2 n) := by
    simpa only [Nat.cast_ofNat] using Relay.at_84 (n := n)
  have h340828 := bridge fit_84_340828 (k := 439730) (by decide) h439730
  have h338121 := bridge fit_84_338121 (k := 340828) (by decide) h340828
  simpa only [Nat.cast_ofNat] using h338121 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_90_181505 : Fits ⟨8,by decide⟩ 23 33 90 181505 256000 2837 4000 := by decide

theorem fit_90_174018 : Fits ⟨8,by decide⟩ 23 32 90 174018 220736 2720 3449 := by decide

theorem at_90 (h : 174018 ≤ Real.logb 2 n) : Achieved n (90*Real.logb 2 n) := by
  have h240842 : ((240842:ℕ):ℝ) ≤ Real.logb 2 n →
      Achieved n (((90:ℕ):ℝ)*Real.logb 2 n) := by
    simpa only [Nat.cast_ofNat] using Relay.at_90 (n := n)
  have h181505 := bridge fit_90_181505 (k := 240842) (by decide) h240842
  have h174018 := bridge fit_90_174018 (k := 181505) (by decide) h181505
  simpa only [Nat.cast_ofNat] using h174018 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_95_119339 : Fits ⟨7,by decide⟩ 24 33 95 119339 201040 2132 3590 := by decide

theorem fit_95_118033 : Fits ⟨6,by decide⟩ 24 34 95 118033 119472 2460 2489 := by decide

theorem at_95 (h : 118033 ≤ Real.logb 2 n) : Achieved n (95*Real.logb 2 n) := by
  have h164524 : ((164524:ℕ):ℝ) ≤ Real.logb 2 n →
      Achieved n (((95:ℕ):ℝ)*Real.logb 2 n) := by
    simpa only [Nat.cast_ofNat] using Relay.at_95 (n := n)
  have h119339 := bridge fit_95_119339 (k := 164524) (by decide) h164524
  have h118033 := bridge fit_95_118033 (k := 119339) (by decide) h119339
  simpa only [Nat.cast_ofNat] using h118033 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_100_84402 : Fits ⟨5,by decide⟩ 26 36 100 84402 123160 2111 3079 := by decide

theorem fit_100_80498 : Fits ⟨6,by decide⟩ 24 33 100 80498 93024 1678 1938 := by decide

theorem at_100 (h : 80498 ≤ Real.logb 2 n) : Achieved n (100*Real.logb 2 n) := by
  have h120994 : ((120994:ℕ):ℝ) ≤ Real.logb 2 n →
      Achieved n (((100:ℕ):ℝ)*Real.logb 2 n) := by
    simpa only [Nat.cast_ofNat] using Relay.at_100 (n := n)
  have h84402 := bridge fit_100_84402 (k := 120994) (by decide) h120994
  have h80498 := bridge fit_100_80498 (k := 84402) (by decide) h84402
  simpa only [Nat.cast_ofNat] using h80498 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_120_31763 : Fits ⟨5,by decide⟩ 25 34 120 31763 56280 795 1407 := by decide

theorem at_120 (h : 31763 ≤ Real.logb 2 n) : Achieved n (120*Real.logb 2 n) := by
  have h52127 : ((52127:ℕ):ℝ) ≤ Real.logb 2 n →
      Achieved n (((120:ℕ):ℝ)*Real.logb 2 n) := by
    simpa only [Nat.cast_ofNat] using Relay.at_120 (n := n)
  have h31763 := bridge fit_120_31763 (k := 52127) (by decide) h52127
  simpa only [Nat.cast_ofNat] using h31763 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_150_16925 : Fits ⟨5,by decide⟩ 25 34 150 16925 56280 424 1407 := by decide

theorem at_150 (h : 16925 ≤ Real.logb 2 n) : Achieved n (150*Real.logb 2 n) := by
  have h25999 : ((25999:ℕ):ℝ) ≤ Real.logb 2 n →
      Achieved n (((150:ℕ):ℝ)*Real.logb 2 n) := by
    simpa only [Nat.cast_ofNat] using Relay.at_150 (n := n)
  have h16925 := bridge fit_150_16925 (k := 25999) (by decide) h25999
  simpa only [Nat.cast_ofNat] using h16925 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_180_11531 : Fits ⟨5,by decide⟩ 25 34 180 11531 56280 289 1407 := by decide

theorem at_180 (h : 11531 ≤ Real.logb 2 n) : Achieved n (180*Real.logb 2 n) := by
  have h17318 : ((17318:ℕ):ℝ) ≤ Real.logb 2 n →
      Achieved n (((180:ℕ):ℝ)*Real.logb 2 n) := by
    simpa only [Nat.cast_ofNat] using Relay.at_180 (n := n)
  have h11531 := bridge fit_180_11531 (k := 17318) (by decide) h17318
  simpa only [Nat.cast_ofNat] using h11531 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_80_630604 : Fits ⟨15,by decide⟩ 21 30 80 630604 806760 5256 6723 := by decide

theorem fit_80_603800 : Fits ⟨14,by decide⟩ 21 30 80 603800 643216 5392 5743 := by decide

theorem at_80 (h : 603800 ≤ Real.logb 2 n) : Achieved n (80*Real.logb 2 n) := by
  have h763011 : ((763011:ℕ):ℝ) ≤ Real.logb 2 n →
      Achieved n (((80:ℕ):ℝ)*Real.logb 2 n) := by
    simpa only [Nat.cast_ofNat] using Relay.at_80 (n := n)
  have h630604 := bridge fit_80_630604 (k := 763011) (by decide) h763011
  have h603800 := bridge fit_80_603800 (k := 630604) (by decide) h630604
  simpa only [Nat.cast_ofNat] using h603800 (by simpa only [Nat.cast_ofNat] using h)

theorem fit_75_1977702 : Fits ⟨21,by decide⟩ 21 31 75 1977702 2209872 11773 13154 := by decide

theorem fit_75_1929651 : Fits ⟨21,by decide⟩ 21 30 75 1929651 2117304 11487 12603 := by decide

theorem fit_75_1917608 : Fits ⟨20,by decide⟩ 21 31 75 1917608 1947840 11986 12174 := by decide

theorem at_75 (h : 1917608 ≤ Real.logb 2 n) : Achieved n (75*Real.logb 2 n) := by
  have h2131365 : ((2131365:ℕ):ℝ) ≤ Real.logb 2 n →
      Achieved n (((75:ℕ):ℝ)*Real.logb 2 n) := by
    simpa only [Nat.cast_ofNat] using Relay.at_75 (n := n)
  have h1977702 := bridge fit_75_1977702 (k := 2131365) (by decide) h2131365
  have h1929651 := bridge fit_75_1929651 (k := 1977702) (by decide) h1977702
  have h1917608 := bridge fit_75_1917608 (k := 1929651) (by decide) h1929651
  simpa only [Nat.cast_ofNat] using h1917608 (by simpa only [Nat.cast_ofNat] using h)

end AKS701.Relay.Band
