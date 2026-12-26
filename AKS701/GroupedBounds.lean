import AKS701.Pulse.Bound
import AKS701.RangeAudit

/-!
# Concrete schedules with the new compression potential

The heights for every entry satisfy the new sparse test. Each target has
a fixed-overhead proof for every positive width and a distinct proof
without overhead for the stated tail. The first partial cell and the
continuation are both covered, including the boundary.
-/
namespace AKS701.Grouped
open Pulse Pulse.Grouped SortingDepth Law Real
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 12000
variable {n : ℕ}

/-- Last partial radix cell: the power charge covers log widths from
e to x*d. The padded affine estimate takes over at x*d itself. -/
def CellOK (Q : Param) (a b d e : ℕ) : Prop :=
  64 ≤ d ∧ Pays Q a b 0 (Q.x*d) ∧ b*(Q.slope*d+Q.fixed) ≤ a*e

instance (Q : Param) (a b d e : ℕ) : Decidable (CellOK Q a b d e) := by
  unfold CellOK; infer_instance

theorem last_cell (Q : Param) (a b d e : ℕ) (ok : CellOK Q a b d e) (hn : 2^e ≤ n) :
    Achieved n ((a:ℝ)/b*Real.logb 2 n) := by
  obtain ⟨hd,hpay,he⟩ := ok
  rcases le_total (Q.b^d) n with hi|hi
  · rw [Param.b,← pow_mul] at hi
    exact from_power Q a b (Q.x*d) hpay hi
  obtain ⟨S,hs,hD⟩ := network_power Q hd
  let T := S.restrictWires n hi
  have hT : T.depth ≤ Q.slope*d+Q.fixed := (restrictWires_depth_le S n hi).trans hD
  have hv : b*T.depth ≤ a*e := (Nat.mul_le_mul_left b hT).trans he
  have hR : (b:ℝ)*T.depth ≤ (a:ℝ)*e := by exact_mod_cast hv
  have hb : (0:ℝ) < b := by exact_mod_cast hpay.1
  refine ⟨T,restrictWires_sorts S n hi (hs Bool),?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hb,mul_comm (T.depth:ℝ)]
  exact hR.trans (mul_le_mul_of_nonneg_left (Range66.log_threshold hn) (by positivity))

def base70 : Param := schedule 36 3458 6089 2189 128 889 (by decide)
def tail70 : Param := schedule 72 6732 11973 4311 128 1006 (by decide)

theorem affine_70 (hn : 1 ≤ n) :
    Achieved n (70*Real.logb 2 n+13245941) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base70 70 1 13245941 (by decide) hn

theorem depth_70 (hn : 2^10175887 ≤ n) :
    Achieved n (70*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail70 70 1 17791 10175887 (by decide) hn

def base68 : Param := schedule 61 5740 10175 3663 128 977 (by decide)
def tail68 : Param := schedule 126 11639 20800 7494 128 1104 (by decide)

theorem affine_68 (hn : 1 ≤ n) :
    Achieved n (68*Real.logb 2 n+21575596) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base68 68 1 21575596 (by decide) hn

theorem depth_68 (hn : 2^29620016 ≤ n) :
    Achieved n (68*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail68 68 1 29503 29620016 (by decide) hn

def base67 : Param := schedule 94 8736 15569 5608 128 1052 (by decide)
def tail67 : Param := schedule 189 17363 31097 11208 128 1176 (by decide)

theorem affine_67 (hn : 1 ≤ n) :
    Achieved n (67*Real.logb 2 n+32529519) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base67 67 1 32529519 (by decide) hn

theorem depth_67 (hn : 2^71991940 ≤ n) :
    Achieved n (67*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail67 67 1 47741 71991940 (by decide) hn

def base66 : Param := schedule 217 19908 35674 12858 128 1201 (by decide)
def tail66 : Param := schedule 432 39435 70816 25532 128 1326 (by decide)

theorem single_66 (hn : 1 ≤ n) :
    Achieved n (66*Real.logb 2 n+73413666) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base66 66 1 73413666 (by decide) hn

theorem depth_66 (hn : 2^383165098 ≤ n) :
    Achieved n (66*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail66 66 1 110999 383165098 (by decide) hn

def base65_79809197 : Param := schedule 297 27174 48750 17574 128 1258 (by decide)
def tail65_79809197 : Param := schedule 585 53331 95824 34551 128 1382 (by decide)

theorem affine_65_79809197 (hn : 1 ≤ n) :
    Achieved n (((6579809197:ℝ)/100000000)*Real.logb 2 n+100031998) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_79809197 6579809197 100000000 100031998 (by decide) hn

theorem depth_65_79809197 (hn : 2^710681876 ≤ n) :
    Achieved n (((6579809197:ℝ)/100000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_79809197 6579809197 100000000 151986 710681876 (by decide) hn

def base65_75 : Param := schedule 324 29626 53163 19166 128 1274 (by decide)
def tail65_75 : Param := schedule 639 58235 104651 37734 128 1398 (by decide)

theorem affine_65_75 (hn : 1 ≤ n) :
    Achieved n (((263:ℝ)/4)*Real.logb 2 n+109000645) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_75 263 4 109000645 (by decide) hn

theorem depth_65_75 (hn : 2^850247041 ≤ n) :
    Achieved n (((263:ℝ)/4)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_75 263 4 166455 850247041 (by decide) hn

def base65_5 : Param := schedule 639 58235 104651 37734 128 1398 (by decide)
def tail65_5 : Param := schedule 1260 114631 206155 74341 128 1522 (by decide)

theorem affine_65_5 (hn : 1 ≤ n) :
    Achieved n (((131:ℝ)/2)*Real.logb 2 n+213727466) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_5 131 2 213727466 (by decide) hn

theorem depth_65_5 (hn : 2^3270206107 ≤ n) :
    Achieved n (((131:ℝ)/2)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_5 131 2 324555 3270206107 (by decide) hn

def base65_3 : Param := schedule 2754 250302 450353 162409 128 1666 (by decide)
def tail65_3 : Param := schedule 5454 495486 891674 321568 128 1792 (by decide)

theorem affine_65_3 (hn : 1 ≤ n) :
    Achieved n (((653:ℝ)/10)*Real.logb 2 n+917060692) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_3 653 10 917060692 (by decide) hn

theorem depth_65_3 (hn : 2^60213969514 ≤ n) :
    Achieved n (((653:ℝ)/10)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_3 653 10 1380169 60213969514 (by decide) hn

def base65_25 : Param := schedule 15237 1383857 2490729 898255 128 1982 (by decide)
def tail65_25 : Param := schedule 30474 2767487 4981253 1796443 128 2110 (by decide)

theorem affine_65_25 (hn : 1 ≤ n) :
    Achieved n (((261:ℝ)/4)*Real.logb 2 n+5070049685) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_25 261 4 5070049685 (by decide) hn

theorem depth_65_25 (hn : 2^1806343041622 ≤ n) :
    Achieved n (((261:ℝ)/4)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_25 261 4 7409484 1806343041622 (by decide) hn

def base65_24 : Param := schedule 136746 12417728 22351668 8060948 128 2387 (by decide)
def tail65_24 : Param := schedule 273303 24818050 44672238 16110688 128 2515 (by decide)

theorem affine_65_24 (hn : 1 ≤ n) :
    Achieved n (((1631:ℝ)/25)*Real.logb 2 n+45474369206) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_24 1631 25 45474369206 (by decide) hn

theorem depth_65_24 (hn : 2^142366304814543 ≤ n) :
    Achieved n (((1631:ℝ)/25)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_24 1631 25 65113888 142366304814543 (by decide) hn

def base65_239 : Param := schedule 625032 56757474 102163190 36844353 128 2668 (by decide)
def tail65_239 : Param := schedule 1256310 114081873 205347099 74056828 128 2797 (by decide)

theorem affine_65_239 (hn : 1 ≤ n) :
    Achieved n (((65239:ℝ)/1000)*Real.logb 2 n+207852327467) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_239 65239 1000 207852327467 (by decide) hn

theorem depth_65_239 (hn : 2^2932680423354257 ≤ n) :
    Achieved n (((65239:ℝ)/1000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_239 65239 1000 291795178 2932680423354257 (by decide) hn

def base65_23872 : Param := schedule 34016112 3088897743 5560015621 2005176413 128 3406 (by decide)
def tail65_23872 : Param := schedule 68774076 6245160477 11241288533 4054083333 128 3536 (by decide)

theorem affine_65_23872 (hn : 1 ≤ n) :
    Achieved n (((203871:ℝ)/3125)*Real.logb 2 n+11311950627654) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_23872 203871 3125 11311950627654 (by decide) hn

theorem depth_65_23872 (hn : 2^8336432978377222854 ≤ n) :
    Achieved n (((203871:ℝ)/3125)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_23872 203871 3125 15151844860 8336432978377222854 (by decide) hn

def base65_23871454 : Param := schedule 66864688722 6071774656021 10929194380421 3941529009919 128 4806 (by decide)
def tail65_23871454 : Param := schedule 133595253828 12131369962812 21836465932636 7875151722240 128 4934 (by decide)

theorem affine_65_23871454 (hn : 1 ≤ n) :
    Achieved n (((3261935727:ℝ)/50000000)*Real.logb 2 n+22235641321044486) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_23871454 3261935727 50000000 22235641321044486 (by decide) hn

theorem depth_65_23871454 (hn : 2^29939449980733758939753813 ≤ n) :
    Achieved n (((3261935727:ℝ)/50000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_23871454 3261935727 50000000 28013205112991 29939449980733758939753813 (by decide) hn

def base65_238714537012 : Param := schedule 401900922350343 36495374181210930 65691673526179142 23691191491468439 128 6413 (by decide)
def tail65_238714537012 : Param := schedule 802454578023330 72868407260976752 131163133069757612 47302964521648754 128 6541 (by decide)

theorem affine_65_238714537012 (hn : 1 ≤ n) :
    Achieved n (((16309678634253:ℝ)/250000000000)*Real.logb 2 n+133650883999519243213) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_238714537012 16309678634253 250000000000 133650883999519243213 (by decide) hn

theorem depth_65_238714537012 (hn : 2^1001549423058436042595652933506347 ≤ n) :
    Achieved n (((16309678634253:ℝ)/250000000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_238714537012 16309678634253 250000000000 156013413482781316 1001549423058436042595652933506347 (by decide) hn

/-- The choice of schedule uses the width, never the values being sorted.
The two affine lines cross at L = 2370233901168 / 25507. -/
def early66 : Param := schedule 207 18998 34039 12269 128 1193 (by decide)

theorem switched_66 (hn : 1 ≤ n) :
    Achieved n (66*Real.logb 2 n+1869825388014/25507) := by
  rcases le_total (Real.logb 2 n) ((2370233901168:ℝ)/25507) with h|h
  · have low : Achieved n ((109089:ℝ)/1652*Real.logb 2 n+70100118) := by
      simpa only [Nat.cast_ofNat] using
        all_sizes early66 109089 1652 70100118 (by decide) hn
    exact low.weaken (by linarith only [h])
  · have high : Achieved n ((114310:ℝ)/1732*Real.logb 2 n+73413666) := by
      simpa only [Nat.cast_ofNat] using
        all_sizes base66 114310 1732 73413666 (by decide) hn
    exact high.weaken (by linarith only [h])

theorem affine_66 (hn : 1 ≤ n) : Achieved n (66*Real.logb 2 n+73306363) :=
  (switched_66 hn).weaken (by linarith)

theorem tail_price :
    tail66.x = 3452 ∧ tail66.slope = 226527 ∧ tail66.fixed = 144625976 ∧
    tail66.slope*110999+tail66.fixed+19 = 66*383165098 ∧
    tail66.slope*110999+tail66.fixed+tail66.slope+1192 = 66*(tail66.x*110999) := by decide

theorem power_66 (d : ℕ) (hd : 64 ≤ d) :
    ∃ G : ComparatorNetwork ((2^3452)^d), ComparatorNetwork.Sorts.{0} G ∧
      G.depth ≤ 226527*d+144625976 := by
  have he : tail66.b = 2^3452 := by rw [Param.b,tail_price.1]
  simpa only [he,tail_price.2.1,tail_price.2.2.1] using network_power tail66 hd

/-- The new construction meets the entire old analytic coefficient
at a fixed offset, and with zero offset on an explicit tail. -/
theorem at_previous (hn : 1 ≤ n) :
    Achieved n (previous*Real.logb 2 n+100031998) ∧
    (2^710681876 ≤ n → Achieved n (previous*Real.logb 2 n)) := by
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have h := mul_le_mul_of_nonneg_right
    (show 6579809197/100000000 ≤ previous by linarith only [gains.1]) hL
  exact ⟨(affine_65_79809197 hn).weaken (add_le_add h le_rfl),
    fun he => (depth_65_79809197 he).weaken h⟩

def cert66 : UpperBoundCertificate 66 73306363 where
  threshold := 1
  network _ hn := affine_66 hn

def finest : UpperBoundCertificate ((16309678634253:ℝ)/250000000000) 133650883999519243213 where
  threshold := 1
  network _ hn := affine_65_238714537012 hn

end
end AKS701.Grouped
