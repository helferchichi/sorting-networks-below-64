import AKS701.FineRate
import AKS701.RangeAudit

/-!
# Concrete schedules with the four compression potentials

The heights for every entry satisfy the new sparse test. Each target has
a fixed-overhead proof for every positive width and a distinct proof
without overhead for the stated tail. The first partial cell and the
continuation are both covered, including the boundary.
-/
namespace AKS701.Refined
open Loom Loom.Grouped SortingDepth Law Real
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 150000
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

def base65 : Param := schedule 8628 774789 1410472 508669 128 1877 (by decide)
def tail65 : Param := schedule 17954 1611813 2934829 1058416 128 2012 (by decide)

theorem single_65 (hn : 1 ≤ n) :
    Achieved n (65*Real.logb 2 n+2851120188) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base65 65 1 2851120188 (by decide) hn

theorem depth_65 (hn : 2^454068575416 ≤ n) :
    Achieved n (65*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail65 65 1 3161422 454068575416 (by decide) hn

/-- The switch is based solely on the log width. -/
def early65 : Param := schedule 8178 734395 1336919 482142 128 1867 (by decide)
def late65 : Param := schedule 8768 787354 1433356 516921 128 1880 (by decide)

theorem switched_65 (hn : 1 ≤ n) :
    Achieved n (65*Real.logb 2 n+263778369602195/92801) := by
  rcases le_total (Real.logb 2 n) ((11183296305764100:ℝ)/92801) with h|h
  · have low : Achieved n ((4252376:ℝ)/65420*Real.logb 2 n+2702411215) := by
      simpa only [Nat.cast_ofNat] using
        all_sizes early65 4252376 65420 2702411215 (by decide) hn
    exact low.weaken (by linarith only [h])
  · have high : Achieved n ((4559068:ℝ)/70140*Real.logb 2 n+2897388275) := by
      simpa only [Nat.cast_ofNat] using
        all_sizes late65 4559068 70140 2897388275 (by decide) hn
    exact high.weaken (by linarith only [h])

theorem affine_65 (hn : 1 ≤ n) : Achieved n (65*Real.logb 2 n+2842408699) :=
  (switched_65 hn).weaken (by linarith)

def base64_99 : Param := schedule 14508 1302540 2371572 855282 128 1973 (by decide)
def tail64_99 : Param := schedule 29282 2628460 4786418 1726177 128 2103 (by decide)

theorem single_64_99 (hn : 1 ≤ n) :
    Achieved n (((6499:ℝ)/100)*Real.logb 2 n+4792436904) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_99 6499 100 4792436904 (by decide) hn

theorem depth_64_99 (hn : 2^1175594833278 ≤ n) :
    Achieved n (((6499:ℝ)/100)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_99 6499 100 5018506 1175594833278 (by decide) hn

/-- The switch is based solely on the log width. -/
def early64_99 : Param := schedule 14424 1295000 2357842 850330 128 1972 (by decide)
def late64_99 : Param := schedule 15370 1379904 2512468 906095 128 1984 (by decide)

theorem switched_64_99 (hn : 1 ≤ n) :
    Achieved n (((6499:ℝ)/100)*Real.logb 2 n+399462436172077687/83491325) := by
  rcases le_total (Real.logb 2 n) ((1108447208479950248:ℝ)/3339653) with h|h
  · have low : Achieved n ((7499073:ℝ)/115388*Real.logb 2 n+4764688539) := by
      simpa only [Nat.cast_ofNat] using
        all_sizes early64_99 7499073 115388 4764688539 (by decide) hn
    exact low.weaken (by linarith only [h])
  · have high : Achieved n ((7990802:ℝ)/122956*Real.logb 2 n+5077199053) := by
      simpa only [Nat.cast_ofNat] using
        all_sizes late64_99 7990802 122956 5077199053 (by decide) hn
    exact high.weaken (by linarith only [h])

theorem affine_64_99 (hn : 1 ≤ n) : Achieved n (((6499:ℝ)/100)*Real.logb 2 n+4784478342) :=
  (switched_64_99 hn).weaken (by linarith)

def base64_98 : Param := schedule 37588 3373897 6144054 2215798 128 2149 (by decide)
def tail64_98 : Param := schedule 74742 6708331 12216965 4405946 128 2276 (by decide)

theorem single_64_98 (hn : 1 ≤ n) :
    Achieved n (((3249:ℝ)/50)*Real.logb 2 n+12416980133) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_98 3249 50 12416980133 (by decide) hn

theorem depth_64_98 (hn : 2^7703200409180 ≤ n) :
    Achieved n (((3249:ℝ)/50)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_98 3249 50 12883072 7703200409180 (by decide) hn

/-- The switch is based solely on the log width. -/
def early64_98 : Param := schedule 37374 3354691 6109075 2203183 128 2148 (by decide)
def late64_98 : Param := schedule 38295 3437347 6259615 2257474 128 2152 (by decide)

theorem switched_64_98 (hn : 1 ≤ n) :
    Achieved n (((3249:ℝ)/50)*Real.logb 2 n+1106828838721248053/89334975) := by
  rcases le_total (Real.logb 2 n) ((6853417471910658556:ℝ)/3573399) with h|h
  · have low : Achieved n ((19428247:ℝ)/298988*Real.logb 2 n+12346284448) := by
      simpa only [Nat.cast_ofNat] using
        all_sizes early64_98 19428247 298988 12346284448 (by decide) hn
    exact low.weaken (by linarith only [h])
  · have high : Achieved n ((19906972:ℝ)/306356*Real.logb 2 n+12645570881) := by
      simpa only [Nat.cast_ofNat] using
        all_sizes late64_98 19906972 306356 12645570881 (by decide) hn
    exact high.weaken (by linarith only [h])

theorem affine_64_98 (hn : 1 ≤ n) : Achieved n (((3249:ℝ)/50)*Real.logb 2 n+12389647378) :=
  (switched_64_98 hn).weaken (by linarith)

def base64_976 : Param := schedule 98901 8876509 16165811 5830067 128 2327 (by decide)
def tail64_976 : Param := schedule 201083 18046950 32867705 11853475 128 2458 (by decide)

theorem affine_64_976 (hn : 1 ≤ n) :
    Achieved n (((8122:ℝ)/125)*Real.logb 2 n+32651811348) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_976 8122 125 32651811348 (by decide) hn

theorem depth_64_976 (hn : 2^52864341516363 ≤ n) :
    Achieved n (((8122:ℝ)/125)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_976 8122 125 32862347 52864341516363 (by decide) hn

def base64_9753 : Param := schedule 138409 12422203 22623489 8158978 128 2389 (by decide)
def tail64_9753 : Param := schedule 261417 23461691 42729443 15410034 128 2507 (by decide)

theorem affine_64_9753 (hn : 1 ≤ n) :
    Achieved n (((649753:ℝ)/10000)*Real.logb 2 n+45695374221) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_9753 649753 10000 45695374221 (by decide) hn

theorem depth_64_9753 (hn : 2^102782028760443 ≤ n) :
    Achieved n (((649753:ℝ)/10000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_9753 649753 10000 49146683 102782028760443 (by decide) hn

def base64_97521239121585 : Param := schedule 145643 13071426 23805904 8585407 128 2399 (by decide)
def tail64_97521239121585 : Param := schedule 297557 26705119 48636613 17540409 128 2531 (by decide)

theorem affine_64_97521239121585 (hn : 1 ≤ n) :
    Achieved n (((1299504247824317:ℝ)/20000000000000)*Real.logb 2 n+48083680137) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_97521239121585 1299504247824317 20000000000000 48083680137 (by decide) hn

theorem depth_64_97521239121585 (hn : 2^113780235300317 ≤ n) :
    Achieved n (((1299504247824317:ℝ)/20000000000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_97521239121585 1299504247824317 20000000000000 47797745 113780235300317 (by decide) hn

def base64_975 : Param := schedule 166592 14951518 27230068 9820305 128 2424 (by decide)
def tail64_975 : Param := schedule 330513 29662791 54023351 19483094 128 2550 (by decide)

theorem affine_64_975 (hn : 1 ≤ n) :
    Achieved n (((2599:ℝ)/40)*Real.logb 2 n+54999991819) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_975 2599 40 54999991819 (by decide) hn

theorem depth_64_975 (hn : 2^148606881120013 ≤ n) :
    Achieved n (((2599:ℝ)/40)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_975 2599 40 56203201 148606881120013 (by decide) hn

def base64_974 : Param := schedule 510580 45823099 83455735 30097655 128 2630 (by decide)
def tail64_974 : Param := schedule 1021893 91711438 167031076 60238452 128 2759 (by decide)

theorem affine_64_974 (hn : 1 ≤ n) :
    Achieved n (((32487:ℝ)/500)*Real.logb 2 n+168567641190) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_974 32487 500 168567641190 (by decide) hn

theorem depth_64_974 (hn : 2^1380877522725485 ≤ n) :
    Achieved n (((32487:ℝ)/500)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_974 32487 500 168911790 1380877522725485 (by decide) hn

def base64_9736 : Param := schedule 2786271 250057437 455422909 164244725 128 2944 (by decide)
def tail64_9736 : Param := schedule 5605895 503107605 916297241 330455471 128 3073 (by decide)

theorem affine_64_9736 (hn : 1 ≤ n) :
    Achieved n (((81217:ℝ)/1250)*Real.logb 2 n+919887147990) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_9736 81217 1250 919887147990 (by decide) hn

theorem depth_64_9736 (hn : 2^40096243871807343 ≤ n) :
    Achieved n (((81217:ℝ)/1250)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_9736 81217 1250 894064362 40096243871807343 (by decide) hn

def base64_97351 : Param := schedule 107395868 9638357190 17554113436 6330754570 128 3618 (by decide)
def tail64_97351 : Param := schedule 213805732 19188223783 34947061939 12603386267 128 3745 (by decide)

theorem affine_64_97351 (hn : 1 ≤ n) :
    Achieved n (((6497351:ℝ)/100000)*Real.logb 2 n+35456752298796) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_97351 6497351 100000 35456752298796 (by decide) hn

theorem depth_64_97351 (hn : 2^56887494579706101117 ≤ n) :
    Achieved n (((6497351:ℝ)/100000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_97351 6497351 100000 33258869034 56887494579706101117 (by decide) hn

def base64_973508 : Param := schedule 539061447 48378644380 88110891764 31776508296 128 3916 (by decide)
def tail64_973508 : Param := schedule 1071615762 96173298623 175158176929 63169435146 128 4043 (by decide)

theorem affine_64_973508 (hn : 1 ≤ n) :
    Achieved n (((16243377:ℝ)/250000)*Real.logb 2 n+177971171022174) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_973508 16243377 250000 177971171022174 (by decide) hn

theorem depth_64_973508 (hn : 2^1399027150248865628648 ≤ n) :
    Achieved n (((16243377:ℝ)/250000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_973508 16243377 250000 163191322921 1399027150248865628648 (by decide) hn

def base64_97350749 : Param := schedule 238585771234 21412134164350 38997418817356 14064116002560 128 5041 (by decide)
def tail64_97350749 : Param := schedule 472801321412 42432058184469 77280514479513 27870616911034 128 5168 (by decide)

theorem affine_64_97350749 (hn : 1 ≤ n) :
    Achieved n (((6497350749:ℝ)/100000000)*Real.logb 2 n+78769107759369136) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_97350749 6497350749 100000000 78769107759369136 (by decide) hn

theorem depth_64_97350749 (hn : 2^256486524578029015445923743 ≤ n) :
    Achieved n (((6497350749:ℝ)/100000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_97350749 6497350749 100000000 67810334109346 256486524578029015445923743 (by decide) hn

def base64_973507488763 : Param := schedule 1921442202762895 172441877067573862 314064354829452334 113264868612973768 128 6702 (by decide)
def tail64_973507488763 : Param := schedule 3875144015243956 347778927169895891 633401620547723928 228431371556129176 128 6832 (by decide)

theorem affine_64_973507488763 (hn : 1 ≤ n) :
    Achieved n (((64973507488763:ℝ)/1000000000000)*Real.logb 2 n+634364267160895439010) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_973507488763 64973507488763 1000000000000 634364267160895439010 (by decide) hn

theorem depth_64_973507488763 (hn : 2^15082546280955785795146048840413902 ≤ n) :
    Achieved n (((64973507488763:ℝ)/1000000000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_973507488763 64973507488763 1000000000000 486515669534616007 15082546280955785795146048840413902 (by decide) hn

def base64_97350748876284 : Param := schedule 36224878486339177 3251040303864872694 5921043617251766726 2135378361303982218 128 7244 (by decide)
def tail64_97350748876284 : Param := schedule 71919794016091027 6454518517712782081 11755463513110937855 4239516550740554898 128 7371 (by decide)

theorem affine_64_97350748876284 (hn : 1 ≤ n) :
    Achieved n (((1624337687219071:ℝ)/25000000000000)*Real.logb 2 n+11959645968500023395474) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_97350748876284 1624337687219071 25000000000000 11959645968500023395474 (by decide) hn

theorem depth_64_97350748876284 (hn : 2^5183375741833357138242938587929131471 ≤ n) :
    Achieved n (((1624337687219071:ℝ)/25000000000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_97350748876284 1624337687219071 25000000000000 9008951938658310923 5183375741833357138242938587929131471 (by decide) hn

theorem tail_price_65 :
    tail65.x = 143628 ∧ tail65.slope = 9333944 ∧ tail65.fixed = 5921493638 ∧
    tail65.slope*3161422+tail65.fixed+34 = 65*454068575416 ∧
    tail65.slope*3161422+tail65.fixed+tail65.slope+90 = 65*(tail65.x*3161422) := by decide

theorem power_65 (d : ℕ) (hd : 64 ≤ d) :
    ∃ G : ComparatorNetwork ((2^143628)^d), ComparatorNetwork.Sorts.{0} G ∧
      G.depth ≤ 9333944*d+5921493638 := by
  have he : tail65.b = 2^143628 := by rw [Param.b,tail_price_65.1]
  simpa only [he,tail_price_65.2.1,tail_price_65.2.2.1] using network_power tail65 hd

theorem at_charged (hn : 1 ≤ n) :
    Achieved n (Charged.coefficient*Real.logb 2 n+48083680137) ∧
    (2^113780235300317 ≤ n → Achieved n (Charged.coefficient*Real.logb 2 n)) := by
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have h := mul_le_mul_of_nonneg_right
    (show 1299504247824317/20000000000000 ≤ Charged.coefficient by linarith only [Charged.coefficient_interval.1]) hL
  exact ⟨(affine_64_97521239121585 hn).weaken (add_le_add h le_rfl),
    fun he => (depth_64_97521239121585 he).weaken h⟩

def cert65 : UpperBoundCertificate 65 2842408699 where
  threshold := 1
  network _ hn := affine_65 hn

def cert6499 : UpperBoundCertificate ((6499:ℝ)/100) 4784478342 where
  threshold := 1
  network _ hn := affine_64_99 hn

def cert64975 : UpperBoundCertificate ((2599:ℝ)/40) 54999991819 where
  threshold := 1
  network _ hn := affine_64_975 hn

def finest : UpperBoundCertificate ((1624337687219071:ℝ)/25000000000000) 11959645968500023395474 where
  threshold := 1
  network _ hn := affine_64_97350748876284 hn

end
end AKS701.Refined
