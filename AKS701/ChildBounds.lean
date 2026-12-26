import AKS701.ChildRate
import AKS701.RangeAudit

/-!
# Concrete schedules with the three compression potentials

The heights for every entry satisfy the new sparse test. Each target has
a fixed-overhead proof for every positive width and a distinct proof
without overhead for the stated tail. The first partial cell and the
continuation are both covered, including the boundary.
-/
namespace AKS701.Charged
open Weave Weave.Grouped SortingDepth Law Real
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
def tail68 : Param := schedule 125 11537 20636 7435 128 1102 (by decide)

theorem affine_68 (hn : 1 ≤ n) :
    Achieved n (68*Real.logb 2 n+21575596) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base68 68 1 21575596 (by decide) hn

theorem depth_68 (hn : 2^29100153 ≤ n) :
    Achieved n (68*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail68 68 1 29218 29100153 (by decide) hn

def base67 : Param := schedule 94 8736 15569 5608 128 1052 (by decide)
def tail67 : Param := schedule 198 18119 32568 11738 128 1185 (by decide)

theorem affine_67 (hn : 1 ≤ n) :
    Achieved n (67*Real.logb 2 n+32529519) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base67 67 1 32529519 (by decide) hn

theorem depth_67 (hn : 2^66375803 ≤ n) :
    Achieved n (67*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail67 67 1 42011 66375803 (by decide) hn

def base66 : Param := schedule 198 18119 32568 11738 128 1185 (by decide)
def tail66 : Param := schedule 396 35900 64932 23410 128 1310 (by decide)

theorem single_66 (hn : 1 ≤ n) :
    Achieved n (66*Real.logb 2 n+66964097) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base66 66 1 66964097 (by decide) hn

theorem depth_66 (hn : 2^258653853 ≤ n) :
    Achieved n (66*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail66 66 1 81750 258653853 (by decide) hn

def base65_79809197 : Param := schedule 246 22432 40414 14568 128 1224 (by decide)
def tail65_79809197 : Param := schedule 494 44697 80950 29187 128 1351 (by decide)

theorem affine_65_79809197 (hn : 1 ≤ n) :
    Achieved n (((6579809197:ℝ)/100000000)*Real.logb 2 n+82790716) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_79809197 6579809197 100000000 82790716 (by decide) hn

theorem depth_65_79809197 (hn : 2^400733866 ≤ n) :
    Achieved n (((6579809197:ℝ)/100000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_79809197 6579809197 100000000 101504 400733866 (by decide) hn

def base65_75 : Param := schedule 265 24149 43520 15688 128 1237 (by decide)
def tail65_75 : Param := schedule 508 45954 83239 30012 128 1356 (by decide)

theorem affine_65_75 (hn : 1 ≤ n) :
    Achieved n (((263:ℝ)/4)*Real.logb 2 n+89099301) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_75 263 4 89099301 (by decide) hn

theorem depth_65_75 (hn : 2^452694076 ≤ n) :
    Achieved n (((263:ℝ)/4)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_75 263 4 111502 452694076 (by decide) hn

def base65_5 : Param := schedule 392 35542 64278 23174 128 1308 (by decide)
def tail65_5 : Param := schedule 776 70015 127044 45810 128 1433 (by decide)

theorem affine_65_5 (hn : 1 ≤ n) :
    Achieved n (((131:ℝ)/2)*Real.logb 2 n+131064142) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_5 131 2 131064142 (by decide) hn

theorem depth_65_5 (hn : 2^990251470 ≤ n) :
    Achieved n (((131:ℝ)/2)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_5 131 2 159616 990251470 (by decide) hn

def base65_3 : Param := schedule 636 57448 104161 37558 128 1397 (by decide)
def tail65_3 : Param := schedule 1291 116245 211222 76168 128 1527 (by decide)

theorem affine_65_3 (hn : 1 ≤ n) :
    Achieved n (((653:ℝ)/10)*Real.logb 2 n+211534403) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_3 653 10 211534403 (by decide) hn

theorem depth_65_3 (hn : 2^2601214413 ≤ n) :
    Achieved n (((653:ℝ)/10)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_3 653 10 251959 2601214413 (by decide) hn

def base65_25 : Param := schedule 748 67502 122467 44160 128 1427 (by decide)
def tail65_25 : Param := schedule 1543 138864 252412 91023 128 1560 (by decide)

theorem affine_65_25 (hn : 1 ≤ n) :
    Achieved n (((261:ℝ)/4)*Real.logb 2 n+248469927) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_25 261 4 248469927 (by decide) hn

theorem depth_65_25 (hn : 2^3634672967 ≤ n) :
    Achieved n (((261:ℝ)/4)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_25 261 4 294545 3634672967 (by decide) hn

def base65_24 : Param := schedule 776 70015 127044 45810 128 1433 (by decide)
def tail65_24 : Param := schedule 1543 138864 252412 91023 128 1560 (by decide)

theorem affine_65_24 (hn : 1 ≤ n) :
    Achieved n (((1631:ℝ)/25)*Real.logb 2 n+257778868) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_24 1631 25 257778868 (by decide) hn

theorem depth_65_24 (hn : 2^3912976992 ≤ n) :
    Achieved n (((1631:ℝ)/25)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_24 1631 25 317098 3912976992 (by decide) hn

def base65_238714537011 : Param := schedule 781 70465 127861 46105 128 1435 (by decide)
def tail65_238714537011 : Param := schedule 1543 138864 252412 91023 128 1560 (by decide)

theorem affine_65_238714537011 (hn : 1 ≤ n) :
    Achieved n (((65238714537011:ℝ)/1000000000000)*Real.logb 2 n+259439597) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_238714537011 65238714537011 1000000000000 259439597 (by decide) hn

theorem depth_65_238714537011 (hn : 2^3951872675 ≤ n) :
    Achieved n (((65238714537011:ℝ)/1000000000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_238714537011 65238714537011 1000000000000 320250 3951872675 (by decide) hn

def base65_2 : Param := schedule 916 82582 149927 54063 128 1464 (by decide)
def tail65_2 : Param := schedule 1809 162740 295890 106703 128 1589 (by decide)

theorem affine_65_2 (hn : 1 ≤ n) :
    Achieved n (((326:ℝ)/5)*Real.logb 2 n+304080090) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_2 326 5 304080090 (by decide) hn

theorem depth_65_2 (hn : 2^5437566335 ≤ n) :
    Achieved n (((326:ℝ)/5)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_2 326 5 375835 5437566335 (by decide) hn

def base65_15 : Param := schedule 1189 107092 194550 70156 128 1512 (by decide)
def tail65_15 : Param := schedule 2441 219470 399192 143958 128 1644 (by decide)

theorem affine_65_15 (hn : 1 ≤ n) :
    Achieved n (((1303:ℝ)/20)*Real.logb 2 n+394207507) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_15 1303 20 394207507 (by decide) hn

theorem depth_65_15 (hn : 2^9051580217 ≤ n) :
    Achieved n (((1303:ℝ)/20)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_15 1303 20 463614 9051580217 (by decide) hn

def base65_12 : Param := schedule 1436 129261 234922 84716 128 1546 (by decide)
def tail65_12 : Param := schedule 2903 260937 474707 171192 128 1676 (by decide)

theorem affine_65_12 (hn : 1 ≤ n) :
    Achieved n (((1628:ℝ)/25)*Real.logb 2 n+475767534) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_12 1628 25 475767534 (by decide) hn

theorem depth_65_12 (hn : 2^13206514322 ≤ n) :
    Achieved n (((1628:ℝ)/25)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_12 1628 25 568757 13206514322 (by decide) hn

def base65_114 : Param := schedule 1501 135095 245547 88548 128 1555 (by decide)
def tail65_114 : Param := schedule 3001 269733 490725 176969 128 1682 (by decide)

theorem affine_65_114 (hn : 1 ≤ n) :
    Achieved n (((32557:ℝ)/500)*Real.logb 2 n+497117757) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_114 32557 500 497117757 (by decide) hn

theorem depth_65_114 (hn : 2^14371218827 ≤ n) :
    Achieved n (((32557:ℝ)/500)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_114 32557 500 598702 14371218827 (by decide) hn

def base65_113855058696 : Param := schedule 1501 135095 245547 88548 128 1555 (by decide)
def tail65_113855058696 : Param := schedule 3001 269733 490725 176969 128 1682 (by decide)

theorem affine_65_113855058696 (hn : 1 ≤ n) :
    Achieved n (((8139231882337:ℝ)/125000000000)*Real.logb 2 n+497117757) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_113855058696 8139231882337 125000000000 497117757 (by decide) hn

theorem depth_65_113855058696 (hn : 2^14401463851 ≤ n) :
    Achieved n (((8139231882337:ℝ)/125000000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_113855058696 8139231882337 125000000000 599962 14401463851 (by decide) hn

def base65_1 : Param := schedule 1669 150174 273007 98451 128 1574 (by decide)
def tail65_1 : Param := schedule 3365 302404 550222 198426 128 1703 (by decide)

theorem affine_65_1 (hn : 1 ≤ n) :
    Achieved n (((651:ℝ)/10)*Real.logb 2 n+552780648) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_1 651 10 552780648 (by decide) hn

theorem depth_65_1 (hn : 2^17799631567 ≤ n) :
    Achieved n (((651:ℝ)/10)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_1 651 10 661304 17799631567 (by decide) hn

def base65_05 : Param := schedule 2805 252141 458689 165416 128 1670 (by decide)
def tail65_05 : Param := schedule 5686 510728 929595 335244 128 1800 (by decide)

theorem affine_65_05 (hn : 1 ≤ n) :
    Achieved n (((1301:ℝ)/20)*Real.logb 2 n+927863327) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base65_05 1301 20 927863327 (by decide) hn

theorem depth_65_05 (hn : 2^49998969278 ≤ n) :
    Achieved n (((1301:ℝ)/20)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail65_05 1301 20 1099266 49998969278 (by decide) hn

def base65 : Param := schedule 8628 774789 1410472 508669 128 1877 (by decide)
def tail65 : Param := schedule 16272 1460864 2659902 959266 128 1994 (by decide)

theorem affine_65 (hn : 1 ≤ n) :
    Achieved n (65*Real.logb 2 n+2851120188) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base65 65 1 2851120188 (by decide) hn

theorem depth_65 (hn : 2^463068405597 ≤ n) :
    Achieved n (65*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail65 65 1 3557359 463068405597 (by decide) hn

def base64_99 : Param := schedule 14508 1302540 2371572 855282 128 1973 (by decide)
def tail64_99 : Param := schedule 29322 2632148 4792956 1728535 128 2103 (by decide)

theorem affine_64_99 (hn : 1 ≤ n) :
    Achieved n (((6499:ℝ)/100)*Real.logb 2 n+4792436904) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_99 6499 100 4792436904 (by decide) hn

theorem depth_64_99 (hn : 2^1308607285569 ≤ n) :
    Achieved n (((6499:ℝ)/100)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_99 6499 100 5578703 1308607285569 (by decide) hn

def base64_98 : Param := schedule 45657 4098269 7462951 2691448 128 2185 (by decide)
def tail64_98 : Param := schedule 93399 8383260 15266496 5505736 128 2317 (by decide)

theorem affine_64_98 (hn : 1 ≤ n) :
    Achieved n (((3249:ℝ)/50)*Real.logb 2 n+15079037717) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_98 3249 50 15079037717 (by decide) hn

theorem depth_64_98 (hn : 2^12720239843023 ≤ n) :
    Achieved n (((3249:ℝ)/50)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_98 3249 50 17024150 12720239843023 (by decide) hn

def base64_976 : Param := schedule 285632 25636743 46687443 16837456 128 2523 (by decide)
def tail64_976 : Param := schedule 579480 52010458 94717606 34159161 128 2654 (by decide)

theorem affine_64_976 (hn : 1 ≤ n) :
    Achieved n (((8122:ℝ)/125)*Real.logb 2 n+94299300729) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_976 8122 125 94299300729 (by decide) hn

theorem depth_64_976 (hn : 2^483598089467930 ≤ n) :
    Achieved n (((8122:ℝ)/125)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_976 8122 125 104317343 483598089467930 (by decide) hn

def base64_9753 : Param := schedule 2674846 240075623 437210224 157676462 128 2936 (by decide)
def tail64_9753 : Param := schedule 5358423 480934407 875847347 315867531 128 3065 (by decide)

theorem affine_64_9753 (hn : 1 ≤ n) :
    Achieved n (((649753:ℝ)/10000)*Real.logb 2 n+883082996728) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_9753 649753 10000 883082996728 (by decide) hn

theorem depth_64_9753 (hn : 2^40322178824323913 ≤ n) :
    Achieved n (((649753:ℝ)/10000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_9753 649753 10000 940626156 40322178824323913 (by decide) hn

def base64_97522 : Param := schedule 31746266 2849319460 5189003827 1871373893 128 3393 (by decide)
def tail64_97522 : Param := schedule 63856654 5731319422 10437524066 3764211925 128 3522 (by decide)

theorem affine_64_97522 (hn : 1 ≤ n) :
    Achieved n (((3248761:ℝ)/50000)*Real.logb 2 n+10480826410176) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_97522 3248761 50000 10480826410176 (by decide) hn

theorem depth_64_97522 (hn : 2^5520083576581697009 ≤ n) :
    Achieved n (((3248761:ℝ)/50000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_97522 3248761 50000 10805615536 5520083576581697009 (by decide) hn

def base64_975213 : Param := schedule 408491967 36663332972 66768995850 24079719407 128 3865 (by decide)
def tail64_975213 : Param := schedule 823619502 73922226781 134622591063 48550591152 128 3994 (by decide)

theorem affine_64_975213 (hn : 1 ≤ n) :
    Achieved n (((64975213:ℝ)/1000000)*Real.logb 2 n+134861010771125) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_975213 64975213 1000000 134861010771125 (by decide) hn

theorem depth_64_975213 (hn : 2^893429212834656346417 ≤ n) :
    Achieved n (((64975213:ℝ)/1000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_975213 64975213 1000000 135594957868 893429212834656346417 (by decide) hn

def base64_9752124 : Param := schedule 30100234758 2701582901394 4919955852061 1774343839388 128 4659 (by decide)
def tail64_9752124 : Param := schedule 59863443550 5372916749519 9784823998223 3528820725801 128 4786 (by decide)

theorem affine_64_9752124 (hn : 1 ≤ n) :
    Achieved n (((162438031:ℝ)/2500000)*Real.logb 2 n+9937400053726329) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_9752124 162438031 2500000 9937400053726329 (by decide) hn

theorem depth_64_9752124 (hn : 2^4532177251803278562375158 ≤ n) :
    Achieved n (((162438031:ℝ)/2500000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_9752124 162438031 2500000 9463574476918 4532177251803278562375158 (by decide) hn

def base64_975212391216 : Param := schedule 2109612846554634 189343838656828250 344821299667718586 124357121721208438 128 6719 (by decide)
def tail64_975212391216 : Param := schedule 4242130318246698 380743433493563130 693386415467951196 250064421633095677 128 6848 (by decide)

theorem affine_64_975212391216 (hn : 1 ≤ n) :
    Achieved n (((4060950774451:ℝ)/62500000000)*Real.logb 2 n+696475193104909374900) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_975212391216 4060950774451 62500000000 696475193104909374900 (by decide) hn

theorem depth_64_975212391216 (hn : 2^19676245860985680198489226519550817 ≤ n) :
    Achieved n (((4060950774451:ℝ)/62500000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_975212391216 4060950774451 62500000000 579786698688632342 19676245860985680198489226519550817 (by decide) hn

def base64_97521239121586 : Param := schedule 134921287513249320 12109574766764448486 22053209331343384603 7953318544428372377 128 7487 (by decide)
def tail64_97521239121586 : Param := schedule 271762753383629338 24391491080291216424 44420276438904327826 16019827456498899680 128 7617 (by decide)

theorem affine_64_97521239121586 (hn : 1 ≤ n) :
    Achieved n (((3248760619560793:ℝ)/50000000000000)*Real.logb 2 n+44543400429240706352900) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_97521239121586 3248760619560793 50000000000000 44543400429240706352900 (by decide) hn

theorem depth_64_97521239121586 (hn : 2^76183843079229808833522758324232593021 ≤ n) :
    Achieved n (((3248760619560793:ℝ)/50000000000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_97521239121586 3248760619560793 50000000000000 35041521571062280191 76183843079229808833522758324232593021 (by decide) hn

/-- Width selects one of two complete comparator schedules before seeing
the input. The lines meet at L = 2681403108500 / 45033. -/
def early66 : Param := schedule 184 16862 30280 10913 128 1171 (by decide)

theorem switched_66 (hn : 1 ≤ n) :
    Achieved n (66*Real.logb 2 n+2991834912151/45033) := by
  rcases le_total (Real.logb 2 n) ((2681403108500:ℝ)/45033) with h|h
  · have low : Achieved n ((96989:ℝ)/1468*Real.logb 2 n+62339872) := by
      simpa only [Nat.cast_ofNat] using
        all_sizes early66 96989 1468 62339872 (by decide) hn
    exact low.weaken (by linarith only [h])
  · have high : Achieved n ((104266:ℝ)/1580*Real.logb 2 n+66964097) := by
      simpa only [Nat.cast_ofNat] using
        all_sizes base66 104266 1580 66964097 (by decide) hn
    exact high.weaken (by linarith only [h])

theorem affine_66 (hn : 1 ≤ n) : Achieved n (66*Real.logb 2 n+66436501) :=
  (switched_66 hn).weaken (by linarith)

theorem tail_price_66 :
    tail66.x = 3164 ∧ tail66.slope = 207205 ∧ tail66.fixed = 132145517 ∧
    tail66.slope*81750+tail66.fixed+31 = 66*258653853 ∧
    tail66.slope*81750+tail66.fixed+tail66.slope+528 = 66*(tail66.x*81750) := by decide

theorem power_66 (d : ℕ) (hd : 64 ≤ d) :
    ∃ G : ComparatorNetwork ((2^3164)^d), ComparatorNetwork.Sorts.{0} G ∧
      G.depth ≤ 207205*d+132145517 := by
  have he : tail66.b = 2^3164 := by rw [Param.b,tail_price_66.1]
  simpa only [he,tail_price_66.2.1,tail_price_66.2.2.1] using network_power tail66 hd

theorem tail_price_65 :
    tail65.x = 130172 ∧ tail65.slope = 8459669 ∧ tail65.fixed = 5366709597 ∧
    tail65.slope*3557359+tail65.fixed+37 = 65*463068405597 ∧
    tail65.slope*3557359+tail65.fixed+tail65.slope+183 = 65*(tail65.x*3557359) := by decide

theorem power_65 (d : ℕ) (hd : 64 ≤ d) :
    ∃ G : ComparatorNetwork ((2^130172)^d), ComparatorNetwork.Sorts.{0} G ∧
      G.depth ≤ 8459669*d+5366709597 := by
  have he : tail65.b = 2^130172 := by rw [Param.b,tail_price_65.1]
  simpa only [he,tail_price_65.2.1,tail_price_65.2.2.1] using network_power tail65 hd

theorem at_previous (hn : 1 ≤ n) :
    Achieved n (Grouped.previous*Real.logb 2 n+82790716) ∧
    (2^400733866 ≤ n → Achieved n (Grouped.previous*Real.logb 2 n)) := by
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have h := mul_le_mul_of_nonneg_right
    (show 6579809197/100000000 ≤ Grouped.previous by linarith only [Grouped.gains.1]) hL
  exact ⟨(affine_65_79809197 hn).weaken (add_le_add h le_rfl),
    fun he => (depth_65_79809197 he).weaken h⟩

theorem at_grouped (hn : 1 ≤ n) :
    Achieved n (Grouped.coefficient*Real.logb 2 n+259439597) ∧
    (2^3951872675 ≤ n → Achieved n (Grouped.coefficient*Real.logb 2 n)) := by
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have h := mul_le_mul_of_nonneg_right
    (show 65238714537011/1000000000000 ≤ Grouped.coefficient by linarith only [Grouped.coefficient_interval.1]) hL
  exact ⟨(affine_65_238714537011 hn).weaken (add_le_add h le_rfl),
    fun he => (depth_65_238714537011 he).weaken h⟩

theorem at_fused (hn : 1 ≤ n) :
    Achieved n (Fused.coefficient*Real.logb 2 n+497117757) ∧
    (2^14401463851 ≤ n → Achieved n (Fused.coefficient*Real.logb 2 n)) := by
  have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have h := mul_le_mul_of_nonneg_right
    (show 8139231882337/125000000000 ≤ Fused.coefficient by linarith only [Fused.coefficient_interval.1]) hL
  exact ⟨(affine_65_113855058696 hn).weaken (add_le_add h le_rfl),
    fun he => (depth_65_113855058696 he).weaken h⟩

def cert66 : UpperBoundCertificate 66 66436501 where
  threshold := 1
  network _ hn := affine_66 hn

def cert65 : UpperBoundCertificate 65 2851120188 where
  threshold := 1
  network _ hn := affine_65 hn

def cert6499 : UpperBoundCertificate ((6499:ℝ)/100) 4792436904 where
  threshold := 1
  network _ hn := affine_64_99 hn

def finest : UpperBoundCertificate ((3248760619560793:ℝ)/50000000000000) 44543400429240706352900 where
  threshold := 1
  network _ hn := affine_64_97521239121586 hn

end
end AKS701.Charged
