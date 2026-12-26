import AKS701.FaceRate
import AKS701.RangeAudit

/-!
# Concrete schedules with separated memory certificates

The heights for every entry satisfy the new sparse test. Each target has
a fixed-overhead proof for every positive width and a distinct proof
without overhead for the stated tail. The first partial cell and the
continuation are both covered, including the boundary.
-/
namespace AKS701.Separated
open Shuttle Shuttle.Grouped SortingDepth Law Real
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

def base66 : Param := schedule 98 8957 15783 5844 128 1059 (by decide)
def tail66 : Param := schedule 221 19815 35343 13094 128 1204 (by decide)

theorem affine_66 (hn : 1 ≤ n) :
    Achieved n (66*Real.logb 2 n+33011750) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base66 66 1 33011750 (by decide) hn

theorem depth_66 (hn : 2^66421681 ≤ n) :
    Achieved n (66*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail66 66 1 37655 66421681 (by decide) hn

def base65 : Param := schedule 205 18423 32798 12151 128 1191 (by decide)
def tail65 : Param := schedule 416 36894 66351 24589 128 1319 (by decide)

theorem affine_65 (hn : 1 ≤ n) :
    Achieved n (65*Real.logb 2 n+67492567) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base65 65 1 67492567 (by decide) hn

theorem depth_65 (hn : 2^234677748 ≤ n) :
    Achieved n (65*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail65 65 1 70602 234677748 (by decide) hn

def base64_5 : Param := schedule 369 32779 58877 21819 128 1297 (by decide)
def tail64_5 : Param := schedule 741 65353 118033 43747 128 1425 (by decide)

theorem affine_64_5 (hn : 1 ≤ n) :
    Achieved n (((129:ℝ)/2)*Real.logb 2 n+120003699) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_5 129 2 120003699 (by decide) hn

theorem depth_64_5 (hn : 2^753959340 ≤ n) :
    Achieved n (((129:ℝ)/2)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_5 129 2 127273 753959340 (by decide) hn

def base64_1 : Param := schedule 1012 89079 161127 59722 128 1482 (by decide)
def tail64_1 : Param := schedule 2004 175928 318874 118198 128 1608 (by decide)

theorem affine_64_1 (hn : 1 ≤ n) :
    Achieved n (((641:ℝ)/10)*Real.logb 2 n+325876818) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_1 641 10 325876818 (by decide) hn

theorem depth_64_1 (hn : 2^5628809210 ≤ n) :
    Achieved n (((641:ℝ)/10)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_1 641 10 351187 5628809210 (by decide) hn

def base64 : Param := schedule 1791 157282 285003 105642 128 1587 (by decide)
def tail64 : Param := schedule 3689 323443 586821 217525 128 1720 (by decide)

theorem affine_64 (hn : 1 ≤ n) :
    Achieved n (64*Real.logb 2 n+575445264) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base64 64 1 575445264 (by decide) hn

theorem depth_64 (hn : 2^17524535651 ≤ n) :
    Achieved n (64*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail64 64 1 593892 17524535651 (by decide) hn

def base63_99 : Param := schedule 1937 170064 308220 114249 128 1602 (by decide)
def tail63_99 : Param := schedule 3898 341740 620056 229845 128 1730 (by decide)

theorem affine_63_99 (hn : 1 ≤ n) :
    Achieved n (((6399:ℝ)/100)*Real.logb 2 n+622125950) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_99 6399 100 622125950 (by decide) hn

theorem depth_63_99 (hn : 2^20514257416 ≤ n) :
    Achieved n (((6399:ℝ)/100)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_99 6399 100 657931 20514257416 (by decide) hn

def base63_95 : Param := schedule 2903 254636 461832 171192 128 1676 (by decide)
def tail63_95 : Param := schedule 5817 509737 925214 342966 128 1804 (by decide)

theorem affine_63_95 (hn : 1 ≤ n) :
    Achieved n (((1279:ℝ)/20)*Real.logb 2 n+931754879) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_95 1279 20 931754879 (by decide) hn

theorem depth_63_95 (hn : 2^45728438918 ≤ n) :
    Achieved n (((1279:ℝ)/20)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_95 1279 20 982732 45728438918 (by decide) hn

def base63_92 : Param := schedule 4614 404425 733914 272052 128 1762 (by decide)
def tail63_92 : Param := schedule 9305 815087 1479873 548576 128 1891 (by decide)

theorem affine_63_92 (hn : 1 ≤ n) :
    Achieved n (((1598:ℝ)/25)*Real.logb 2 n+1479552676) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_92 1598 25 1479552676 (by decide) hn

theorem depth_63_92 (hn : 2^114573900985 ≤ n) :
    Achieved n (((1598:ℝ)/25)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_92 1598 25 1539228 114573900985 (by decide) hn

def base63_91 : Param := schedule 5718 501071 909471 337131 128 1801 (by decide)
def tail63_91 : Param := schedule 11358 994810 1806340 669596 128 1928 (by decide)

theorem affine_63_91 (hn : 1 ≤ n) :
    Achieved n (((6391:ℝ)/100)*Real.logb 2 n+1832896458) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_91 6391 100 1832896458 (by decide) hn

theorem depth_63_91 (hn : 2^176125022930 ≤ n) :
    Achieved n (((6391:ℝ)/100)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_91 6391 100 1938423 176125022930 (by decide) hn

def base63_9 : Param := schedule 7526 659346 1196978 443708 128 1852 (by decide)
def tail63_9 : Param := schedule 15172 1328693 2412839 894423 128 1981 (by decide)

theorem affine_63_9 (hn : 1 ≤ n) :
    Achieved n (((639:ℝ)/10)*Real.logb 2 n+2411566171) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_9 639 10 2411566171 (by decide) hn

theorem depth_63_9 (hn : 2^304080432569 ≤ n) :
    Achieved n (((639:ℝ)/10)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_9 639 10 2505360 304080432569 (by decide) hn

def base63_88 : Param := schedule 20458 1791441 3253415 1206022 128 2036 (by decide)
def tail63_88 : Param := schedule 41380 3622980 6580416 2439328 128 2166 (by decide)

theorem affine_63_88 (hn : 1 ≤ n) :
    Achieved n (((1597:ℝ)/25)*Real.logb 2 n+6553193951) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_88 1597 25 6553193951 (by decide) hn

theorem depth_63_88 (hn : 2^2213153757383 ≤ n) :
    Achieved n (((1597:ℝ)/25)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_88 1597 25 6685539 2213153757383 (by decide) hn

def base63_87 : Param := schedule 129169 11308121 20540557 7614300 128 2377 (by decide)
def tail63_87 : Param := schedule 257277 22522819 40912195 15165990 128 2504 (by decide)

theorem affine_63_87 (hn : 1 ≤ n) :
    Achieved n (((6387:ℝ)/100)*Real.logb 2 n+41360882482) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_87 6387 100 41360882482 (by decide) hn

theorem depth_63_87 (hn : 2^86490907096415 ≤ n) :
    Achieved n (((6387:ℝ)/100)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_87 6387 100 42022352 86490907096415 (by decide) hn

def base63_869 : Param := schedule 271754 23790153 43214317 16019378 128 2514 (by decide)
def tail63_869 : Param := schedule 547002 47885620 86984048 32244653 128 2643 (by decide)

theorem affine_63_869 (hn : 1 ≤ n) :
    Achieved n (((63869:ℝ)/1000)*Real.logb 2 n+87017970688) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_869 63869 1000 87017970688 (by decide) hn

theorem depth_63_869 (hn : 2^378242181336368 ≤ n) :
    Achieved n (((63869:ℝ)/1000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_869 63869 1000 86435363 378242181336368 (by decide) hn

def base63_8681 : Param := schedule 9484522 830284215 1508221796 559092157 128 3170 (by decide)
def tail63_8681 : Param := schedule 18898830 1654421233 3005278015 1114045284 128 3297 (by decide)

theorem affine_63_8681 (hn : 1 ≤ n) :
    Achieved n (((638681:ℝ)/10000)*Real.logb 2 n+3037035501590) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_8681 638681 10000 3037035501590 (by decide) hn

theorem depth_63_8681 (hn : 2^437958152721155173 ≤ n) :
    Achieved n (((638681:ℝ)/10000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_8681 638681 10000 2896728028 437958152721155173 (by decide) hn

def base63_868073 : Param := schedule 316739245 27727639711 50367638117 18671094580 128 3818 (by decide)
def tail63_868073 : Param := schedule 633668462 55471909094 100765485240 37353387532 128 3946 (by decide)

theorem affine_63_868073 (hn : 1 ≤ n) :
    Achieved n (((63868073:ℝ)/1000000)*Real.logb 2 n+101422974489260) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_868073 63868073 1000000 101422974489260 (by decide) hn

theorem depth_63_868073 (hn : 2^468818336269414375877 ≤ n) :
    Achieved n (((63868073:ℝ)/1000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_868073 63868073 1000000 92480998495 468818336269414375877 (by decide) hn

def base63_868072131 : Param := schedule 381387972510 33387046945207 60648030229589 22481997394939 128 5128 (by decide)
def tail63_868072131 : Param := schedule 768867005491 67307310814554 122264656340866 45323049651295 128 5257 (by decide)

theorem affine_63_868072131 (hn : 1 ≤ n) :
    Achieved n (((63868072131:ℝ)/1000000000)*Real.logb 2 n+122124123729492189) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_868072131 63868072131 1000000000 122124123729492189 (by decide) hn

theorem depth_63_868072131 (hn : 2^628409828521444853245510439 ≤ n) :
    Achieved n (((63868072131:ℝ)/1000000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_868072131 63868072131 1000000000 102164910191548 628409828521444853245510439 (by decide) hn

end
end AKS701.Separated
