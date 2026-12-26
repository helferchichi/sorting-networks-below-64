import AKS701.TwoRate
import AKS701.RangeAudit

/-!
# Concrete schedules with the two-step compression bound

The heights for every entry satisfy the new sparse test. Each target has
a fixed-overhead proof for every positive width and a distinct proof
without overhead for the stated tail. The first partial cell and the
continuation are both covered, including the boundary.
-/
namespace AKS701.Second
open Spindle Spindle.Grouped SortingDepth Law Real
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

def base66 : Param := schedule 101 9235 16277 6021 128 1065 (by decide)
def tail66 : Param := schedule 221 19835 35378 13094 128 1204 (by decide)

theorem affine_66 (hn : 1 ≤ n) :
    Achieved n (66*Real.logb 2 n+34027323) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base66 66 1 34027323 (by decide) hn

theorem depth_66 (hn : 2^69224676 ≤ n) :
    Achieved n (66*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail66 66 1 39244 69224676 (by decide) hn

def base65 : Param := schedule 212 19049 33946 12564 128 1197 (by decide)
def tail65 : Param := schedule 421 37370 67214 24884 128 1321 (by decide)

theorem affine_65 (hn : 1 ≤ n) :
    Achieved n (65*Real.logb 2 n+69808348) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base65 65 1 69808348 (by decide) hn

theorem depth_65 (hn : 2^253605245 ≤ n) :
    Achieved n (65*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail65 65 1 75389 253605245 (by decide) hn

def base64_5 : Param := schedule 395 35091 63076 23351 128 1310 (by decide)
def tail64_5 : Param := schedule 793 69976 126429 46812 128 1437 (by decide)

theorem affine_64_5 (hn : 1 ≤ n) :
    Achieved n (((129:ℝ)/2)*Real.logb 2 n+128471328) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_5 129 2 128471328 (by decide) hn

theorem depth_64_5 (hn : 2^866639968 ≤ n) :
    Achieved n (((129:ℝ)/2)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_5 129 2 136695 866639968 (by decide) hn

def base64_1 : Param := schedule 1244 109506 198220 73398 128 1520 (by decide)
def tail64_1 : Param := schedule 2522 221504 401652 148733 128 1650 (by decide)

theorem affine_64_1 (hn : 1 ≤ n) :
    Achieved n (((641:ℝ)/10)*Real.logb 2 n+400779062) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base64_1 641 10 400779062 (by decide) hn

theorem depth_64_1 (hn : 2^8481156040 ≤ n) :
    Achieved n (((641:ℝ)/10)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail64_1 641 10 420443 8481156040 (by decide) hn

def base64 : Param := schedule 2658 233423 423301 156750 128 1660 (by decide)
def tail64 : Param := schedule 5395 473273 858977 318090 128 1790 (by decide)

theorem affine_64 (hn : 1 ≤ n) :
    Achieved n (64*Real.logb 2 n+854086960) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    all_sizes base64 64 1 854086960 (by decide) hn

theorem depth_64 (hn : 2^38238460121 ≤ n) :
    Achieved n (64*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    last_cell tail64 64 1 886053 38238460121 (by decide) hn

def base63_99 : Param := schedule 2986 262166 475512 176085 128 1681 (by decide)
def tail63_99 : Param := schedule 5989 525326 953530 353105 128 1810 (by decide)

theorem affine_63_99 (hn : 1 ≤ n) :
    Achieved n (((6399:ℝ)/100)*Real.logb 2 n+959511246) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_99 6399 100 959511246 (by decide) hn

theorem depth_63_99 (hn : 2^48490178038 ≤ n) :
    Achieved n (((6399:ℝ)/100)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_99 6399 100 1012153 48490178038 (by decide) hn

def base63_95 : Param := schedule 6057 531285 964354 357114 128 1812 (by decide)
def tail63_95 : Param := schedule 12202 1069777 1942517 719348 128 1941 (by decide)

theorem affine_63_95 (hn : 1 ≤ n) :
    Achieved n (((1279:ℝ)/20)*Real.logb 2 n+1943822039) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_95 1279 20 1943822039 (by decide) hn

theorem depth_63_95 (hn : 2^197431690624 ≤ n) :
    Achieved n (((1279:ℝ)/20)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_95 1279 20 2022618 197431690624 (by decide) hn

def base63_92 : Param := schedule 25345 2221501 4034623 1494100 128 2076 (by decide)
def tail63_92 : Param := schedule 50837 4455362 8092446 2996798 128 2204 (by decide)

theorem affine_63_92 (hn : 1 ≤ n) :
    Achieved n (((1598:ℝ)/25)*Real.logb 2 n+8128068345) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_92 1598 25 8128068345 (by decide) hn

theorem depth_63_92 (hn : 2^3397408175335 ≤ n) :
    Achieved n (((1598:ℝ)/25)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_92 1598 25 8353763 3397408175335 (by decide) hn

def base63_911 : Param := schedule 393748 34504521 62677108 23210661 128 2583 (by decide)
def tail63_911 : Param := schedule 790219 69247099 125787463 46581770 128 2711 (by decide)

theorem affine_63_911 (hn : 1 ≤ n) :
    Achieved n (((63911:ℝ)/1000)*Real.logb 2 n+126277665716) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_911 63911 1000 126277665716 (by decide) hn

theorem depth_63_911 (hn : 2^789830180307380 ≤ n) :
    Achieved n (((63911:ℝ)/1000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_911 63911 1000 124938575 789830180307380 (by decide) hn

def base63_9104 : Param := schedule 6016254 527202149 957669060 354645248 128 3086 (by decide)
def tail63_9104 : Param := schedule 12136237 1063493424 1931849530 715405030 128 3216 (by decide)

theorem affine_63_9104 (hn : 1 ≤ n) :
    Achieved n (((39944:ℝ)/625)*Real.logb 2 n+1928689846201) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_9104 39944 625 1928689846201 (by decide) hn

theorem depth_63_9104 (hn : 2^177453515280099678 ≤ n) :
    Achieved n (((39944:ℝ)/625)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_9104 39944 625 1827723893 177453515280099678 (by decide) hn

def base63_91036 : Param := schedule 73752244 6462875535 11739901391 4347535587 128 3549 (by decide)
def tail63_91036 : Param := schedule 147888307 12959384322 23540898990 8717696408 128 3677 (by decide)

theorem affine_63_91036 (hn : 1 ≤ n) :
    Achieved n (((1597759:ℝ)/25000)*Real.logb 2 n+23643487462501) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_91036 1597759 25000 23643487462501 (by decide) hn

theorem depth_63_91036 (hn : 2^25840779761008996677 ≤ n) :
    Achieved n (((1597759:ℝ)/25000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_91036 1597759 25000 21841466352 25840779761008996677 (by decide) hn

def base63_910356324 : Param := schedule 619374788527 54275525143530 98592238332951 36510806280799 128 5217 (by decide)
def tail63_910356324 : Param := schedule 1239223340080 108592565920315 197259890386179 73049539868850 128 5345 (by decide)

theorem affine_63_910356324 (hn : 1 ≤ n) :
    Achieved n (((15977589081:ℝ)/250000000)*Real.logb 2 n+198559114546504915) := by
  simpa only [Nat.cast_ofNat] using
    all_sizes base63_910356324 15977589081 250000000 198559114546504915 (by decide) hn

theorem depth_63_910356324 (hn : 2^1647746921430506278786832764 ≤ n) :
    Achieved n (((15977589081:ℝ)/250000000)*Real.logb 2 n) := by
  simpa only [Nat.cast_ofNat] using
    last_cell tail63_910356324 15977589081 250000000 166207622562694 1647746921430506278786832764 (by decide) hn

end
end AKS701.Second
