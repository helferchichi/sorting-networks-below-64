import AKS.Sub800.ExpBounds

/-!
# Rational brackets for the analytic certificate

Each inequality uses the kernel-checked sixth-order Taylor remainder at a
scaled argument, followed by rational arithmetic and repeated squaring.
-/
namespace AKS701.Numeric
open Real
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096

theorem upperC : exp (0.2) ≤ 1.22140276 := by
  apply ExpBounds.exp_le' (0.2) 2 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (0.2) / 2^2)]; norm_num

theorem lowerA : 1.006179 ≤ exp (0.2*0.0308) := by
  apply ExpBounds.le_exp' (0.2*0.0308) 0 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (0.2*0.0308) / 2^0)]; norm_num

theorem lowerB : 1.00501252 ≤ exp (0.2*0.025) := by
  apply ExpBounds.le_exp' (0.2*0.025) 0 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (0.2*0.025) / 2^0)]; norm_num

theorem lowerK : 1.81 ≤ exp (0.594) := by
  apply ExpBounds.le_exp' (0.594) 2 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (0.594) / 2^2)]; norm_num

theorem lowerForty : 40 ≤ exp (3.69) := by
  apply ExpBounds.le_exp' (3.69) 4 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3.69) / 2^4)]; norm_num

theorem upperSmall : exp (0.89) ≤ 2.45 := by
  apply ExpBounds.exp_le' (0.89) 3 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (0.89) / 2^3)]; norm_num

theorem lowerInv : 205 ≤ exp (6) := by
  apply ExpBounds.le_exp' (6) 5 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (6) / 2^5)]; norm_num

theorem bulkU : exp (2^19*(0.0088)^2/16) ≤ 12.649 := by
  apply ExpBounds.exp_le' (2^19*(0.0088)^2/16) 4 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2^19*(0.0088)^2/16) / 2^4)]; norm_num

theorem bulkL : 194.4 ≤ exp (604*0.0088-0.045) := by
  apply ExpBounds.le_exp' (604*0.0088-0.045) 5 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (604*0.0088-0.045) / 2^5)]; norm_num

theorem rootU : exp (2^24*(5/4096)^2/16) ≤ 4.78 := by
  apply ExpBounds.exp_le' (2^24*(5/4096)^2/16) 3 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2^24*(5/4096)^2/16) / 2^3)]; norm_num

theorem rootL : 34.9 ≤ exp (2920*(5/4096)-0.01) := by
  apply ExpBounds.le_exp' (2920*(5/4096)-0.01) 4 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2920*(5/4096)-0.01) / 2^4)]; norm_num

theorem unionL : 5.36 ≤ exp (1.68) := by
  apply ExpBounds.le_exp' (1.68) 3 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1.68) / 2^3)]; norm_num

theorem unionG : 1.49 ≤ exp (0.4) := by
  apply ExpBounds.le_exp' (0.4) 2 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (0.4) / 2^2)]; norm_num

theorem unionB : 23 ≤ exp (3.15) := by
  apply ExpBounds.le_exp' (3.15) 4 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3.15) / 2^4)]; norm_num

theorem ordinary :
    4 * (4*exp (2^19*(0.0088)^2/16)-2) ≤ exp (604*0.0088-0.045) := by
  linarith [bulkU,bulkL]

theorem root :
    2 * (4*exp (2^24*(5/4096)^2/16)-2) ≤ exp (2920*(5/4096)-0.01) := by
  linarith [rootU,rootL]

theorem union :
    2*(exp (-1.68)/(exp 0.4-1)) + exp (-3.15) < 0.81 := by
  rw [exp_neg,exp_neg]
  have h : (exp 1.68)⁻¹ ≤ (5.36:ℝ)⁻¹ := one_div_le_one_div_of_le_inv unionL
  have h' : (exp 3.15)⁻¹ ≤ (23:ℝ)⁻¹ := one_div_le_one_div_of_le_inv unionB
  calc
    _ ≤ 2*((5.36:ℝ)⁻¹/(1.49-1)) + (23:ℝ)⁻¹ := by
      gcongr
      exact unionG
    _ < _ := by norm_num
  where
    one_div_le_one_div_of_le_inv {u v : ℝ} (hle : u ≤ v) (hu : 0 < u := by norm_num) :
        v⁻¹ ≤ u⁻¹ := by simpa [one_div] using one_div_le_one_div_of_le hu hle

end AKS701.Numeric
