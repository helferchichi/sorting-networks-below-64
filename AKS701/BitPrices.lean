import AKS701.LawRates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Prices for the improved compression potential

Use finite atanh sums with a proved remainder. All endpoint checks are
rational arithmetic, even for the comparison with the previous potential.
These are estimates of the specified analytic expressions, not lower
bounds on sorting-network depth.
-/
namespace AKS701.Grouped
open Law Real Finset
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def cost (x : ℝ) := log 2 / (-log x)
def a := cost θ₀
def b := cost φ₀
def coefficient := 38/9*a+6*b

private theorem buys {x : ℝ} (hp : 0 < x) (hx : x < 1) (j k : ℕ) :
    cost x * k ≤ j ↔ x^j ≤ dy k := by
  have hl : 0 < -log x := neg_pos.mpr (log_neg hp hx)
  rw [cost,div_mul_eq_mul_div,div_le_iff₀ hl,
    ← log_le_log_iff (pow_pos hp _) (dy_pos _),log_pow,dy,log_div one_ne_zero (by positivity),
    log_one,log_pow]
  constructor <;> intro H <;> linarith only [H]

theorem comp_iff (j k : ℕ) : a*k ≤ j ↔ θ₀^j ≤ dy k :=
  buys (by norm_num [θ₀]) (by norm_num [θ₀]) j k

theorem ord_iff (j k : ℕ) : b*k ≤ j ↔ φ₀^j ≤ dy k :=
  buys (by norm_num [φ₀]) (by norm_num [φ₀]) j k

private theorem interval {x t l u : ℝ} (n : ℕ) (hx : 0 ≤ x) (hx' : x < 1)
    (he : log ((1+x)/(1-x)) = t)
    (hs : l < 2*(∑ i ∈ range n, x^(2*i+1) / (2*i+1)))
    (hu : 2*((∑ i ∈ range n, x^(2*i+1) / (2*i+1)) + x^(2*n+1)/(1-x^2)) < u) :
    l < t ∧ t < u := by
  have h₁ := sum_range_le_log_div hx hx' n
  have h₂ := log_div_le_sum_range_add hx hx' n
  rw [he] at h₁ h₂
  constructor <;> linarith only [h₁,h₂,hs,hu]

private theorem log_two :
    69314718055994530941/100000000000000000000 < log 2 ∧
    log 2 < 69314718055994530942/100000000000000000000 := by
  apply interval (x := 1/3) 23 (by norm_num) (by norm_num)
  · norm_num <;> rfl
  · norm_num [sum_range_succ]
  · norm_num [sum_range_succ]

private theorem log_comp :
    6785066690817444105/100000000000000000000 < -log θ₀ ∧
    -log θ₀ < 6785066690817444106/100000000000000000000 := by
  apply interval (x := 41/1209) 8 (by norm_num) (by norm_num)
  · rw [← log_inv]; norm_num [θ₀]
  · norm_num [sum_range_succ]
  · norm_num [sum_range_succ]

private theorem log_ord :
    18813844211551944956/100000000000000000000 < -log φ₀ ∧
    -log φ₀ < 18813844211551944957/100000000000000000000 := by
  apply interval (x := 343/3657) 11 (by norm_num) (by norm_num)
  · rw [← log_inv]; norm_num [φ₀]
  · norm_num [sum_range_succ]
  · norm_num [sum_range_succ]

theorem comp_price :
    10215775498537318/1000000000000000 < a ∧ a ≤ 10215775498537319/1000000000000000 := by
  have hp : 0 < -log θ₀ := by linarith [log_comp.1]
  rw [a,cost,lt_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [log_two.1,log_two.2,log_comp.1,log_comp.2]

theorem ord_price :
    3684240034975648/1000000000000000 < b ∧ b ≤ 3684240034975649/1000000000000000 := by
  have hp : 0 < -log φ₀ := by linarith [log_ord.1]
  rw [b,cost,lt_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [log_two.1,log_two.2,log_ord.1,log_ord.2]

theorem coefficient_interval :
    652387145370114/10000000000000 < coefficient ∧
    coefficient ≤ 9174194231767237/140625000000000 ∧
    coefficient < 652387145370115/10000000000000 := by
  unfold coefficient
  refine ⟨?_,?_,?_⟩ <;> linarith only [comp_price.1,comp_price.2,ord_price.1,ord_price.2]

def previous := 17/4*cost (9348/10000)+6*b
def intermediate := 17/4*a+6*b

/-- For comparison, first change only the contraction and then account for
the improved short-packet exponent. This is a comparison of expressions. -/
theorem gains :
    657980919745246/10000000000000 < previous ∧
    previous < 657980919745247/10000000000000 ∧
    27560/100000 < previous-intermediate ∧ previous-intermediate < 27561/100000 ∧
    28377/100000 < intermediate-coefficient ∧ intermediate-coefficient < 28378/100000 ∧
    559377437513/1000000000000 < previous-coefficient ∧
    previous-coefficient < 559377437514/1000000000000 := by
  have hl : 6742267631743416196/100000000000000000000 < -log (9348/10000) ∧
      -log (9348/10000) < 6742267631743416197/100000000000000000000 := by
    apply interval (x := 163/4837) 8 (by norm_num) (by norm_num)
    · rw [← log_inv]; norm_num
    · norm_num [sum_range_succ]
    · norm_num [sum_range_succ]
  have hp : 0 < -log (9348/10000) := by linarith [hl.1]
  have h : 10280623944628422/1000000000000000 < cost (9348/10000) ∧
      cost (9348/10000) ≤ 10280623944628423/1000000000000000 := by
    rw [cost,lt_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [log_two.1,log_two.2,hl.1,hl.2]
  unfold previous intermediate coefficient
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.1,h.2,comp_price.1,comp_price.2,ord_price.1,ord_price.2]

end
end AKS701.Grouped
