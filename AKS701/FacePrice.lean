import AKS701.FaceLaw
import AKS701.BitPrices

/-! Proved exchange prices for the new rational factor. -/
namespace AKS701.Separated
open Law Real Finset
open AKS701.Grouped (cost b ord_price)
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def a := cost θ₃
def coefficient := 416/99*a+6*b

private theorem buys {x : ℝ} (hp : 0 < x) (hx : x < 1) (j k : ℕ) :
    cost x * k ≤ j ↔ x^j ≤ dy k := by
  have hl : 0 < -log x := neg_pos.mpr (log_neg hp hx)
  rw [cost,div_mul_eq_mul_div,div_le_iff₀ hl,
    ← log_le_log_iff (pow_pos hp _) (dy_pos _),log_pow,dy,log_div one_ne_zero (by positivity),
    log_one,log_pow]
  constructor <;> intro H <;> linarith only [H]

theorem comp_iff (j k : ℕ) : a*k ≤ j ↔ θ₃^j ≤ dy k :=
  buys (by norm_num [θ₃]) (by norm_num [θ₃]) j k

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
    6974221503185355381/100000000000000000000 < -log θ₃ ∧
    -log θ₃ < 6974221503185355382/100000000000000000000 := by
  apply interval (x := 2105181/60394819) 8 (by norm_num) (by norm_num)
  · rw [← log_inv]; norm_num [θ₃]
  · norm_num [sum_range_succ]
  · norm_num [sum_range_succ]

theorem comp_price :
    9938703269509898/1000000000000000 < a ∧ a ≤ 9938703269509899/1000000000000000 := by
  have hp : 0 < -log θ₃ := by linarith [log_comp.1]
  rw [a,cost,lt_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [log_two.1,log_two.2,log_comp.1,log_comp.2]

theorem coefficient_interval :
    63868072130218711/1000000000000000 < coefficient ∧
    coefficient < 63868072130218723/1000000000000000 := by
  unfold coefficient
  constructor <;> linarith only [comp_price.1,comp_price.2,ord_price.1,ord_price.2]

end
end AKS701.Separated
