import TwoTight
import Shared
import AKS701.FaceAudit

/-!
# What the separate supports change, and how much room they leave

All lower bounds in this file are conditional on explicit scalar
inequalities. None bounds the minimum depth of sorting networks from below.
-/
namespace AKS701.Separated.Diagnostic
open Law Law.Two Real
open AKS701.Second.Tight (Compatible Fee ratePrice charged_price zero_price)
open AKS701.Separated.Shared (p₀ d₀ SharedAt)
noncomputable section

theorem separation :
    Sharp.TestAt p₀ d₀ ∧ ¬ SharedAt θ₃ p₀ d₀ := by
  refine ⟨Sharp.Cert.compression_test p₀ d₀ (by norm_num [p₀,d₀,Split]),?_⟩
  intro h
  have hh := Shared.shared_rate (by norm_num [θ₃]) h
  norm_num [θ₃] at hh

theorem common_gap {θ : ℝ} (ht : 0 ≤ θ) (hu : θ < 1) (ok : SharedAt θ p₀ d₀) :
    0.038746 < ratePrice θ - coefficient := by
  have hh : 63.9068182 < ratePrice θ := Shared.common_price ht hu ok
  linarith only [hh,coefficient_interval.2]

theorem actual : Compatible charge θ₃ := by
  intro p d l r u v c hs hl hr hu hv he hp hx hy
  have hlog := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  simpa using Sharp.contract_two Sharp.Cert.compression_test (η := 0) le_rfl hs hu hv hl.1 hr.1 he
    (by linarith only [hp]) (by linarith only [hx,mul_nonneg hl.1 hlog])
    (by linarith only [hy,mul_nonneg hr.1 hlog])

theorem charged_saving {θ : ℝ} (ok : Compatible charge θ) (ht : θ < 1) :
    coefficient - ratePrice θ < 0.004628 := by
  linarith only [coefficient_interval.2,charged_price ok ht]

theorem zero_saving {θ : ℝ} {q : Fee} (ok : Compatible q θ)
    (hzero : ∀ p d, q p d 0 0 = 0) (ht : θ < 1) :
    coefficient - ratePrice θ < 0.240909 := by
  linarith only [coefficient_interval.2,zero_price ok hzero ht]

#check separation
#check common_gap
#check actual
#check charged_saving
#check zero_saving
#print axioms separation
#print axioms common_gap
#print axioms actual
#print axioms charged_saving
#print axioms zero_saving

end
end AKS701.Separated.Diagnostic
