import UpperBoundContrib.FromCertificate
import AKS701.FaceAudit

/-! The exact analytic expression is checked in pointwise form.
Separately check a fixed rational certificate with threshold one. -/
namespace UpperBoundContrib
open Filter

noncomputable def claimed : ℝ := AKS701.Separated.coefficient

theorem candidate_bound : BoundSpec claimed := AKS701.Separated.eventual

theorem direct_networks : NetSpec claimed := by
  intro ε hε
  exact eventually_atTop.mp (AKS701.Separated.eventual_networks ε hε)

theorem fixed_certificate : BoundSpec ((63868072131:ℝ)/1000000000) :=
  boundSpec_of_certificate AKS701.Separated.finest

end UpperBoundContrib
