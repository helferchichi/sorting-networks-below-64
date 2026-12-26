import UpperBoundContrib.Axioms
import AKS701.FaceAudit

/-! Check the coefficient literally, in both upstream formulations.
The direct version obtains the circuits without first taking minimum depth. -/
namespace FaceReview
open UpperBoundContrib Filter AKS701

theorem exact_bound : BoundSpec Separated.coefficient := candidate_bound
theorem networks : NetSpec Separated.coefficient := exact_bound.netSpec
theorem networks_direct : NetSpec Separated.coefficient := direct_networks

theorem analytic_formula : BoundSpec
    (416/99*(Real.log 2/(-Real.log (29144819/31250000))) +
      6*(Real.log 2/(-Real.log (8285/10000)))) := exact_bound

theorem fixed_rational : BoundSpec ((63868072131:ℝ)/1000000000) := fixed_certificate
theorem fixed_networks : NetSpec ((63868072131:ℝ)/1000000000) := fixed_rational.netSpec
theorem fixed_66 : BoundSpec 66 := boundSpec_of_certificate Separated.cert66
theorem fixed_65 : BoundSpec 65 := boundSpec_of_certificate Separated.cert65
theorem fixed_64 : BoundSpec 64 := boundSpec_of_certificate Separated.cert64
theorem fixed_63_95 : BoundSpec (1279/20) := boundSpec_of_certificate Separated.cert63_95
theorem fixed_63_9 : BoundSpec (639/10) := boundSpec_of_certificate Separated.cert63_9
theorem previous_bound : BoundSpec Second.coefficient := Second.eventual
theorem previous_networks : NetSpec Second.coefficient := previous_bound.netSpec

theorem affine64 (n : ℕ) (hn : 1 ≤ n) :
    (SortingDepth.minimum n:ℝ) ≤ 64*Real.logb 2 n+575445264 :=
  (Separated.affine_64 hn).minimum

theorem tail64 (n : ℕ) (hn : 2^17524535651 ≤ n) :
    (SortingDepth.minimum n:ℝ) ≤ 64*Real.logb 2 n :=
  (Separated.depth_64 hn).minimum

theorem affine6395 (n : ℕ) (hn : 1 ≤ n) :
    (SortingDepth.minimum n:ℝ) ≤ (1279/20)*Real.logb 2 n+931754879 :=
  (Separated.affine_63_95 hn).minimum

theorem tail6395 (n : ℕ) (hn : 2^45728438918 ≤ n) :
    (SortingDepth.minimum n:ℝ) ≤ (1279/20)*Real.logb 2 n :=
  (Separated.depth_63_95 hn).minimum

theorem affine639 (n : ℕ) (hn : 1 ≤ n) :
    (SortingDepth.minimum n:ℝ) ≤ (639/10)*Real.logb 2 n+2411566171 :=
  (Separated.affine_63_9 hn).minimum

theorem tail639 (n : ℕ) (hn : 2^304080432569 ≤ n) :
    (SortingDepth.minimum n:ℝ) ≤ (639/10)*Real.logb 2 n :=
  (Separated.depth_63_9 hn).minimum

theorem affine65 (n : ℕ) (hn : 1 ≤ n) :
    (SortingDepth.minimum n:ℝ) ≤ 65*Real.logb 2 n+67492567 :=
  (Separated.affine_65 hn).minimum

theorem tail65 (n : ℕ) (hn : 2^234677748 ≤ n) :
    (SortingDepth.minimum n:ℝ) ≤ 65*Real.logb 2 n :=
  (Separated.depth_65 hn).minimum

theorem affine66 (n : ℕ) (hn : 1 ≤ n) :
    (SortingDepth.minimum n:ℝ) ≤ 66*Real.logb 2 n+33011750 :=
  (Separated.affine_66 hn).minimum

theorem tail66 (n : ℕ) (hn : 2^66421681 ≤ n) :
    (SortingDepth.minimum n:ℝ) ≤ 66*Real.logb 2 n :=
  (Separated.depth_66 hn).minimum

theorem analytic_every_width (n : ℕ) (hn : 1 ≤ n) :
    (SortingDepth.minimum n:ℝ) ≤ Separated.coefficient*Real.logb 2 n+
      16050*Real.sqrt (Real.logb 2 n*(1+Real.logb 2 (1+Real.logb 2 n)/128)) :=
  (Separated.Envelope.bound hn).minimum

theorem analytic_prefix (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 2^126) :
    (SortingDepth.minimum n:ℝ) ≤ Separated.coefficient*Real.logb 2 n :=
  Separated.prefix_coefficient hn hu

theorem exact_tail_witness (n : ℕ) (hn : 2^304080432569 ≤ n) :
    ∃ G : ComparatorNetwork n, ComparatorNetwork.Sorts.{0} G ∧
      (G.depth:ℝ) ≤ (639/10)*Real.logb 2 n :=
  Separated.depth_63_9 hn

#check exact_bound
#check networks
#check networks_direct
#check analytic_formula
#check fixed_rational
#check fixed_networks
#check fixed_66
#check fixed_65
#check fixed_64
#check fixed_63_95
#check fixed_63_9
#check affine639
#check tail639
#check previous_bound
#check previous_networks
#check affine64
#check tail64
#check affine6395
#check tail6395
#check affine65
#check tail65
#check affine66
#check tail66
#check analytic_every_width
#check analytic_prefix
#check exact_tail_witness
#check Separated.all_rows
#check Separated.same_wiring
#check Separated.verified_affine_63_868072131
#check Separated.verified_depth_63_868072131
#check Separated.price_infimum
#check Separated.coefficient_interval
#check Separated.improvement
#check Separated.Envelope.bound
#check Separated.support_gain
#check Second.same_wiring
#check Refined.same_wiring
#check Range66.all_rows

#print axioms UpperBoundContrib.candidate_bound
#print axioms exact_bound
#print axioms networks
#print axioms networks_direct
#print axioms analytic_formula
#print axioms fixed_rational
#print axioms fixed_networks
#print axioms fixed_66
#print axioms fixed_65
#print axioms fixed_64
#print axioms fixed_63_95
#print axioms fixed_63_9
#print axioms affine639
#print axioms tail639
#print axioms previous_bound
#print axioms previous_networks
#print axioms affine64
#print axioms tail64
#print axioms affine6395
#print axioms tail6395
#print axioms affine65
#print axioms tail65
#print axioms affine66
#print axioms tail66
#print axioms analytic_every_width
#print axioms analytic_prefix
#print axioms exact_tail_witness

end FaceReview
