import AKS701.FineAudit

/-! Pair with Verify.lean, which covers the first three branches
and the earlier proofs. This file inspects the new declarations.
Neither changes the elaborator or the kernel. -/

#print AKS701.Law.Fine.β
#print AKS701.Law.Fine.T
#print AKS701.Law.Fine.best
#print AKS701.Law.Fine.Closure
#print AKS701.Law.Fine.Packed
#print AKS701.Loom.entropyBits
#print AKS701.Loom.childBits
#print AKS701.Loom.fineBits
#print AKS701.Loom.priorBits
#print AKS701.Loom.liftBits
#print AKS701.Loom.shortBits
#print AKS701.Loom.Box
#print AKS701.Loom.Heights
#print AKS701.Loom.Grouped.Checks
#print AKS701.Loom.Grouped.Pays
#print AKS701.Loom.Param.slope
#print AKS701.Loom.Param.fixed
#print AKS701.Charged.Path.Admissible
#print AKS701.Charged.Path.Short
#print AKS701.Refined.Branch.ρ
#print AKS701.Refined.Branch.σ
#print AKS701.Refined.Branch.γ
#print AKS701.Refined.Branch.ξ
#print AKS701.Refined.Branch.Q
#print AKS701.Refined.Branch.cap
#print AKS701.Refined.Branch.barrier
#print AKS701.Refined.Branch.floorPrice
#print AKS701.Refined.coefficient
#print AKS701.Refined.pick
#print AKS701.Refined.logCut
#print AKS701.Refined.overhead
#print AKS701.Refined.Envelope.scale
#print AKS701.Refined.Envelope.price
#print AKS701.Refined.Envelope.relaxed
#print AKS701.Refined.CellOK
#print AKS701.Refined.Row
#print AKS701.Refined.Table

#check AKS701.Law.Fine.information
#check AKS701.Law.Fine.asymmetric
#check AKS701.Law.Fine.two_powers
#check AKS701.Law.Fine.add_noise
#check AKS701.Law.Fine.coarse
#check AKS701.Law.Fine.dominates
#check AKS701.Law.Fine.best_lo
#check AKS701.Law.Fine.best_noise
#check AKS701.Law.Fine.contract_four
#check AKS701.Law.Fine.Packed.next
#check AKS701.Law.Fine.packed
#check AKS701.Loom.lift_spec
#check AKS701.Loom.short_spec
#check AKS701.Loom.child_eq
#check AKS701.Loom.child_line
#check AKS701.Loom.fine_eq
#check AKS701.Loom.fine_line
#check AKS701.Loom.entropy_line
#check AKS701.Loom.fast_potential
#check AKS701.Loom.fast_cost
#check AKS701.Loom.prep_cost
#check AKS701.Loom.prepare
#check AKS701.Loom.splitter
#check AKS701.Loom.evolve
#check AKS701.Loom.start
#check AKS701.Loom.power
#check AKS701.Loom.network_power
#check AKS701.Loom.arbitrary
#check AKS701.Loom.at_log
#check AKS701.Loom.Grouped.short_test
#check AKS701.Loom.Grouped.all_sizes
#check AKS701.Loom.Grouped.from_power
#check AKS701.Refined.Branch.powers
#check AKS701.Refined.Branch.split_budget
#check AKS701.Refined.Branch.descend
#check AKS701.Refined.Branch.at_top
#check AKS701.Refined.Branch.forced
#check AKS701.Refined.Branch.short_floor
#check AKS701.Refined.Branch.price_floor
#check AKS701.Refined.Branch.floor_interval
#check AKS701.Refined.Branch.actual
#check AKS701.Refined.Branch.actual_short
#check AKS701.Refined.Branch.actual_floor
#check AKS701.Refined.Branch.gap
#check AKS701.Refined.Branch.remaining
#check AKS701.Refined.difference
#check AKS701.Refined.coefficient_interval
#check AKS701.Refined.improvement
#check AKS701.Refined.short_lower
#check AKS701.Refined.short_upper
#check AKS701.Refined.strict_price
#check AKS701.Refined.level_price
#check AKS701.Refined.approach
#check AKS701.Refined.price_infimum
#check AKS701.Refined.affine_above
#check AKS701.Refined.limsup_bound
#check AKS701.Refined.epsilon_bound
#check AKS701.Refined.eventual_networks
#check AKS701.Refined.eventual
#check AKS701.Refined.last_cell
#check AKS701.Refined.single_65
#check AKS701.Refined.switched_65
#check AKS701.Refined.switched_64_99
#check AKS701.Refined.switched_64_98
#check AKS701.Refined.tail_price_65
#check AKS701.Refined.power_65
#check AKS701.Refined.at_charged
#check AKS701.Refined.prefix_coefficient
#check AKS701.Refined.Envelope.fixed_floor
#check AKS701.Refined.Envelope.level_floor
#check AKS701.Refined.Envelope.price_floor
#check AKS701.Refined.Envelope.relaxed_floor
#check AKS701.Refined.Envelope.power_floor
#check AKS701.Refined.Envelope.no_fixed_price
#check AKS701.Refined.Envelope.no_fixed_relaxed
#check AKS701.Refined.Envelope.fees
#check AKS701.Refined.Envelope.level
#check AKS701.Refined.Envelope.price_upper
#check AKS701.Refined.Envelope.bound
#check AKS701.Refined.affine_65
#check AKS701.Refined.depth_65
#check AKS701.Refined.affine_64_99
#check AKS701.Refined.depth_64_99
#check AKS701.Refined.affine_64_98
#check AKS701.Refined.depth_64_98
#check AKS701.Refined.affine_64_976
#check AKS701.Refined.depth_64_976
#check AKS701.Refined.affine_64_9753
#check AKS701.Refined.depth_64_9753
#check AKS701.Refined.affine_64_97521239121585
#check AKS701.Refined.depth_64_97521239121585
#check AKS701.Refined.affine_64_975
#check AKS701.Refined.depth_64_975
#check AKS701.Refined.affine_64_974
#check AKS701.Refined.depth_64_974
#check AKS701.Refined.affine_64_9736
#check AKS701.Refined.depth_64_9736
#check AKS701.Refined.affine_64_97351
#check AKS701.Refined.depth_64_97351
#check AKS701.Refined.affine_64_973508
#check AKS701.Refined.depth_64_973508
#check AKS701.Refined.affine_64_97350749
#check AKS701.Refined.depth_64_97350749
#check AKS701.Refined.affine_64_973507488763
#check AKS701.Refined.depth_64_973507488763
#check AKS701.Refined.affine_64_97350748876284
#check AKS701.Refined.depth_64_97350748876284
#check AKS701.Refined.verified_affine_65
#check AKS701.Refined.verified_depth_65
#check AKS701.Refined.verified_affine_64_99
#check AKS701.Refined.verified_depth_64_99
#check AKS701.Refined.verified_affine_64_975
#check AKS701.Refined.verified_depth_64_975
#check AKS701.Refined.verified_affine_64_97350748876284
#check AKS701.Refined.verified_depth_64_97350748876284
#check AKS701.Refined.verified_envelope
#check AKS701.Refined.all_rows
#check AKS701.Refined.same_wiring

#print axioms AKS701.Law.Fine.information
#print axioms AKS701.Law.Fine.asymmetric
#print axioms AKS701.Law.Fine.two_powers
#print axioms AKS701.Law.Fine.add_noise
#print axioms AKS701.Law.Fine.coarse
#print axioms AKS701.Law.Fine.dominates
#print axioms AKS701.Law.Fine.best_lo
#print axioms AKS701.Law.Fine.best_noise
#print axioms AKS701.Law.Fine.contract_four
#print axioms AKS701.Law.Fine.Packed.next
#print axioms AKS701.Law.Fine.packed
#print axioms AKS701.Loom.lift_spec
#print axioms AKS701.Loom.short_spec
#print axioms AKS701.Loom.child_eq
#print axioms AKS701.Loom.child_line
#print axioms AKS701.Loom.fine_eq
#print axioms AKS701.Loom.fine_line
#print axioms AKS701.Loom.entropy_line
#print axioms AKS701.Loom.fast_potential
#print axioms AKS701.Loom.fast_cost
#print axioms AKS701.Loom.prep_cost
#print axioms AKS701.Loom.prepare
#print axioms AKS701.Loom.splitter
#print axioms AKS701.Loom.evolve
#print axioms AKS701.Loom.start
#print axioms AKS701.Loom.power
#print axioms AKS701.Loom.network_power
#print axioms AKS701.Loom.arbitrary
#print axioms AKS701.Loom.at_log
#print axioms AKS701.Loom.Grouped.short_test
#print axioms AKS701.Loom.Grouped.all_sizes
#print axioms AKS701.Loom.Grouped.from_power
#print axioms AKS701.Refined.Branch.powers
#print axioms AKS701.Refined.Branch.split_budget
#print axioms AKS701.Refined.Branch.descend
#print axioms AKS701.Refined.Branch.at_top
#print axioms AKS701.Refined.Branch.forced
#print axioms AKS701.Refined.Branch.short_floor
#print axioms AKS701.Refined.Branch.price_floor
#print axioms AKS701.Refined.Branch.floor_interval
#print axioms AKS701.Refined.Branch.actual
#print axioms AKS701.Refined.Branch.actual_short
#print axioms AKS701.Refined.Branch.actual_floor
#print axioms AKS701.Refined.Branch.gap
#print axioms AKS701.Refined.Branch.remaining
#print axioms AKS701.Refined.difference
#print axioms AKS701.Refined.coefficient_interval
#print axioms AKS701.Refined.improvement
#print axioms AKS701.Refined.short_lower
#print axioms AKS701.Refined.short_upper
#print axioms AKS701.Refined.strict_price
#print axioms AKS701.Refined.level_price
#print axioms AKS701.Refined.approach
#print axioms AKS701.Refined.price_infimum
#print axioms AKS701.Refined.affine_above
#print axioms AKS701.Refined.limsup_bound
#print axioms AKS701.Refined.epsilon_bound
#print axioms AKS701.Refined.eventual_networks
#print axioms AKS701.Refined.eventual
#print axioms AKS701.Refined.last_cell
#print axioms AKS701.Refined.single_65
#print axioms AKS701.Refined.switched_65
#print axioms AKS701.Refined.switched_64_99
#print axioms AKS701.Refined.switched_64_98
#print axioms AKS701.Refined.tail_price_65
#print axioms AKS701.Refined.power_65
#print axioms AKS701.Refined.at_charged
#print axioms AKS701.Refined.prefix_coefficient
#print axioms AKS701.Refined.Envelope.fixed_floor
#print axioms AKS701.Refined.Envelope.level_floor
#print axioms AKS701.Refined.Envelope.price_floor
#print axioms AKS701.Refined.Envelope.relaxed_floor
#print axioms AKS701.Refined.Envelope.power_floor
#print axioms AKS701.Refined.Envelope.no_fixed_price
#print axioms AKS701.Refined.Envelope.no_fixed_relaxed
#print axioms AKS701.Refined.Envelope.fees
#print axioms AKS701.Refined.Envelope.level
#print axioms AKS701.Refined.Envelope.price_upper
#print axioms AKS701.Refined.Envelope.bound
#print axioms AKS701.Refined.affine_65
#print axioms AKS701.Refined.depth_65
#print axioms AKS701.Refined.affine_64_99
#print axioms AKS701.Refined.depth_64_99
#print axioms AKS701.Refined.affine_64_98
#print axioms AKS701.Refined.depth_64_98
#print axioms AKS701.Refined.affine_64_976
#print axioms AKS701.Refined.depth_64_976
#print axioms AKS701.Refined.affine_64_9753
#print axioms AKS701.Refined.depth_64_9753
#print axioms AKS701.Refined.affine_64_97521239121585
#print axioms AKS701.Refined.depth_64_97521239121585
#print axioms AKS701.Refined.affine_64_975
#print axioms AKS701.Refined.depth_64_975
#print axioms AKS701.Refined.affine_64_974
#print axioms AKS701.Refined.depth_64_974
#print axioms AKS701.Refined.affine_64_9736
#print axioms AKS701.Refined.depth_64_9736
#print axioms AKS701.Refined.affine_64_97351
#print axioms AKS701.Refined.depth_64_97351
#print axioms AKS701.Refined.affine_64_973508
#print axioms AKS701.Refined.depth_64_973508
#print axioms AKS701.Refined.affine_64_97350749
#print axioms AKS701.Refined.depth_64_97350749
#print axioms AKS701.Refined.affine_64_973507488763
#print axioms AKS701.Refined.depth_64_973507488763
#print axioms AKS701.Refined.affine_64_97350748876284
#print axioms AKS701.Refined.depth_64_97350748876284
#print axioms AKS701.Refined.verified_affine_65
#print axioms AKS701.Refined.verified_depth_65
#print axioms AKS701.Refined.verified_affine_64_99
#print axioms AKS701.Refined.verified_depth_64_99
#print axioms AKS701.Refined.verified_affine_64_975
#print axioms AKS701.Refined.verified_depth_64_975
#print axioms AKS701.Refined.verified_affine_64_97350748876284
#print axioms AKS701.Refined.verified_depth_64_97350748876284
#print axioms AKS701.Refined.verified_envelope
#print axioms AKS701.Refined.all_rows
#print axioms AKS701.Refined.same_wiring
