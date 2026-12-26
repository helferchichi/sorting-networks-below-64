import AKS701.ChildAudit

/-! The three-potential theorem and the earlier results it uses. -/

#print AKS701.Law.SparseBarrier.Test
#print AKS701.Law.SparseBarrier.Admissible
#print AKS701.Law.SparseBarrier.Exponent
#print AKS701.Law.Fusion.R
#print AKS701.Law.Fusion.A
#print AKS701.Law.Fusion.S
#print AKS701.Law.Fusion.best
#print AKS701.Law.Fusion.Closure
#print AKS701.Law.Child.β
#print AKS701.Law.Child.T
#print AKS701.Law.Child.best
#print AKS701.Law.Child.Closure
#print AKS701.Law.Child.Packed
#print AKS701.Law.I
#print AKS701.Law.J
#print AKS701.Law.Split
#print AKS701.Fused.coefficient
#print AKS701.Weave.entropyBits
#print AKS701.Weave.childBits
#print AKS701.Weave.liftBits
#print AKS701.Weave.shortBits
#print AKS701.Weave.Box
#print AKS701.Weave.Heights
#print AKS701.Weave.Grouped.Checks
#print AKS701.Weave.Grouped.Pays
#print AKS701.Weave.Param.slope
#print AKS701.Weave.Param.fixed
#print AKS701.Charged.coefficient
#print AKS701.Charged.pick
#print AKS701.Charged.logCut
#print AKS701.Charged.overhead
#print AKS701.Charged.Envelope.scale
#print AKS701.Charged.Envelope.price
#print AKS701.Charged.Envelope.relaxed
#print AKS701.Charged.Path.Admissible
#print AKS701.Charged.Path.Short
#print AKS701.Charged.Path.floorPrice
#print AKS701.Charged.CellOK
#print AKS701.Charged.Row
#print AKS701.Charged.Table

#check AKS701.Law.SparseBarrier.corrected_power
#check AKS701.Law.SparseBarrier.new_factors
#check AKS701.Law.SparseBarrier.necessary
#check AKS701.Law.SparseBarrier.price_793
#check AKS701.Law.SparseBarrier.price_four_fifths
#check AKS701.Law.Fusion.slope
#check AKS701.Law.Fusion.start
#check AKS701.Law.Fusion.linear
#check AKS701.Law.Fusion.edge
#check AKS701.Law.Fusion.dominates
#check AKS701.Law.Fusion.contract_both
#check AKS701.Law.Fusion.best_noise
#check AKS701.Law.Fusion.best_bound
#check AKS701.Law.Fusion.Packed.next
#check AKS701.Law.Fusion.packed
#check AKS701.Stream.fast_cost
#check AKS701.Stream.prepare
#check AKS701.Stream.network_power
#check AKS701.Fused.coefficient_interval
#check AKS701.Fused.improvement
#check AKS701.Fused.strict_price
#check AKS701.Fused.level_price
#check AKS701.Fused.approach
#check AKS701.Fused.price_infimum
#check AKS701.Fused.affine_above
#check AKS701.Fused.limsup_bound
#check AKS701.Fused.eventual_networks
#check AKS701.Fused.eventual
#check AKS701.Law.Child.information
#check AKS701.Law.Child.asymmetric
#check AKS701.Law.Child.two_powers
#check AKS701.Law.Child.add_noise
#check AKS701.Law.Child.coarse
#check AKS701.Law.Child.dominates
#check AKS701.Law.Child.best_lo
#check AKS701.Law.Child.best_noise
#check AKS701.Law.Child.contract_three
#check AKS701.Law.Child.Packed.next
#check AKS701.Law.Child.packed
#check AKS701.Weave.lift_spec
#check AKS701.Weave.short_spec
#check AKS701.Weave.child_eq
#check AKS701.Weave.child_line
#check AKS701.Weave.entropy_line
#check AKS701.Weave.fast_potential
#check AKS701.Weave.fast_cost
#check AKS701.Weave.prep_cost
#check AKS701.Weave.prepare
#check AKS701.Weave.splitter
#check AKS701.Weave.evolve
#check AKS701.Weave.start
#check AKS701.Weave.power
#check AKS701.Weave.network_power
#check AKS701.Weave.arbitrary
#check AKS701.Weave.at_log
#check AKS701.Weave.Grouped.short_test
#check AKS701.Weave.Grouped.all_sizes
#check AKS701.Weave.Grouped.from_power
#check AKS701.Charged.Path.endpoint
#check AKS701.Charged.Path.step
#check AKS701.Charged.Path.path
#check AKS701.Charged.Path.forced_decay
#check AKS701.Charged.Path.short_floor
#check AKS701.Charged.Path.actual
#check AKS701.Charged.Path.actual_short
#check AKS701.Charged.Path.price_floor
#check AKS701.Charged.Path.actual_floor
#check AKS701.Charged.Path.gap
#check AKS701.Charged.difference
#check AKS701.Charged.coefficient_interval
#check AKS701.Charged.improvement
#check AKS701.Charged.short_lower
#check AKS701.Charged.short_upper
#check AKS701.Charged.strict_price
#check AKS701.Charged.level_price
#check AKS701.Charged.approach
#check AKS701.Charged.price_infimum
#check AKS701.Charged.affine_above
#check AKS701.Charged.limsup_bound
#check AKS701.Charged.epsilon_bound
#check AKS701.Charged.eventual_networks
#check AKS701.Charged.eventual
#check AKS701.Charged.last_cell
#check AKS701.Charged.single_66
#check AKS701.Charged.affine_66
#check AKS701.Charged.switched_66
#check AKS701.Charged.tail_price_66
#check AKS701.Charged.power_66
#check AKS701.Charged.tail_price_65
#check AKS701.Charged.power_65
#check AKS701.Charged.at_previous
#check AKS701.Charged.at_grouped
#check AKS701.Charged.at_fused
#check AKS701.Charged.product_separation
#check AKS701.Charged.prefix_128
#check AKS701.Charged.prefix_coefficient
#check AKS701.Charged.Envelope.fixed_floor
#check AKS701.Charged.Envelope.level_floor
#check AKS701.Charged.Envelope.price_floor
#check AKS701.Charged.Envelope.relaxed_floor
#check AKS701.Charged.Envelope.power_floor
#check AKS701.Charged.Envelope.fees
#check AKS701.Charged.Envelope.level
#check AKS701.Charged.Envelope.affine
#check AKS701.Charged.Envelope.no_fixed_relaxed
#check AKS701.Charged.Envelope.no_fixed_price
#check AKS701.Charged.Envelope.power_zero_66
#check AKS701.Charged.Envelope.power_offset_66
#check AKS701.Charged.Envelope.power_zero_65
#check AKS701.Charged.Envelope.power_offset_65
#check AKS701.Charged.Envelope.price_upper
#check AKS701.Charged.Envelope.bound
#check AKS701.Charged.affine_70
#check AKS701.Charged.depth_70
#check AKS701.Charged.affine_68
#check AKS701.Charged.depth_68
#check AKS701.Charged.affine_67
#check AKS701.Charged.depth_67
#check AKS701.Charged.depth_66
#check AKS701.Charged.affine_65_79809197
#check AKS701.Charged.depth_65_79809197
#check AKS701.Charged.affine_65_75
#check AKS701.Charged.depth_65_75
#check AKS701.Charged.affine_65_5
#check AKS701.Charged.depth_65_5
#check AKS701.Charged.affine_65_3
#check AKS701.Charged.depth_65_3
#check AKS701.Charged.affine_65_25
#check AKS701.Charged.depth_65_25
#check AKS701.Charged.affine_65_24
#check AKS701.Charged.depth_65_24
#check AKS701.Charged.affine_65_238714537011
#check AKS701.Charged.depth_65_238714537011
#check AKS701.Charged.affine_65_2
#check AKS701.Charged.depth_65_2
#check AKS701.Charged.affine_65_15
#check AKS701.Charged.depth_65_15
#check AKS701.Charged.affine_65_12
#check AKS701.Charged.depth_65_12
#check AKS701.Charged.affine_65_114
#check AKS701.Charged.depth_65_114
#check AKS701.Charged.affine_65_113855058696
#check AKS701.Charged.depth_65_113855058696
#check AKS701.Charged.affine_65_1
#check AKS701.Charged.depth_65_1
#check AKS701.Charged.affine_65_05
#check AKS701.Charged.depth_65_05
#check AKS701.Charged.affine_65
#check AKS701.Charged.depth_65
#check AKS701.Charged.affine_64_99
#check AKS701.Charged.depth_64_99
#check AKS701.Charged.affine_64_98
#check AKS701.Charged.depth_64_98
#check AKS701.Charged.affine_64_976
#check AKS701.Charged.depth_64_976
#check AKS701.Charged.affine_64_9753
#check AKS701.Charged.depth_64_9753
#check AKS701.Charged.affine_64_97522
#check AKS701.Charged.depth_64_97522
#check AKS701.Charged.affine_64_975213
#check AKS701.Charged.depth_64_975213
#check AKS701.Charged.affine_64_9752124
#check AKS701.Charged.depth_64_9752124
#check AKS701.Charged.affine_64_975212391216
#check AKS701.Charged.depth_64_975212391216
#check AKS701.Charged.affine_64_97521239121586
#check AKS701.Charged.depth_64_97521239121586
#check AKS701.Charged.verified_affine_66
#check AKS701.Charged.verified_depth_66
#check AKS701.Charged.verified_affine_65
#check AKS701.Charged.verified_depth_65
#check AKS701.Charged.verified_affine_64_99
#check AKS701.Charged.verified_depth_64_99
#check AKS701.Charged.verified_affine_64_97521239121586
#check AKS701.Charged.verified_depth_64_97521239121586
#check AKS701.Charged.verified_envelope
#check AKS701.Charged.all_rows
#check AKS701.Charged.same_wiring

#print axioms AKS701.Law.SparseBarrier.corrected_power
#print axioms AKS701.Law.SparseBarrier.new_factors
#print axioms AKS701.Law.SparseBarrier.necessary
#print axioms AKS701.Law.SparseBarrier.price_793
#print axioms AKS701.Law.SparseBarrier.price_four_fifths
#print axioms AKS701.Law.Fusion.slope
#print axioms AKS701.Law.Fusion.start
#print axioms AKS701.Law.Fusion.linear
#print axioms AKS701.Law.Fusion.edge
#print axioms AKS701.Law.Fusion.dominates
#print axioms AKS701.Law.Fusion.contract_both
#print axioms AKS701.Law.Fusion.best_noise
#print axioms AKS701.Law.Fusion.best_bound
#print axioms AKS701.Law.Fusion.Packed.next
#print axioms AKS701.Law.Fusion.packed
#print axioms AKS701.Stream.fast_cost
#print axioms AKS701.Stream.prepare
#print axioms AKS701.Stream.network_power
#print axioms AKS701.Fused.coefficient_interval
#print axioms AKS701.Fused.improvement
#print axioms AKS701.Fused.strict_price
#print axioms AKS701.Fused.level_price
#print axioms AKS701.Fused.approach
#print axioms AKS701.Fused.price_infimum
#print axioms AKS701.Fused.affine_above
#print axioms AKS701.Fused.limsup_bound
#print axioms AKS701.Fused.eventual_networks
#print axioms AKS701.Fused.eventual
#print axioms AKS701.Law.Child.information
#print axioms AKS701.Law.Child.asymmetric
#print axioms AKS701.Law.Child.two_powers
#print axioms AKS701.Law.Child.add_noise
#print axioms AKS701.Law.Child.coarse
#print axioms AKS701.Law.Child.dominates
#print axioms AKS701.Law.Child.best_lo
#print axioms AKS701.Law.Child.best_noise
#print axioms AKS701.Law.Child.contract_three
#print axioms AKS701.Law.Child.Packed.next
#print axioms AKS701.Law.Child.packed
#print axioms AKS701.Weave.lift_spec
#print axioms AKS701.Weave.short_spec
#print axioms AKS701.Weave.child_eq
#print axioms AKS701.Weave.child_line
#print axioms AKS701.Weave.entropy_line
#print axioms AKS701.Weave.fast_potential
#print axioms AKS701.Weave.fast_cost
#print axioms AKS701.Weave.prep_cost
#print axioms AKS701.Weave.prepare
#print axioms AKS701.Weave.splitter
#print axioms AKS701.Weave.evolve
#print axioms AKS701.Weave.start
#print axioms AKS701.Weave.power
#print axioms AKS701.Weave.network_power
#print axioms AKS701.Weave.arbitrary
#print axioms AKS701.Weave.at_log
#print axioms AKS701.Weave.Grouped.short_test
#print axioms AKS701.Weave.Grouped.all_sizes
#print axioms AKS701.Weave.Grouped.from_power
#print axioms AKS701.Charged.Path.endpoint
#print axioms AKS701.Charged.Path.step
#print axioms AKS701.Charged.Path.path
#print axioms AKS701.Charged.Path.forced_decay
#print axioms AKS701.Charged.Path.short_floor
#print axioms AKS701.Charged.Path.actual
#print axioms AKS701.Charged.Path.actual_short
#print axioms AKS701.Charged.Path.price_floor
#print axioms AKS701.Charged.Path.actual_floor
#print axioms AKS701.Charged.Path.gap
#print axioms AKS701.Charged.difference
#print axioms AKS701.Charged.coefficient_interval
#print axioms AKS701.Charged.improvement
#print axioms AKS701.Charged.short_lower
#print axioms AKS701.Charged.short_upper
#print axioms AKS701.Charged.strict_price
#print axioms AKS701.Charged.level_price
#print axioms AKS701.Charged.approach
#print axioms AKS701.Charged.price_infimum
#print axioms AKS701.Charged.affine_above
#print axioms AKS701.Charged.limsup_bound
#print axioms AKS701.Charged.epsilon_bound
#print axioms AKS701.Charged.eventual_networks
#print axioms AKS701.Charged.eventual
#print axioms AKS701.Charged.last_cell
#print axioms AKS701.Charged.single_66
#print axioms AKS701.Charged.affine_66
#print axioms AKS701.Charged.switched_66
#print axioms AKS701.Charged.tail_price_66
#print axioms AKS701.Charged.power_66
#print axioms AKS701.Charged.tail_price_65
#print axioms AKS701.Charged.power_65
#print axioms AKS701.Charged.at_previous
#print axioms AKS701.Charged.at_grouped
#print axioms AKS701.Charged.at_fused
#print axioms AKS701.Charged.product_separation
#print axioms AKS701.Charged.prefix_128
#print axioms AKS701.Charged.prefix_coefficient
#print axioms AKS701.Charged.Envelope.fixed_floor
#print axioms AKS701.Charged.Envelope.level_floor
#print axioms AKS701.Charged.Envelope.price_floor
#print axioms AKS701.Charged.Envelope.relaxed_floor
#print axioms AKS701.Charged.Envelope.power_floor
#print axioms AKS701.Charged.Envelope.fees
#print axioms AKS701.Charged.Envelope.level
#print axioms AKS701.Charged.Envelope.affine
#print axioms AKS701.Charged.Envelope.no_fixed_relaxed
#print axioms AKS701.Charged.Envelope.no_fixed_price
#print axioms AKS701.Charged.Envelope.power_zero_66
#print axioms AKS701.Charged.Envelope.power_offset_66
#print axioms AKS701.Charged.Envelope.power_zero_65
#print axioms AKS701.Charged.Envelope.power_offset_65
#print axioms AKS701.Charged.Envelope.price_upper
#print axioms AKS701.Charged.Envelope.bound
#print axioms AKS701.Charged.affine_70
#print axioms AKS701.Charged.depth_70
#print axioms AKS701.Charged.affine_68
#print axioms AKS701.Charged.depth_68
#print axioms AKS701.Charged.affine_67
#print axioms AKS701.Charged.depth_67
#print axioms AKS701.Charged.depth_66
#print axioms AKS701.Charged.affine_65_79809197
#print axioms AKS701.Charged.depth_65_79809197
#print axioms AKS701.Charged.affine_65_75
#print axioms AKS701.Charged.depth_65_75
#print axioms AKS701.Charged.affine_65_5
#print axioms AKS701.Charged.depth_65_5
#print axioms AKS701.Charged.affine_65_3
#print axioms AKS701.Charged.depth_65_3
#print axioms AKS701.Charged.affine_65_25
#print axioms AKS701.Charged.depth_65_25
#print axioms AKS701.Charged.affine_65_24
#print axioms AKS701.Charged.depth_65_24
#print axioms AKS701.Charged.affine_65_238714537011
#print axioms AKS701.Charged.depth_65_238714537011
#print axioms AKS701.Charged.affine_65_2
#print axioms AKS701.Charged.depth_65_2
#print axioms AKS701.Charged.affine_65_15
#print axioms AKS701.Charged.depth_65_15
#print axioms AKS701.Charged.affine_65_12
#print axioms AKS701.Charged.depth_65_12
#print axioms AKS701.Charged.affine_65_114
#print axioms AKS701.Charged.depth_65_114
#print axioms AKS701.Charged.affine_65_113855058696
#print axioms AKS701.Charged.depth_65_113855058696
#print axioms AKS701.Charged.affine_65_1
#print axioms AKS701.Charged.depth_65_1
#print axioms AKS701.Charged.affine_65_05
#print axioms AKS701.Charged.depth_65_05
#print axioms AKS701.Charged.affine_65
#print axioms AKS701.Charged.depth_65
#print axioms AKS701.Charged.affine_64_99
#print axioms AKS701.Charged.depth_64_99
#print axioms AKS701.Charged.affine_64_98
#print axioms AKS701.Charged.depth_64_98
#print axioms AKS701.Charged.affine_64_976
#print axioms AKS701.Charged.depth_64_976
#print axioms AKS701.Charged.affine_64_9753
#print axioms AKS701.Charged.depth_64_9753
#print axioms AKS701.Charged.affine_64_97522
#print axioms AKS701.Charged.depth_64_97522
#print axioms AKS701.Charged.affine_64_975213
#print axioms AKS701.Charged.depth_64_975213
#print axioms AKS701.Charged.affine_64_9752124
#print axioms AKS701.Charged.depth_64_9752124
#print axioms AKS701.Charged.affine_64_975212391216
#print axioms AKS701.Charged.depth_64_975212391216
#print axioms AKS701.Charged.affine_64_97521239121586
#print axioms AKS701.Charged.depth_64_97521239121586
#print axioms AKS701.Charged.verified_affine_66
#print axioms AKS701.Charged.verified_depth_66
#print axioms AKS701.Charged.verified_affine_65
#print axioms AKS701.Charged.verified_depth_65
#print axioms AKS701.Charged.verified_affine_64_99
#print axioms AKS701.Charged.verified_depth_64_99
#print axioms AKS701.Charged.verified_affine_64_97521239121586
#print axioms AKS701.Charged.verified_depth_64_97521239121586
#print axioms AKS701.Charged.verified_envelope
#print axioms AKS701.Charged.all_rows
#print axioms AKS701.Charged.same_wiring

/-! Inspect the potential, grouped schedules, explicit wires and analytic limit.
The earlier range tests follow. -/

#print AKS701.Achieved
#print AKS701.Pulse.Box
#print AKS701.Pulse.Heights
#print AKS701.Pulse.Grouped.Checks
#print AKS701.Pulse.Grouped.Pays
#print AKS701.Pulse.Param.saving
#print AKS701.Pulse.Param.slope
#print AKS701.Pulse.Param.fixed
#print AKS701.Grouped.cost
#print AKS701.Grouped.a
#print AKS701.Grouped.b
#print AKS701.Grouped.coefficient
#print AKS701.Grouped.pick
#print AKS701.Grouped.overhead
#print AKS701.Grouped.logCut
#print AKS701.Grouped.Envelope.price
#print AKS701.Grouped.Envelope.relaxed
#print AKS701.Grouped.Envelope.scale
#print AKS701.Grouped.Row
#print AKS701.Grouped.Table
#print AKS701.Law.h
#print AKS701.Law.X
#print AKS701.Law.H
#print AKS701.Law.Y
#print AKS701.Law.A₀
#print AKS701.Law.W
#print AKS701.Law.P
#print AKS701.Law.B₀
#print AKS701.Law.θ₀
#print AKS701.Law.φ₀
#print AKS701.Law.Limits.oldA
#print AKS701.Law.Limits.oldY
#print AKS701.Law.Limits.OldTest
#print AKS701.Law.CompressionTest
#print AKS701.Pulse.liftBits
#print AKS701.Pulse.shortBits
#print AKS701.Grouped.previous
#print AKS701.Grouped.intermediate
#print AKS701.Grouped.CellOK

#check AKS701.Law.Y_concave
#check AKS701.Law.valid.A_lower
#check AKS701.Law.valid.A_upper
#check AKS701.Law.Cert.log_bounds
#check AKS701.Law.Cert.young
#check AKS701.Law.Cert.edge_slope
#check AKS701.Law.Cert.edge_start
#check AKS701.Law.Cert.edge
#check AKS701.Law.Cert.concave_A
#check AKS701.Law.Cert.concave_K
#check AKS701.Law.Cert.Bound.mix
#check AKS701.Law.Cert.Bound.box
#check AKS701.Law.Cert.lineB_upper
#check AKS701.Law.Cert.upper
#check AKS701.Law.Cert.at_T
#check AKS701.Law.Cert.at_K
#check AKS701.Law.Cert.scaled
#check AKS701.Law.Cert.corner_bound
#check AKS701.Law.Cert.cover_sound
#check AKS701.Law.Cert.all
#check AKS701.Law.contract
#check AKS701.Law.compress
#check AKS701.Pulse.lift_spec
#check AKS701.Pulse.short_spec
#check AKS701.Pulse.Param.V_cover
#check AKS701.Pulse.power_line
#check AKS701.Pulse.fast_potential
#check AKS701.Pulse.fast_cost
#check AKS701.Grouped.gains
#check AKS701.Grouped.short_lower
#check AKS701.Grouped.short_upper
#check AKS701.Grouped.last_cell
#check AKS701.Grouped.switched_66
#check AKS701.Grouped.single_66
#check AKS701.Grouped.at_previous
#check AKS701.Grouped.finest
#check AKS701.Grouped.verified_affine_65_24
#check AKS701.Grouped.verified_depth_65_24
#check AKS701.Grouped.affine_70
#check AKS701.Grouped.depth_70
#check AKS701.Grouped.affine_68
#check AKS701.Grouped.depth_68
#check AKS701.Grouped.affine_67
#check AKS701.Grouped.depth_67
#check AKS701.Grouped.affine_66
#check AKS701.Grouped.depth_66
#check AKS701.Grouped.affine_65_79809197
#check AKS701.Grouped.depth_65_79809197
#check AKS701.Grouped.affine_65_75
#check AKS701.Grouped.depth_65_75
#check AKS701.Grouped.affine_65_5
#check AKS701.Grouped.depth_65_5
#check AKS701.Grouped.affine_65_3
#check AKS701.Grouped.depth_65_3
#check AKS701.Grouped.affine_65_25
#check AKS701.Grouped.depth_65_25
#check AKS701.Grouped.affine_65_24
#check AKS701.Grouped.depth_65_24
#check AKS701.Grouped.affine_65_239
#check AKS701.Grouped.depth_65_239
#check AKS701.Grouped.affine_65_23872
#check AKS701.Grouped.depth_65_23872
#check AKS701.Grouped.affine_65_23871454
#check AKS701.Grouped.depth_65_23871454
#check AKS701.Grouped.affine_65_238714537012
#check AKS701.Grouped.depth_65_238714537012
#check AKS701.Pulse.Grouped.compression
#check AKS701.Pulse.Grouped.ordering
#check AKS701.Pulse.Grouped.exchange
#check AKS701.Pulse.Grouped.short_test
#check AKS701.Pulse.Grouped.pay
#check AKS701.Pulse.Grouped.from_power
#check AKS701.Pulse.Grouped.all_sizes
#check AKS701.Pulse.Param.slope_eq
#check AKS701.Pulse.network_power
#check AKS701.Pulse.at_log
#check AKS701.Grouped.tail_price
#check AKS701.Grouped.power_66
#check AKS701.Grouped.cert66
#check AKS701.Grouped.comp_price
#check AKS701.Grouped.ord_price
#check AKS701.Grouped.coefficient_interval
#check AKS701.Grouped.strict_price
#check AKS701.Grouped.radix
#check AKS701.Grouped.level_price
#check AKS701.Grouped.approach
#check AKS701.Grouped.pick_price
#check AKS701.Grouped.price_infimum
#check AKS701.Grouped.affine_above
#check AKS701.Grouped.cert_above
#check AKS701.Grouped.limsup_bound
#check AKS701.Grouped.epsilon_bound
#check AKS701.Grouped.eventual_networks
#check AKS701.Grouped.eventual
#check AKS701.Grouped.Envelope.fees
#check AKS701.Grouped.Envelope.fixed_floor
#check AKS701.Grouped.Envelope.affine_price
#check AKS701.Grouped.Envelope.level_floor
#check AKS701.Grouped.Envelope.price_floor
#check AKS701.Grouped.Envelope.relaxed_floor
#check AKS701.Grouped.Envelope.power_floor
#check AKS701.Grouped.Envelope.no_fixed_relaxed
#check AKS701.Grouped.Envelope.power_zero_66
#check AKS701.Grouped.Envelope.power_offset_66
#check AKS701.Grouped.Envelope.price_upper
#check AKS701.Grouped.Envelope.no_fixed_price
#check AKS701.Grouped.Envelope.price_zero_66
#check AKS701.Grouped.Envelope.price_offset_66
#check AKS701.Grouped.Envelope.level
#check AKS701.Grouped.Envelope.affine
#check AKS701.Grouped.Envelope.bound
#check AKS701.Grouped.prefix_130
#check AKS701.Grouped.prefix_coefficient
#check AKS701.Grouped.verified_affine_66
#check AKS701.Grouped.verified_depth_66
#check AKS701.Grouped.verified_affine_65_238714537012
#check AKS701.Grouped.verified_depth_65_238714537012
#check AKS701.Grouped.all_rows
#check AKS701.Grouped.same_wiring

#print axioms AKS701.Law.Y_concave
#print axioms AKS701.Law.valid.A_lower
#print axioms AKS701.Law.valid.A_upper
#print axioms AKS701.Law.Cert.log_bounds
#print axioms AKS701.Law.Cert.young
#print axioms AKS701.Law.Cert.edge_slope
#print axioms AKS701.Law.Cert.edge_start
#print axioms AKS701.Law.Cert.edge
#print axioms AKS701.Law.Cert.concave_A
#print axioms AKS701.Law.Cert.concave_K
#print axioms AKS701.Law.Cert.Bound.mix
#print axioms AKS701.Law.Cert.Bound.box
#print axioms AKS701.Law.Cert.lineB_upper
#print axioms AKS701.Law.Cert.upper
#print axioms AKS701.Law.Cert.at_T
#print axioms AKS701.Law.Cert.at_K
#print axioms AKS701.Law.Cert.scaled
#print axioms AKS701.Law.Cert.corner_bound
#print axioms AKS701.Law.Cert.cover_sound
#print axioms AKS701.Law.Cert.all
#print axioms AKS701.Law.contract
#print axioms AKS701.Law.compress
#print axioms AKS701.Pulse.lift_spec
#print axioms AKS701.Pulse.short_spec
#print axioms AKS701.Pulse.Param.V_cover
#print axioms AKS701.Pulse.power_line
#print axioms AKS701.Pulse.fast_potential
#print axioms AKS701.Pulse.fast_cost
#print axioms AKS701.Grouped.gains
#print axioms AKS701.Grouped.short_lower
#print axioms AKS701.Grouped.short_upper
#print axioms AKS701.Grouped.last_cell
#print axioms AKS701.Grouped.switched_66
#print axioms AKS701.Grouped.single_66
#print axioms AKS701.Grouped.at_previous
#print axioms AKS701.Grouped.finest
#print axioms AKS701.Grouped.verified_affine_65_24
#print axioms AKS701.Grouped.verified_depth_65_24
#print axioms AKS701.Grouped.affine_70
#print axioms AKS701.Grouped.depth_70
#print axioms AKS701.Grouped.affine_68
#print axioms AKS701.Grouped.depth_68
#print axioms AKS701.Grouped.affine_67
#print axioms AKS701.Grouped.depth_67
#print axioms AKS701.Grouped.affine_66
#print axioms AKS701.Grouped.depth_66
#print axioms AKS701.Grouped.affine_65_79809197
#print axioms AKS701.Grouped.depth_65_79809197
#print axioms AKS701.Grouped.affine_65_75
#print axioms AKS701.Grouped.depth_65_75
#print axioms AKS701.Grouped.affine_65_5
#print axioms AKS701.Grouped.depth_65_5
#print axioms AKS701.Grouped.affine_65_3
#print axioms AKS701.Grouped.depth_65_3
#print axioms AKS701.Grouped.affine_65_25
#print axioms AKS701.Grouped.depth_65_25
#print axioms AKS701.Grouped.affine_65_24
#print axioms AKS701.Grouped.depth_65_24
#print axioms AKS701.Grouped.affine_65_239
#print axioms AKS701.Grouped.depth_65_239
#print axioms AKS701.Grouped.affine_65_23872
#print axioms AKS701.Grouped.depth_65_23872
#print axioms AKS701.Grouped.affine_65_23871454
#print axioms AKS701.Grouped.depth_65_23871454
#print axioms AKS701.Grouped.affine_65_238714537012
#print axioms AKS701.Grouped.depth_65_238714537012
#print axioms AKS701.Pulse.Grouped.compression
#print axioms AKS701.Pulse.Grouped.ordering
#print axioms AKS701.Pulse.Grouped.exchange
#print axioms AKS701.Pulse.Grouped.short_test
#print axioms AKS701.Pulse.Grouped.pay
#print axioms AKS701.Pulse.Grouped.from_power
#print axioms AKS701.Pulse.Grouped.all_sizes
#print axioms AKS701.Pulse.Param.slope_eq
#print axioms AKS701.Pulse.network_power
#print axioms AKS701.Pulse.at_log
#print axioms AKS701.Grouped.tail_price
#print axioms AKS701.Grouped.power_66
#print axioms AKS701.Grouped.cert66
#print axioms AKS701.Grouped.comp_price
#print axioms AKS701.Grouped.ord_price
#print axioms AKS701.Grouped.coefficient_interval
#print axioms AKS701.Grouped.strict_price
#print axioms AKS701.Grouped.radix
#print axioms AKS701.Grouped.level_price
#print axioms AKS701.Grouped.approach
#print axioms AKS701.Grouped.pick_price
#print axioms AKS701.Grouped.price_infimum
#print axioms AKS701.Grouped.affine_above
#print axioms AKS701.Grouped.cert_above
#print axioms AKS701.Grouped.limsup_bound
#print axioms AKS701.Grouped.epsilon_bound
#print axioms AKS701.Grouped.eventual_networks
#print axioms AKS701.Grouped.eventual
#print axioms AKS701.Grouped.Envelope.fees
#print axioms AKS701.Grouped.Envelope.fixed_floor
#print axioms AKS701.Grouped.Envelope.affine_price
#print axioms AKS701.Grouped.Envelope.level_floor
#print axioms AKS701.Grouped.Envelope.price_floor
#print axioms AKS701.Grouped.Envelope.relaxed_floor
#print axioms AKS701.Grouped.Envelope.power_floor
#print axioms AKS701.Grouped.Envelope.no_fixed_relaxed
#print axioms AKS701.Grouped.Envelope.power_zero_66
#print axioms AKS701.Grouped.Envelope.power_offset_66
#print axioms AKS701.Grouped.Envelope.price_upper
#print axioms AKS701.Grouped.Envelope.no_fixed_price
#print axioms AKS701.Grouped.Envelope.price_zero_66
#print axioms AKS701.Grouped.Envelope.price_offset_66
#print axioms AKS701.Grouped.Envelope.level
#print axioms AKS701.Grouped.Envelope.affine
#print axioms AKS701.Grouped.Envelope.bound
#print axioms AKS701.Grouped.prefix_130
#print axioms AKS701.Grouped.prefix_coefficient
#print axioms AKS701.Grouped.verified_affine_66
#print axioms AKS701.Grouped.verified_depth_66
#print axioms AKS701.Grouped.verified_affine_65_238714537012
#print axioms AKS701.Grouped.verified_depth_65_238714537012
#print axioms AKS701.Grouped.all_rows
#print axioms AKS701.Grouped.same_wiring

#print AKS701.Range66.Table
#print AKS701.Range66.chooseParam
#print AKS701.Range66.logCut
#print AKS701.Relay.Band.Fits
#print AKS701.Pulse.Fits
#print AKS701.Law.CompressionTest
#print AKS701.Law.OrderingTest

#check AKS701.Range66.log190
#check AKS701.Range66.log194
#check AKS701.Range66.depth_194
#check AKS701.Range66.depth_190
#check AKS701.Range66.uniform_3889
#check AKS701.Range66.sqrt_66
#check AKS701.Range66.by_slack
#check AKS701.Range66.column_prefix
#check AKS701.Range66.prefix85
#check AKS701.Range66.verified_sqrt_66
#check AKS701.Range66.epsilon_66
#check AKS701.Range66.eventual_networks_66
#check AKS701.Range66.eventual_66
#check AKS701.Range66.verified_66
#check AKS701.Range66.log_threshold
#check AKS701.Range66.depth_180
#check AKS701.Range66.depth_150
#check AKS701.Range66.depth_120
#check AKS701.Range66.depth_100
#check AKS701.Range66.depth_99
#check AKS701.Range66.depth_95
#check AKS701.Range66.depth_90
#check AKS701.Range66.depth_85
#check AKS701.Range66.depth_84
#check AKS701.Range66.depth_80
#check AKS701.Range66.depth_75
#check AKS701.Range66.depth_70
#check AKS701.Range66.depth_68
#check AKS701.Range66.depth_67
#check AKS701.Range66.all_rows
#check AKS701.Range66.same_wiring
#check AKS701.minimum_15
#check AKS701.minimum_99
#check AKS701.minimum_584
#check AKS701.minimum_offset_584
#check AKS701.Pulse.limsup_66
#check AKS701.Pulse.Param.tax_le
#check AKS701.Relay.network_power
#check AKS701.Relay.Band.interval
#check AKS701.Relay.Band.bridge
#check AKS701.Relay.Band.power
#check AKS701.Relay.Band.evolve
#check AKS701.Relay.Band.receive
#check AKS701.Relay.Band.finish_time
#check AKS701.Circuit.merge_many
#check AKS701.Achieved.wires
#check AKS701.Law.Cert.compression_test
#check AKS701.Law.Limits.old_obstruction
#check AKS701.Law.Limits.new_obstruction
#check AKS701.Law.Limits.old_price_floor
#check AKS701.Law.Limits.new_price_floor
#check AKS701.Grouped.old_test_gap
#check AKS701.Grouped.new_test_gap
#check AKS701.Law.PolarCheck.ordering_test
#check AKS701.Law.Cert.checked
#check AKS701.Law.PolarCheck.checked

#print axioms AKS701.Range66.log190
#print axioms AKS701.Range66.log194
#print axioms AKS701.Range66.depth_194
#print axioms AKS701.Range66.depth_190
#print axioms AKS701.Range66.uniform_3889
#print axioms AKS701.Range66.sqrt_66
#print axioms AKS701.Range66.by_slack
#print axioms AKS701.Range66.column_prefix
#print axioms AKS701.Range66.prefix85
#print axioms AKS701.Range66.verified_sqrt_66
#print axioms AKS701.Range66.epsilon_66
#print axioms AKS701.Range66.eventual_networks_66
#print axioms AKS701.Range66.eventual_66
#print axioms AKS701.Range66.verified_66
#print axioms AKS701.Range66.log_threshold
#print axioms AKS701.Range66.depth_180
#print axioms AKS701.Range66.depth_150
#print axioms AKS701.Range66.depth_120
#print axioms AKS701.Range66.depth_100
#print axioms AKS701.Range66.depth_99
#print axioms AKS701.Range66.depth_95
#print axioms AKS701.Range66.depth_90
#print axioms AKS701.Range66.depth_85
#print axioms AKS701.Range66.depth_84
#print axioms AKS701.Range66.depth_80
#print axioms AKS701.Range66.depth_75
#print axioms AKS701.Range66.depth_70
#print axioms AKS701.Range66.depth_68
#print axioms AKS701.Range66.depth_67
#print axioms AKS701.Range66.all_rows
#print axioms AKS701.Range66.same_wiring
#print axioms AKS701.minimum_15
#print axioms AKS701.minimum_99
#print axioms AKS701.minimum_584
#print axioms AKS701.minimum_offset_584
#print axioms AKS701.Pulse.limsup_66
#print axioms AKS701.Pulse.Param.tax_le
#print axioms AKS701.Relay.network_power
#print axioms AKS701.Relay.Band.interval
#print axioms AKS701.Relay.Band.bridge
#print axioms AKS701.Relay.Band.power
#print axioms AKS701.Relay.Band.evolve
#print axioms AKS701.Relay.Band.receive
#print axioms AKS701.Relay.Band.finish_time
#print axioms AKS701.Circuit.merge_many
#print axioms AKS701.Achieved.wires
#print axioms AKS701.Law.Cert.compression_test
#print axioms AKS701.Law.Limits.old_obstruction
#print axioms AKS701.Law.Limits.new_obstruction
#print axioms AKS701.Law.Limits.old_price_floor
#print axioms AKS701.Law.Limits.new_price_floor
#print axioms AKS701.Grouped.old_test_gap
#print axioms AKS701.Grouped.new_test_gap
#print axioms AKS701.Law.PolarCheck.ordering_test
#print axioms AKS701.Law.Cert.checked
#print axioms AKS701.Law.PolarCheck.checked
