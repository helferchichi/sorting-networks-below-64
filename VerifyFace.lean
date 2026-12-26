import AKS701.FaceAudit

/-! Inspect the separated-endpoint argument in addition to VerifyTwo.lean. -/

#print AKS701.Law.θ₃
#print AKS701.Law.Two.A₂
#print AKS701.Law.Two.Y₂
#print AKS701.Law.Two.memo
#print AKS701.Law.Two.base
#print AKS701.Law.Two.W₂
#print AKS701.Law.Two.price
#print AKS701.Law.Two.charge
#print AKS701.Law.Two.Sharp.Score
#print AKS701.Law.Two.Sharp.TestAt
#print AKS701.Law.Two.Sharp.Test
#print AKS701.Law.Two.Sharp.Cert.Paid
#print AKS701.Law.Two.Sharp.Cert.Pt
#print AKS701.Law.Two.Sharp.Cert.run
#print AKS701.Law.Two.β
#print AKS701.Law.Two.T
#print AKS701.Law.Two.best
#print AKS701.Law.Two.Swaps
#print AKS701.Law.Two.Reserve
#print AKS701.Law.Two.Closure
#print AKS701.Law.Two.Packed
#print AKS701.Shuttle.entropyBits
#print AKS701.Shuttle.tailBits
#print AKS701.Shuttle.liftBits
#print AKS701.Shuttle.shortBits
#print AKS701.Shuttle.Box
#print AKS701.Shuttle.Grouped.Checks
#print AKS701.Shuttle.Grouped.Pays
#print AKS701.Separated.a
#print AKS701.Separated.coefficient
#print AKS701.Separated.CellOK
#print AKS701.Separated.Row
#print AKS701.Separated.Table

#check AKS701.Law.Two.Sharp.Cert.checked
#check AKS701.Law.Two.Sharp.Cert.product
#check AKS701.Law.Two.Sharp.Cert.score
#check AKS701.Law.Two.Sharp.Cert.reflect
#check AKS701.Law.Two.Sharp.Cert.compression
#check AKS701.Law.Two.Sharp.Cert.bound_of_corner
#check AKS701.Law.Two.Sharp.Cert.finish
#check AKS701.Law.Two.Sharp.Cert.Bound.mix
#check AKS701.Law.Two.Sharp.Cert.Bound.slice
#check AKS701.Law.Two.Sharp.Cert.Bound.box
#check AKS701.Law.Two.Sharp.Cert.point.mix
#check AKS701.Law.Two.Sharp.Cert.scaled
#check AKS701.Law.Two.Sharp.Cert.vertex_bound
#check AKS701.Law.Two.Sharp.Cert.tangent_value
#check AKS701.Law.Two.Sharp.Cert.rim_bound
#check AKS701.Law.Two.Sharp.Cert.edge_a
#check AKS701.Law.Two.Sharp.Cert.edge_b
#check AKS701.Law.Two.Sharp.Cert.edge
#check AKS701.Law.Two.Sharp.Cert.Paid.interpolate
#check AKS701.Law.Two.Sharp.Cert.from_pair
#check AKS701.Law.Two.Sharp.Cert.side_bound
#check AKS701.Law.Two.Sharp.Cert.box_sound
#check AKS701.Law.Two.Sharp.Cert.cover_sound
#check AKS701.Law.Two.Sharp.Cert.all
#check AKS701.Law.Two.Sharp.Cert.compression_test
#check AKS701.Law.Two.Sharp.contract
#check AKS701.Law.Two.Sharp.two_powers
#check AKS701.Law.Two.Sharp.contract_two
#check AKS701.Shuttle.Param.rate_fast
#check AKS701.Shuttle.Param.steep_range
#check AKS701.Shuttle.Param.tax_time
#check AKS701.Shuttle.Grouped.compression
#check AKS701.Shuttle.Grouped.ordering
#check AKS701.Shuttle.Grouped.short_test
#check AKS701.Shuttle.entropy_line
#check AKS701.Shuttle.interior_line
#check AKS701.Shuttle.tail_eq
#check AKS701.Shuttle.tail_line
#check AKS701.Shuttle.fast_potential
#check AKS701.Shuttle.fast_cost
#check AKS701.Shuttle.common_cost
#check AKS701.Shuttle.polar_cost
#check AKS701.Shuttle.prep_main
#check AKS701.Shuttle.prep_cost
#check AKS701.Shuttle.prepare
#check AKS701.Shuttle.select_order
#check AKS701.Shuttle.pattern_fix
#check AKS701.Shuttle.Valid.next
#check AKS701.Shuttle.evolve
#check AKS701.Shuttle.start
#check AKS701.Shuttle.last_sort
#check AKS701.Shuttle.done_tree
#check AKS701.Shuttle.power
#check AKS701.Shuttle.tests_valid
#check AKS701.Shuttle.network_power
#check AKS701.Shuttle.arbitrary
#check AKS701.Shuttle.at_log
#check AKS701.Shuttle.Grouped.pay
#check AKS701.Shuttle.Grouped.all_sizes
#check AKS701.Shuttle.Grouped.from_power
#check AKS701.Separated.comp_iff
#check AKS701.Separated.comp_price
#check AKS701.Separated.coefficient_interval
#check AKS701.Separated.improvement
#check AKS701.Separated.support_gain
#check AKS701.Separated.short_lower
#check AKS701.Separated.short_upper
#check AKS701.Separated.strict_price
#check AKS701.Separated.level_price
#check AKS701.Separated.approach
#check AKS701.Separated.price_infimum
#check AKS701.Separated.limsup_bound
#check AKS701.Separated.pick_price
#check AKS701.Separated.affine_above
#check AKS701.Separated.epsilon_bound
#check AKS701.Separated.eventual_networks
#check AKS701.Separated.eventual
#check AKS701.Separated.Envelope.fees
#check AKS701.Separated.Envelope.level
#check AKS701.Separated.Envelope.patch
#check AKS701.Separated.Envelope.bound
#check AKS701.Separated.last_cell
#check AKS701.Separated.affine_66
#check AKS701.Separated.depth_66
#check AKS701.Separated.affine_65
#check AKS701.Separated.depth_65
#check AKS701.Separated.affine_64_5
#check AKS701.Separated.depth_64_5
#check AKS701.Separated.affine_64_1
#check AKS701.Separated.depth_64_1
#check AKS701.Separated.affine_64
#check AKS701.Separated.depth_64
#check AKS701.Separated.affine_63_99
#check AKS701.Separated.depth_63_99
#check AKS701.Separated.affine_63_95
#check AKS701.Separated.depth_63_95
#check AKS701.Separated.affine_63_92
#check AKS701.Separated.depth_63_92
#check AKS701.Separated.affine_63_91
#check AKS701.Separated.depth_63_91
#check AKS701.Separated.affine_63_9
#check AKS701.Separated.depth_63_9
#check AKS701.Separated.affine_63_88
#check AKS701.Separated.depth_63_88
#check AKS701.Separated.affine_63_87
#check AKS701.Separated.depth_63_87
#check AKS701.Separated.affine_63_869
#check AKS701.Separated.depth_63_869
#check AKS701.Separated.affine_63_8681
#check AKS701.Separated.depth_63_8681
#check AKS701.Separated.affine_63_868073
#check AKS701.Separated.depth_63_868073
#check AKS701.Separated.affine_63_868072131
#check AKS701.Separated.depth_63_868072131
#check AKS701.Separated.power_64
#check AKS701.Separated.power_63_9
#check AKS701.Separated.verified_affine_65
#check AKS701.Separated.verified_depth_65
#check AKS701.Separated.verified_affine_64
#check AKS701.Separated.verified_depth_64
#check AKS701.Separated.verified_affine_63_95
#check AKS701.Separated.verified_depth_63_95
#check AKS701.Separated.verified_affine_63_9
#check AKS701.Separated.verified_depth_63_9
#check AKS701.Separated.verified_affine_63_868072131
#check AKS701.Separated.verified_depth_63_868072131
#check AKS701.Separated.verified_envelope
#check AKS701.Separated.prefix_coefficient
#check AKS701.Separated.all_rows
#check AKS701.Separated.same_wiring

#print axioms AKS701.Law.Two.Sharp.Cert.checked
#print axioms AKS701.Law.Two.Sharp.Cert.product
#print axioms AKS701.Law.Two.Sharp.Cert.score
#print axioms AKS701.Law.Two.Sharp.Cert.reflect
#print axioms AKS701.Law.Two.Sharp.Cert.compression
#print axioms AKS701.Law.Two.Sharp.Cert.bound_of_corner
#print axioms AKS701.Law.Two.Sharp.Cert.finish
#print axioms AKS701.Law.Two.Sharp.Cert.Bound.mix
#print axioms AKS701.Law.Two.Sharp.Cert.Bound.slice
#print axioms AKS701.Law.Two.Sharp.Cert.Bound.box
#print axioms AKS701.Law.Two.Sharp.Cert.point.mix
#print axioms AKS701.Law.Two.Sharp.Cert.scaled
#print axioms AKS701.Law.Two.Sharp.Cert.vertex_bound
#print axioms AKS701.Law.Two.Sharp.Cert.tangent_value
#print axioms AKS701.Law.Two.Sharp.Cert.rim_bound
#print axioms AKS701.Law.Two.Sharp.Cert.edge_a
#print axioms AKS701.Law.Two.Sharp.Cert.edge_b
#print axioms AKS701.Law.Two.Sharp.Cert.edge
#print axioms AKS701.Law.Two.Sharp.Cert.Paid.interpolate
#print axioms AKS701.Law.Two.Sharp.Cert.from_pair
#print axioms AKS701.Law.Two.Sharp.Cert.side_bound
#print axioms AKS701.Law.Two.Sharp.Cert.box_sound
#print axioms AKS701.Law.Two.Sharp.Cert.cover_sound
#print axioms AKS701.Law.Two.Sharp.Cert.all
#print axioms AKS701.Law.Two.Sharp.Cert.compression_test
#print axioms AKS701.Law.Two.Sharp.contract
#print axioms AKS701.Law.Two.Sharp.two_powers
#print axioms AKS701.Law.Two.Sharp.contract_two
#print axioms AKS701.Shuttle.Param.rate_fast
#print axioms AKS701.Shuttle.Param.steep_range
#print axioms AKS701.Shuttle.Param.tax_time
#print axioms AKS701.Shuttle.Grouped.compression
#print axioms AKS701.Shuttle.Grouped.ordering
#print axioms AKS701.Shuttle.Grouped.short_test
#print axioms AKS701.Shuttle.entropy_line
#print axioms AKS701.Shuttle.interior_line
#print axioms AKS701.Shuttle.tail_eq
#print axioms AKS701.Shuttle.tail_line
#print axioms AKS701.Shuttle.fast_potential
#print axioms AKS701.Shuttle.fast_cost
#print axioms AKS701.Shuttle.common_cost
#print axioms AKS701.Shuttle.polar_cost
#print axioms AKS701.Shuttle.prep_main
#print axioms AKS701.Shuttle.prep_cost
#print axioms AKS701.Shuttle.prepare
#print axioms AKS701.Shuttle.select_order
#print axioms AKS701.Shuttle.pattern_fix
#print axioms AKS701.Shuttle.Valid.next
#print axioms AKS701.Shuttle.evolve
#print axioms AKS701.Shuttle.start
#print axioms AKS701.Shuttle.last_sort
#print axioms AKS701.Shuttle.done_tree
#print axioms AKS701.Shuttle.power
#print axioms AKS701.Shuttle.tests_valid
#print axioms AKS701.Shuttle.network_power
#print axioms AKS701.Shuttle.arbitrary
#print axioms AKS701.Shuttle.at_log
#print axioms AKS701.Shuttle.Grouped.pay
#print axioms AKS701.Shuttle.Grouped.all_sizes
#print axioms AKS701.Shuttle.Grouped.from_power
#print axioms AKS701.Separated.comp_iff
#print axioms AKS701.Separated.comp_price
#print axioms AKS701.Separated.coefficient_interval
#print axioms AKS701.Separated.improvement
#print axioms AKS701.Separated.support_gain
#print axioms AKS701.Separated.short_lower
#print axioms AKS701.Separated.short_upper
#print axioms AKS701.Separated.strict_price
#print axioms AKS701.Separated.level_price
#print axioms AKS701.Separated.approach
#print axioms AKS701.Separated.price_infimum
#print axioms AKS701.Separated.limsup_bound
#print axioms AKS701.Separated.pick_price
#print axioms AKS701.Separated.affine_above
#print axioms AKS701.Separated.epsilon_bound
#print axioms AKS701.Separated.eventual_networks
#print axioms AKS701.Separated.eventual
#print axioms AKS701.Separated.Envelope.fees
#print axioms AKS701.Separated.Envelope.level
#print axioms AKS701.Separated.Envelope.patch
#print axioms AKS701.Separated.Envelope.bound
#print axioms AKS701.Separated.last_cell
#print axioms AKS701.Separated.affine_66
#print axioms AKS701.Separated.depth_66
#print axioms AKS701.Separated.affine_65
#print axioms AKS701.Separated.depth_65
#print axioms AKS701.Separated.affine_64_5
#print axioms AKS701.Separated.depth_64_5
#print axioms AKS701.Separated.affine_64_1
#print axioms AKS701.Separated.depth_64_1
#print axioms AKS701.Separated.affine_64
#print axioms AKS701.Separated.depth_64
#print axioms AKS701.Separated.affine_63_99
#print axioms AKS701.Separated.depth_63_99
#print axioms AKS701.Separated.affine_63_95
#print axioms AKS701.Separated.depth_63_95
#print axioms AKS701.Separated.affine_63_92
#print axioms AKS701.Separated.depth_63_92
#print axioms AKS701.Separated.affine_63_91
#print axioms AKS701.Separated.depth_63_91
#print axioms AKS701.Separated.affine_63_9
#print axioms AKS701.Separated.depth_63_9
#print axioms AKS701.Separated.affine_63_88
#print axioms AKS701.Separated.depth_63_88
#print axioms AKS701.Separated.affine_63_87
#print axioms AKS701.Separated.depth_63_87
#print axioms AKS701.Separated.affine_63_869
#print axioms AKS701.Separated.depth_63_869
#print axioms AKS701.Separated.affine_63_8681
#print axioms AKS701.Separated.depth_63_8681
#print axioms AKS701.Separated.affine_63_868073
#print axioms AKS701.Separated.depth_63_868073
#print axioms AKS701.Separated.affine_63_868072131
#print axioms AKS701.Separated.depth_63_868072131
#print axioms AKS701.Separated.power_64
#print axioms AKS701.Separated.power_63_9
#print axioms AKS701.Separated.verified_affine_65
#print axioms AKS701.Separated.verified_depth_65
#print axioms AKS701.Separated.verified_affine_64
#print axioms AKS701.Separated.verified_depth_64
#print axioms AKS701.Separated.verified_affine_63_95
#print axioms AKS701.Separated.verified_depth_63_95
#print axioms AKS701.Separated.verified_affine_63_9
#print axioms AKS701.Separated.verified_depth_63_9
#print axioms AKS701.Separated.verified_affine_63_868072131
#print axioms AKS701.Separated.verified_depth_63_868072131
#print axioms AKS701.Separated.verified_envelope
#print axioms AKS701.Separated.prefix_coefficient
#print axioms AKS701.Separated.all_rows
#print axioms AKS701.Separated.same_wiring
