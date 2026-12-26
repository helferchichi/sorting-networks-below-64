import AKS701.TwoAudit

/-! Checks for the new argument, in addition to Verify.lean and VerifyFine.lean.
This is an ordinary client of the final module, with no new axioms or tactics. -/

#print AKS701.Law.θ₂
#print AKS701.Law.Two.A₂
#print AKS701.Law.Two.Y₂
#print AKS701.Law.Two.memo
#print AKS701.Law.Two.base
#print AKS701.Law.Two.W₂
#print AKS701.Law.Two.price
#print AKS701.Law.Two.charge
#print AKS701.Law.Two.Score
#print AKS701.Law.Two.TestAt
#print AKS701.Law.Two.Test
#print AKS701.Law.Two.β
#print AKS701.Law.Two.T
#print AKS701.Law.Two.best
#print AKS701.Law.Two.Swaps
#print AKS701.Law.Two.Reserve
#print AKS701.Law.Two.Closure
#print AKS701.Law.Two.Packed
#print AKS701.Spindle.entropyBits
#print AKS701.Spindle.tailBits
#print AKS701.Spindle.liftBits
#print AKS701.Spindle.shortBits
#print AKS701.Spindle.Box
#print AKS701.Spindle.Grouped.Checks
#print AKS701.Spindle.Grouped.Pays
#print AKS701.Second.a
#print AKS701.Second.coefficient
#print AKS701.Second.CellOK
#print AKS701.Second.Row
#print AKS701.Second.Table

#check AKS701.Law.Two.Y_concave
#check AKS701.Law.Two.Y_sum
#check AKS701.Law.Two.info
#check AKS701.Law.Two.base_sum
#check AKS701.Law.Two.W_lo
#check AKS701.Law.Two.W_hi
#check AKS701.Law.Two.turn_sum
#check AKS701.Law.Two.branch_tilt
#check AKS701.Law.Two.branch_swaps
#check AKS701.Law.Two.all_prob
#check AKS701.Law.Two.Swaps.locked
#check AKS701.Law.Two.Swaps.tilt_moment
#check AKS701.Law.Two.Swaps.piece_bound
#check AKS701.Law.Two.price_le
#check AKS701.Law.Two.frac_eq
#check AKS701.Law.Two.upper_price
#check AKS701.Law.Two.lower_price
#check AKS701.Law.Two.Swaps.repair
#check AKS701.Law.Two.Swaps.representative
#check AKS701.Law.Two.Swaps.multiplicity
#check AKS701.Law.Two.Swaps.tilted_expect
#check AKS701.Law.Two.initial
#check AKS701.Law.Two.Swaps.choose
#check AKS701.Law.Two.Cert.checked
#check AKS701.Law.Two.Cert.young
#check AKS701.Law.Two.Cert.product
#check AKS701.Law.Two.Cert.score
#check AKS701.Law.Two.Cert.reflect
#check AKS701.Law.Two.Cert.compression
#check AKS701.Law.Two.Cert.bound_of_corner
#check AKS701.Law.Two.Cert.finish
#check AKS701.Law.Two.Cert.corrected_mono
#check AKS701.Law.Two.Cert.concave_A
#check AKS701.Law.Two.Cert.concave_K
#check AKS701.Law.Two.Cert.Bound.mix
#check AKS701.Law.Two.Cert.Bound.slice
#check AKS701.Law.Two.Cert.Bound.box
#check AKS701.Law.Two.Cert.beta_upper
#check AKS701.Law.Two.Cert.lineR_upper
#check AKS701.Law.Two.Cert.upper
#check AKS701.Law.Two.Cert.at_T
#check AKS701.Law.Two.Cert.point.mix
#check AKS701.Law.Two.Cert.rectangle
#check AKS701.Law.Two.Cert.affineZ
#check AKS701.Law.Two.Cert.affineF
#check AKS701.Law.Two.Cert.at_K
#check AKS701.Law.Two.Cert.lower
#check AKS701.Law.Two.Cert.higher
#check AKS701.Law.Two.Cert.scaled
#check AKS701.Law.Two.Cert.vertex_bound
#check AKS701.Law.Two.Cert.corner_bound
#check AKS701.Law.Two.Cert.edge_a
#check AKS701.Law.Two.Cert.edge_b
#check AKS701.Law.Two.Cert.edge
#check AKS701.Law.Two.Cert.lower_tags
#check AKS701.Law.Two.Cert.box_sound
#check AKS701.Law.Two.Cert.cover_sound
#check AKS701.Law.Two.Cert.compression_test
#check AKS701.Law.Two.contract
#check AKS701.Law.Two.W_noise
#check AKS701.Law.Two.two_powers
#check AKS701.Law.Two.add_noise
#check AKS701.Law.Two.coarse
#check AKS701.Law.Two.dominates
#check AKS701.Law.Two.best_lo
#check AKS701.Law.Two.best_bound
#check AKS701.Law.Two.best_noise
#check AKS701.Law.Two.contract_two
#check AKS701.Law.Two.seed
#check AKS701.Law.Two.Packed.next
#check AKS701.Law.Two.packed
#check AKS701.Spindle.Param.rate_fast
#check AKS701.Spindle.Param.steep_range
#check AKS701.Spindle.Param.tax_time
#check AKS701.Spindle.Grouped.compression
#check AKS701.Spindle.Grouped.ordering
#check AKS701.Spindle.Grouped.short_test
#check AKS701.Spindle.entropy_line
#check AKS701.Spindle.interior_line
#check AKS701.Spindle.tail_eq
#check AKS701.Spindle.tail_line
#check AKS701.Spindle.fast_potential
#check AKS701.Spindle.fast_cost
#check AKS701.Spindle.common_cost
#check AKS701.Spindle.polar_cost
#check AKS701.Spindle.prep_main
#check AKS701.Spindle.prep_cost
#check AKS701.Spindle.prepare
#check AKS701.Spindle.select_order
#check AKS701.Spindle.pattern_fix
#check AKS701.Spindle.Valid.next
#check AKS701.Spindle.evolve
#check AKS701.Spindle.start
#check AKS701.Spindle.last_sort
#check AKS701.Spindle.done_tree
#check AKS701.Spindle.power
#check AKS701.Spindle.tests_valid
#check AKS701.Spindle.network_power
#check AKS701.Spindle.arbitrary
#check AKS701.Spindle.at_log
#check AKS701.Spindle.Grouped.pay
#check AKS701.Spindle.Grouped.all_sizes
#check AKS701.Spindle.Grouped.from_power
#check AKS701.Second.comp_iff
#check AKS701.Second.comp_price
#check AKS701.Second.coefficient_interval
#check AKS701.Second.improvement
#check AKS701.Second.short_lower
#check AKS701.Second.short_upper
#check AKS701.Second.strict_price
#check AKS701.Second.level_price
#check AKS701.Second.approach
#check AKS701.Second.price_infimum
#check AKS701.Second.limsup_bound
#check AKS701.Second.pick_price
#check AKS701.Second.affine_above
#check AKS701.Second.epsilon_bound
#check AKS701.Second.eventual_networks
#check AKS701.Second.eventual
#check AKS701.Second.Envelope.fees
#check AKS701.Second.Envelope.level
#check AKS701.Second.Envelope.patch
#check AKS701.Second.Envelope.bound
#check AKS701.Second.last_cell
#check AKS701.Second.affine_66
#check AKS701.Second.depth_66
#check AKS701.Second.affine_65
#check AKS701.Second.depth_65
#check AKS701.Second.affine_64_5
#check AKS701.Second.depth_64_5
#check AKS701.Second.affine_64_1
#check AKS701.Second.depth_64_1
#check AKS701.Second.affine_64
#check AKS701.Second.depth_64
#check AKS701.Second.affine_63_99
#check AKS701.Second.depth_63_99
#check AKS701.Second.affine_63_95
#check AKS701.Second.depth_63_95
#check AKS701.Second.affine_63_92
#check AKS701.Second.depth_63_92
#check AKS701.Second.affine_63_911
#check AKS701.Second.depth_63_911
#check AKS701.Second.affine_63_9104
#check AKS701.Second.depth_63_9104
#check AKS701.Second.affine_63_91036
#check AKS701.Second.depth_63_91036
#check AKS701.Second.affine_63_910356324
#check AKS701.Second.depth_63_910356324
#check AKS701.Second.power_64
#check AKS701.Second.verified_affine_65
#check AKS701.Second.verified_depth_65
#check AKS701.Second.verified_affine_64
#check AKS701.Second.verified_depth_64
#check AKS701.Second.verified_affine_63_95
#check AKS701.Second.verified_depth_63_95
#check AKS701.Second.verified_affine_63_910356324
#check AKS701.Second.verified_depth_63_910356324
#check AKS701.Second.verified_envelope
#check AKS701.Second.prefix_126
#check AKS701.Second.prefix_coefficient
#check AKS701.Second.all_rows
#check AKS701.Second.same_wiring

#print axioms AKS701.Law.Two.Y_concave
#print axioms AKS701.Law.Two.Y_sum
#print axioms AKS701.Law.Two.info
#print axioms AKS701.Law.Two.base_sum
#print axioms AKS701.Law.Two.W_lo
#print axioms AKS701.Law.Two.W_hi
#print axioms AKS701.Law.Two.turn_sum
#print axioms AKS701.Law.Two.branch_tilt
#print axioms AKS701.Law.Two.branch_swaps
#print axioms AKS701.Law.Two.all_prob
#print axioms AKS701.Law.Two.Swaps.locked
#print axioms AKS701.Law.Two.Swaps.tilt_moment
#print axioms AKS701.Law.Two.Swaps.piece_bound
#print axioms AKS701.Law.Two.price_le
#print axioms AKS701.Law.Two.frac_eq
#print axioms AKS701.Law.Two.upper_price
#print axioms AKS701.Law.Two.lower_price
#print axioms AKS701.Law.Two.Swaps.repair
#print axioms AKS701.Law.Two.Swaps.representative
#print axioms AKS701.Law.Two.Swaps.multiplicity
#print axioms AKS701.Law.Two.Swaps.tilted_expect
#print axioms AKS701.Law.Two.initial
#print axioms AKS701.Law.Two.Swaps.choose
#print axioms AKS701.Law.Two.Cert.checked
#print axioms AKS701.Law.Two.Cert.young
#print axioms AKS701.Law.Two.Cert.product
#print axioms AKS701.Law.Two.Cert.score
#print axioms AKS701.Law.Two.Cert.reflect
#print axioms AKS701.Law.Two.Cert.compression
#print axioms AKS701.Law.Two.Cert.bound_of_corner
#print axioms AKS701.Law.Two.Cert.finish
#print axioms AKS701.Law.Two.Cert.corrected_mono
#print axioms AKS701.Law.Two.Cert.concave_A
#print axioms AKS701.Law.Two.Cert.concave_K
#print axioms AKS701.Law.Two.Cert.Bound.mix
#print axioms AKS701.Law.Two.Cert.Bound.slice
#print axioms AKS701.Law.Two.Cert.Bound.box
#print axioms AKS701.Law.Two.Cert.beta_upper
#print axioms AKS701.Law.Two.Cert.lineR_upper
#print axioms AKS701.Law.Two.Cert.upper
#print axioms AKS701.Law.Two.Cert.at_T
#print axioms AKS701.Law.Two.Cert.point.mix
#print axioms AKS701.Law.Two.Cert.rectangle
#print axioms AKS701.Law.Two.Cert.affineZ
#print axioms AKS701.Law.Two.Cert.affineF
#print axioms AKS701.Law.Two.Cert.at_K
#print axioms AKS701.Law.Two.Cert.lower
#print axioms AKS701.Law.Two.Cert.higher
#print axioms AKS701.Law.Two.Cert.scaled
#print axioms AKS701.Law.Two.Cert.vertex_bound
#print axioms AKS701.Law.Two.Cert.corner_bound
#print axioms AKS701.Law.Two.Cert.edge_a
#print axioms AKS701.Law.Two.Cert.edge_b
#print axioms AKS701.Law.Two.Cert.edge
#print axioms AKS701.Law.Two.Cert.lower_tags
#print axioms AKS701.Law.Two.Cert.box_sound
#print axioms AKS701.Law.Two.Cert.cover_sound
#print axioms AKS701.Law.Two.Cert.compression_test
#print axioms AKS701.Law.Two.contract
#print axioms AKS701.Law.Two.W_noise
#print axioms AKS701.Law.Two.two_powers
#print axioms AKS701.Law.Two.add_noise
#print axioms AKS701.Law.Two.coarse
#print axioms AKS701.Law.Two.dominates
#print axioms AKS701.Law.Two.best_lo
#print axioms AKS701.Law.Two.best_bound
#print axioms AKS701.Law.Two.best_noise
#print axioms AKS701.Law.Two.contract_two
#print axioms AKS701.Law.Two.seed
#print axioms AKS701.Law.Two.Packed.next
#print axioms AKS701.Law.Two.packed
#print axioms AKS701.Spindle.Param.rate_fast
#print axioms AKS701.Spindle.Param.steep_range
#print axioms AKS701.Spindle.Param.tax_time
#print axioms AKS701.Spindle.Grouped.compression
#print axioms AKS701.Spindle.Grouped.ordering
#print axioms AKS701.Spindle.Grouped.short_test
#print axioms AKS701.Spindle.entropy_line
#print axioms AKS701.Spindle.interior_line
#print axioms AKS701.Spindle.tail_eq
#print axioms AKS701.Spindle.tail_line
#print axioms AKS701.Spindle.fast_potential
#print axioms AKS701.Spindle.fast_cost
#print axioms AKS701.Spindle.common_cost
#print axioms AKS701.Spindle.polar_cost
#print axioms AKS701.Spindle.prep_main
#print axioms AKS701.Spindle.prep_cost
#print axioms AKS701.Spindle.prepare
#print axioms AKS701.Spindle.select_order
#print axioms AKS701.Spindle.pattern_fix
#print axioms AKS701.Spindle.Valid.next
#print axioms AKS701.Spindle.evolve
#print axioms AKS701.Spindle.start
#print axioms AKS701.Spindle.last_sort
#print axioms AKS701.Spindle.done_tree
#print axioms AKS701.Spindle.power
#print axioms AKS701.Spindle.tests_valid
#print axioms AKS701.Spindle.network_power
#print axioms AKS701.Spindle.arbitrary
#print axioms AKS701.Spindle.at_log
#print axioms AKS701.Spindle.Grouped.pay
#print axioms AKS701.Spindle.Grouped.all_sizes
#print axioms AKS701.Spindle.Grouped.from_power
#print axioms AKS701.Second.comp_iff
#print axioms AKS701.Second.comp_price
#print axioms AKS701.Second.coefficient_interval
#print axioms AKS701.Second.improvement
#print axioms AKS701.Second.short_lower
#print axioms AKS701.Second.short_upper
#print axioms AKS701.Second.strict_price
#print axioms AKS701.Second.level_price
#print axioms AKS701.Second.approach
#print axioms AKS701.Second.price_infimum
#print axioms AKS701.Second.limsup_bound
#print axioms AKS701.Second.pick_price
#print axioms AKS701.Second.affine_above
#print axioms AKS701.Second.epsilon_bound
#print axioms AKS701.Second.eventual_networks
#print axioms AKS701.Second.eventual
#print axioms AKS701.Second.Envelope.fees
#print axioms AKS701.Second.Envelope.level
#print axioms AKS701.Second.Envelope.patch
#print axioms AKS701.Second.Envelope.bound
#print axioms AKS701.Second.last_cell
#print axioms AKS701.Second.affine_66
#print axioms AKS701.Second.depth_66
#print axioms AKS701.Second.affine_65
#print axioms AKS701.Second.depth_65
#print axioms AKS701.Second.affine_64_5
#print axioms AKS701.Second.depth_64_5
#print axioms AKS701.Second.affine_64_1
#print axioms AKS701.Second.depth_64_1
#print axioms AKS701.Second.affine_64
#print axioms AKS701.Second.depth_64
#print axioms AKS701.Second.affine_63_99
#print axioms AKS701.Second.depth_63_99
#print axioms AKS701.Second.affine_63_95
#print axioms AKS701.Second.depth_63_95
#print axioms AKS701.Second.affine_63_92
#print axioms AKS701.Second.depth_63_92
#print axioms AKS701.Second.affine_63_911
#print axioms AKS701.Second.depth_63_911
#print axioms AKS701.Second.affine_63_9104
#print axioms AKS701.Second.depth_63_9104
#print axioms AKS701.Second.affine_63_91036
#print axioms AKS701.Second.depth_63_91036
#print axioms AKS701.Second.affine_63_910356324
#print axioms AKS701.Second.depth_63_910356324
#print axioms AKS701.Second.power_64
#print axioms AKS701.Second.verified_affine_65
#print axioms AKS701.Second.verified_depth_65
#print axioms AKS701.Second.verified_affine_64
#print axioms AKS701.Second.verified_depth_64
#print axioms AKS701.Second.verified_affine_63_95
#print axioms AKS701.Second.verified_depth_63_95
#print axioms AKS701.Second.verified_affine_63_910356324
#print axioms AKS701.Second.verified_depth_63_910356324
#print axioms AKS701.Second.verified_envelope
#print axioms AKS701.Second.prefix_126
#print axioms AKS701.Second.prefix_coefficient
#print axioms AKS701.Second.all_rows
#print axioms AKS701.Second.same_wiring
