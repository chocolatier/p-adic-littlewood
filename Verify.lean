import PadicLittlewood
import Std.Data.HashMap.Lemmas

open PadicLittlewood

#print axioms weight_scale
#print axioms lowerLimit_nonneg
#print axioms exists_bottom
#print axioms lowerLimit_le_tailConstant
#print axioms ordinaryConstant_le_of_signed_cut
#print axioms tailConstant_zero_of_deep_cuts
#print axioms lowerLimit_zero_of_tailConstant_zero
#print axioms cut_identity
#print axioms cutProduct_le
#print axioms ordinaryConstant_le_of_unimodular_cuts
#print axioms regularCuts
#print axioms exists_cutData_of_tailConstant_pos
#print axioms cut_height
#print axioms row_dvd_iff
#print axioms CutData.Limit.primitive
#print axioms CutData.Limit.rescale
#print axioms CutData.Limit.tail_zero_of_kernel
#print axioms CutData.Limit.noncancellation
#print axioms CutData.attained
#print axioms regular_cut_minimum
#print axioms CutData.product_infimum
#print axioms CutData.direction_comparison
#print axioms CutData.tail_zero_iff_direction_zero
#print axioms CutData.local_obstruction
#print axioms CutData.zero_of_fans
#print axioms CutData.Limit.shear_bound
#print axioms CutData.Limit.walk_bound
#print axioms CutData.zero_of_shear_walks
#print axioms CutData.MarginData.walk_lt
#print axioms CutData.MarginData.split
#print axioms RecurrentFamily.margins
#print axioms RecurrentFamily.digit_split
#print axioms RecurrentFamily.zero_of_unbounded_walks
#print axioms RecurrentFamily.zero_of_ambiguous_centres
#print axioms RecurrentFamily.StandardBlocks.frequent
#print axioms RecurrentFamily.StandardBlocks.direction_zero
#print axioms RecurrentFamily.StandardBlocks.vanishing
#print axioms RecurrentFamily.zero_of_periodic
#print axioms CutData.Limit.endpoint_bounds
#print axioms CutData.zero_of_endpoint_sequence
#print axioms QuadraticRows.det_dvd
#print axioms QuadraticRows.transport
#print axioms QuadraticRows.affine_row_crossing
#print axioms QuadraticRows.Transfer.orbit
#print axioms QuadraticRows.Transfer.update
#print axioms QuadraticRows.Transfer.hit
#print axioms QuadraticRows.Transfer.Test.bound
#print axioms QuadraticRows.Transfer.zero_of_tests
#print axioms QuadraticRows.quadratic_frame
#print axioms QuadraticRows.short_family
#print axioms QuadraticRows.select_ladder
#print axioms QuadraticRows.Ladder.pairs
#print axioms QuadraticRows.Ladder.moving
#print axioms QuadraticRows.Ladder.initial
#print axioms QuadraticRows.quadratic_transfers
#print axioms CutData.Limit.quadratic_tests
#print axioms CutData.Limit.zero_of_quadratic_mismatch
#print axioms CutData.Limit.quadratic_endpoints
#print axioms CutData.Limit.quadratic_endpoint
#print axioms QuadraticTail.late_of_quadratic_cut
#print axioms QuadraticTail.late_of_quadratic_backward
#print axioms PeriodicEdge.limit_at_mismatch
#print axioms PeriodicEdge.HasPast.orbit
#print axioms CutData.Limit.fixed_of_orbit
#print axioms CutData.Limit.finite_orbit_bound_mod
#print axioms FiberMotion.stationary
#print axioms FiberMotion.same_action
#print axioms FiberMotion.fillings
#print axioms FiberMotion.action_count
#print axioms FiberMotion.filling_count
#print axioms FiberMotion.row_commutator
#print axioms FiberMotion.commutator_dvd
#print axioms FiberMotion.obstruction
#print axioms FiberMotion.rowBound_limit
#print axioms FiberMotion.zero_matrix
#print axioms FiberMotion.commute
#print axioms FiberMotion.tr_large
#print axioms FiberMotion.triple
#print axioms FiberMotion.parabolic
#print axioms FiberMotion.trace_count
#print axioms FiberMotion.collision_explicit
#print axioms FiberMotion.collision_rows
#print axioms FiberMotion.collision_uniform
#print axioms FiberMotion.collision_bound
#print axioms FiniteInformation.collision_image
#print axioms FiniteInformation.collision_cond_of_rowBound
#print axioms FiniteInformation.collision_cond
#print axioms TrackThree.sector_sign
#print axioms TrackThree.sector_bound
#print axioms TrackThree.sector_of_fixedPairs
#print axioms TrackThree.sectorMatrix_unit
#print axioms TrackThree.sector_at
#print axioms TrackThree.Sector.score_lower
#print axioms TrackThree.Sector.irrational
#print axioms TrackThree.Sector.digit_le
#print axioms TrackThree.rowBound_of_eventual
#print axioms TrackThree.cluster_safe
#print axioms TrackThree.sectorMatrix_read
#print axioms TrackThree.sector_witness
#print axioms TrackThree.sector_path
#print axioms AffineEntropy.conditional
#print axioms FiniteInformation.finite_bound
#print axioms TrackThree.regular_information_zero
#print axioms TrackThree.regular_word_entropy_zero
#print axioms TrackThree.regular_forward_zero
#print axioms TrackThree.regular_forward_zero_of_lowerLimit_pos
#print axioms TrackThree.fixedPairs_real_zero
#print axioms TrackThree.forwardValues_zero
#print axioms TrackThree.uniformBBEK_iff_padic
#print axioms TrackThree.balanced_count
#print axioms TrackThree.fixedPairs_padic_zero
#print axioms TrackThree.uniformBBEK
#print axioms TrackThree.product_rates
#print axioms TrackThree.fixedPairs_rate
#print axioms TrackThree.block_rate
#print axioms TrackThree.backward_rate
#print axioms TrackThree.relative_rows
#print axioms TrackThree.relative_rows_rate
#print axioms TrackThree.Returns.Legal.realized
#print axioms TrackThree.Returns.zero_of_dense
#print axioms TrackThree.Returns.chain_rate
#print axioms TrackThree.Returns.zero_of_log_windows
#print axioms TrackThree.Returns.zero_of_count_depths
#print axioms TrackThree.Returns.zero_of_marked_depths
#print axioms TrackThree.Returns.countWindow_of_second
#print axioms CutFibers.Common.uniform_window
#print axioms TrackThree.Returns.extendible_cut
#print axioms TrackThree.Returns.forced_delay
#print axioms TrackThree.Returns.recurrent_delays
#print axioms TrackThree.Returns.first_of_pair
#print axioms TrackThree.Returns.first_depth
#print axioms TrackThree.Returns.searchDigits_le
#print axioms TrackThree.Returns.Legal.single_length
#print axioms TrackThree.Returns.Legal.tuple_length
#print axioms TrackThree.Returns.zero_of_divisor_failures
#print axioms TrackThree.Returns.split_tree
#print axioms TrackThree.Returns.adaptive_sparse
#print axioms TrackThree.Returns.rigid_iff_late
#print axioms TrackThree.Returns.adaptive_loops
#print axioms TrackThree.Returns.LoopMatrix.dvd
#print axioms TrackThree.Returns.zero_of_loop_minors
#print axioms TrackThree.Returns.zero_of_split_runs
#print axioms TrackThree.Returns.chain_of_tiles
#print axioms TrackThree.Returns.nested_plateau_pair
#print axioms TrackThree.Returns.tile_plateau
#print axioms TrackThree.Returns.split_torsion_order
#print axioms TrackThree.Returns.torsion_trace_law
#print axioms TrackThree.Returns.tile_reduction
#print axioms TrackThree.Returns.split_iff_first_visits
#print axioms TrackThree.Returns.zero_of_first_visits
#print axioms TrackThree.Returns.late_minor_forces_first
#print axioms TrackThree.Returns.repeats_past
#print axioms TrackThree.Returns.terminal_system
#print axioms TrackThree.Returns.TerminalWindow.force
#print axioms TrackThree.Returns.TerminalSystem.force
#print axioms TrackThree.Returns.endpoint_obstruction
#print axioms TrackThree.Returns.system_divisor
#print axioms TrackThree.Returns.greedy_supply
#print axioms TrackThree.Returns.Greedy.jump
#print axioms TrackThree.Returns.Greedy.chain
#print axioms TrackThree.Returns.greedy_gap
#print axioms TrackThree.Returns.greedy_obstruction
#print axioms TrackThree.Returns.Tower.realize
#print axioms TrackThree.Returns.Tower.stride
#print axioms TrackThree.Returns.Tagged.triple_content
#print axioms TrackThree.Returns.Representatives.mark
#print axioms TrackThree.Returns.good_torsion_nearest
#print axioms TrackThree.Returns.greedy_power
#print axioms TrackThree.Returns.Greedy.force
#print axioms TrackThree.Returns.zero_of_greedy_tests
#print axioms TrackThree.Returns.Tower.chain
#print axioms TrackThree.Returns.Tower.run
#print axioms TrackThree.Returns.tower_rate_after
#print axioms TrackThree.Returns.EscapePair.growth
#print axioms TrackThree.Returns.expansion_rate
#print axioms TrackThree.Returns.Tower.rate
#print axioms TrackThree.Returns.escape_sparse
#print axioms TrackThree.Returns.zero_of_escape_pairs
#print axioms TrackThree.Returns.Tower.superlinear
#print axioms TrackThree.Returns.Tower.triple_divisor
#print axioms TrackThree.Returns.Tower.one_divisor
#print axioms TrackThree.Returns.Tagged.trace_threshold
#print axioms TrackThree.Returns.Tagged.odd_trace_threshold
#print axioms TrackThree.Returns.Breaks.escape_three
#print axioms TrackThree.Returns.zero_of_low_cost_pairs
#print axioms TrackThree.Returns.Greedy.inner_growth
#print axioms TrackThree.Returns.zero_of_inner_tests
#print axioms TrackThree.Returns.Greedy.edge_cost
#print axioms TrackThree.Returns.Greedy.force_edge
#print axioms TrackThree.Returns.zero_of_folded_edges
#print axioms TrackThree.Returns.Pivot.failure_iff
#print axioms TrackThree.Returns.pass_iff_null_line
#print axioms TrackThree.Returns.null_stable
#print axioms TrackThree.Returns.Pivot.stable
#print axioms TrackThree.Returns.Fold.image
#print axioms TrackThree.Returns.FoldMatrix.fail
#print axioms TrackThree.Returns.FailsAt.of_inner
#print axioms TrackThree.Returns.Greedy.pivot
#print axioms TrackThree.Returns.Greedy.first_failure
#print axioms TrackThree.Returns.Greedy.gain
#print axioms TrackThree.Returns.Greedy.exact_test
#print axioms TrackThree.Returns.zero_of_fast_greedy
#print axioms TrackThree.Returns.zero_of_final_failure
#print axioms TrackThree.Returns.zero_of_pivot_cost
#print axioms TrackThree.Returns.Greedy.column_lower
#print axioms TrackThree.Returns.zero_of_small_column
#print axioms TrackThree.Returns.minimal_past
#print axioms TrackThree.Returns.RichPast.radii
#print axioms TrackThree.Returns.Radius.fold_iff
#print axioms TrackThree.Returns.Radius.fail_iff
#print axioms TrackThree.Returns.Radius.moving
#print axioms TrackThree.Returns.greedy_radius
#print axioms TrackThree.Returns.shift_count
#print axioms TrackThree.Returns.four_words
#print axioms TrackThree.Returns.triple_reduction
#print axioms TrackThree.Returns.list_reduction
#print axioms TrackThree.Returns.word_basis
#print axioms TrackThree.Returns.WordBasis.kills_iff
#print axioms TrackThree.Returns.WordBasis.stays_iff
#print axioms TrackThree.Returns.WordBasis.fail_iff
#print axioms TrackThree.Returns.three_words
#print axioms TrackThree.Returns.Greedy.short_triple
#print axioms TrackThree.Returns.Tower.pair_basis
#print axioms TrackThree.Returns.Greedy.full_rank
#print axioms TrackThree.Returns.Tower.full_rank
#print axioms TrackThree.Returns.WordBasis.volume_transition
#print axioms TrackThree.Returns.Transition.depth
#print axioms TrackThree.Returns.Transition.Cost.bound
#print axioms TrackThree.Returns.Greedy.det_depth
#print axioms TrackThree.Returns.zero_of_transition_cost
#print axioms TrackThree.Returns.zero_of_transition_sums
#print axioms TrackThree.Returns.tag_basis
#print axioms TrackThree.Returns.WordBasis.tagged_iff
#print axioms TrackThree.Returns.triple_minor
#print axioms TrackThree.Returns.volume_minor
#print axioms TrackThree.Returns.Greedy.volume_bound
#print axioms TrackThree.Returns.zero_of_triple_minors
#print axioms TrackThree.Returns.Greedy.finite_test
#print axioms TrackThree.Returns.finite_tests
#print axioms TrackThree.Returns.zero_of_finite_tests
#print axioms TrackThree.Returns.Radius.prefix_iff
#print axioms TrackThree.Returns.Greedy.visit_digit
#print axioms TrackThree.Returns.zero_of_visit_digits
#print axioms TrackThree.Returns.visit_power
#print axioms TrackThree.Returns.zero_of_visit_tests
#print axioms TrackThree.Returns.Radius.first_visit_count
#print axioms TrackThree.Returns.Radius.visit_count
#print axioms TrackThree.Returns.visit_packing
#print axioms TrackThree.Returns.visit_generators
#print axioms TrackThree.Returns.Fold.edge
#print axioms TrackThree.Returns.Fold.actual_edge
#print axioms TrackThree.Returns.Greedy.parallel_bound
#print axioms TrackThree.Returns.Greedy.no_parallel
#print axioms TrackThree.Returns.Fold.tag_dvd
#print axioms TrackThree.Returns.zero_of_parallel_visits
#print axioms TrackThree.Returns.Fold.shift_digit_eq
#print axioms TrackThree.Returns.Fold.visit_digit_eq
#print axioms TrackThree.Returns.greedy_or_isolated
#print axioms TrackThree.Returns.past_fixation
#print axioms TrackThree.Returns.past_no_parallel
#print axioms TrackThree.Returns.zero_of_past_edges
#print axioms TrackThree.Returns.zero_of_past_minors
#print axioms TrackThree.Returns.label_radius
#print axioms TrackThree.Returns.linear_radius
#print axioms TrackThree.Returns.tower_uniform
#print axioms TrackThree.Returns.automatic_tower
#print axioms TrackThree.Returns.linear_visit_tower
#print axioms TrackThree.Returns.Past.earlier
#print axioms TrackThree.Returns.Earlier.radius
#print axioms TrackThree.Returns.past_agreement
#print axioms TrackThree.Returns.past_modulus
#print axioms TrackThree.Returns.linear_past_modulus
#print axioms TrackThree.Returns.PastAgreement.count
#print axioms TrackThree.Returns.TagDepth.shift_pass
#print axioms TrackThree.Returns.automatic_minor_rate
#print axioms TrackThree.Returns.Fold.count_modEq
#print axioms TrackThree.Returns.Fold.digit_eq_of_dvd
#print axioms TrackThree.Returns.RunDivisor.return_count
#print axioms TrackThree.Returns.Extendible.arbitrarily_long
#print axioms TrackThree.fixedPairs_compact
#print axioms TrackThree.exceptional_cantor
#print axioms TrackThree.zero_of_countable_projection
#print axioms TrackThree.fixedPairs_zero
#print axioms ProjectiveChart.short_omission
#print axioms ProjectiveChart.omitted_of_finite_test
#print axioms TrackThree.common_balance
#print axioms TrackThree.Sector.shift
#print axioms CutFibers.Common.count_length
#print axioms CutFibers.Common.zero_of_four
#print axioms CutFibers.Common.zero_of_repeated
#print axioms CutFibers.Common.separate
#print axioms PeriodicEdge.digit_of_fixed
#print axioms PeriodicEdge.HasPast.continuation
#print axioms PeriodicEdge.no_fixed_powers
#print axioms PeriodicEdge.zero_of_fixed_powers
#print axioms PeriodicEdge.zero_of_late
#print axioms PeriodicEdge.vanish_of_late
#print axioms PeriodicEdge.zero_of_quadratic_forward
#print axioms PeriodicEdge.zero_of_quadratic_backward
#print axioms PeriodicEdge.zero_of_quadratic_row
#print axioms PeriodicEdge.quadratic_ne_zero_of_mem_charts
#print axioms PeriodicEdge.power_bound
#print axioms PeriodicEdge.recurrent_cap
#print axioms PeriodicEdge.family_cap
#print axioms PeriodicEdge.zero_of_recurrent_powers
#print axioms QuadraticRows.small_columns
#print axioms QuadraticRows.one_form
#print axioms QuadraticRows.forward_form
#print axioms QuadraticRows.Admissible.lower
#print axioms QuadraticRows.Admissible.periodic
#print axioms bound_of_check
#print axioms two_lt_eighth
#print axioms binary_predecessor
#print axioms predecessor_signed
#print axioms predecessor_residue
#print axioms Fork.constraints
#print axioms Fork.step_sound
#print axioms Fork.packed_sound
#print axioms Fork.bound
#print axioms Antecedent.constraints
#print axioms Antecedent.check_sound
#print axioms Antecedent.bound
#print axioms bound_of_checkBinary
#print axioms two_lt_eighth_short
#print axioms advance_sound
#print axioms segment_sound
#print axioms bound_of_joined
#print axioms Stream.packed_sound
#print axioms Circuits.ladder_of_check
#print axioms Circuits.Cap12.different_orders
#print axioms Circuits.Cap12.certified
#print axioms Circuits.Cap15.different_orders
#print axioms Circuits.Cap15.certified
#print axioms Circuits.PackedCap16.different_orders
#print axioms Circuits.PackedCap16.certified
#print axioms SCC.Walk.eventually_internal
#print axioms SCC.Walk.periodic_of_le
#print axioms SCC.Walk.keep_branching
#print axioms SCC.Spells.periodic
#print axioms SCC.Walk.keep_branching_blocks

-- A different threshold, a truncated certificate and an invalid step must fail.
example : check 2 9 1 2 exampleSteps = false := by decide +kernel
example : check 2 8 1 2 exampleSteps.dropLast = false := by decide +kernel
example : check 2 8 1 2 ((0, 0) :: exampleSteps) = false := by decide +kernel
example : check 2 8 1 2 shortSteps = false := by decide +kernel
example : checkBinary 9 1 2 shortSteps = false := by decide +kernel
example : checkSegment 8 0 2 1 2 shortSteps = true := by decide +kernel
example : checkSegment 9 0 2 1 2 shortSteps = false := by decide +kernel
example : joined 10 [(10, 6), (7, 4), (4, 0)] = true := by decide +kernel
example : joined 10 [(10, 6), (5, 4), (4, 0)] = false := by decide +kernel

-- 15/73, E=27. The four classes choose the denominators 5, 73, 5, 73.
example : Fork.step 27 15 73 255 9803735367 = (29561, 143883) := by decide +kernel
example : Fork.check 27 29561 143883 29565 143883 [(255, 9803735367)] = true :=
  by decide +kernel
example : Fork.check 27 29560 143883 29565 143883 [(255, 9803735367)] = false :=
  by decide +kernel
example : Fork.step 27 15 73 255 9803735047 = (0, 0) := by decide +kernel
example : Fork.step 30 15 73 255 9803735367 = (0, 0) := by decide +kernel
example : Fork.packed 27 29561 29565 143883
    (String.ofList ([255,199,194,228,194,36].map Char.ofNat)) = true := by
  rw [Fork.packed, String.foldl_eq_foldl_toList, String.toList_ofList]
  decide +kernel
example : Fork.packed 27 29561 29565 143883
    (String.ofList ([255,199,194,228,194].map Char.ofNat)) = false := by
  rw [Fork.packed, String.foldl_eq_foldl_toList, String.toList_ofList]
  decide +kernel

example : Antecedent.interval 27 1 10 32 1 1 = (0, 27) := by decide +kernel

-- A split at depth two, one denominator and one orbit minimum.
example : Antecedent.check 27 29561 143883 29565 143883
    (String.ofList [Char.ofNat 255, Char.ofNat 0, Char.ofNat 73, Char.ofNat 2]) = true := by
  rw [Antecedent.check, String.foldl_eq_foldl_toList, String.toList_ofList]
  decide +kernel

example : Antecedent.check 27 29560 143883 29565 143883
    (String.ofList [Char.ofNat 255, Char.ofNat 0, Char.ofNat 73, Char.ofNat 2]) = false := by
  rw [Antecedent.check, String.foldl_eq_foldl_toList, String.toList_ofList]
  decide +kernel

-- The memo lookup is by both depth and offset. Its empty default is invalid.
example (m : Antecedent.Memo) : Antecedent.leaf 27 29561 143883 1 1 4
    (m.insert (1,1) (29561,143883)) = (29561,143883) := by
  simp [Antecedent.leaf]

example : Antecedent.leaf 27 29565 143883 2 1 4 {} = (0,0) := by
  simp [Antecedent.leaf, Std.HashMap.getD_empty]

-- A truncated preorder cannot certify the step.
example : Antecedent.check 27 29561 143883 29565 143883
    (String.ofList [Char.ofNat 255, Char.ofNat 0, Char.ofNat 73]) = false := by
  rw [Antecedent.check, String.foldl_eq_foldl_toList, String.toList_ofList]
  decide +kernel
