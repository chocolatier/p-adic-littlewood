import PadicLittlewood.PairRate
import PadicLittlewood.BlockRate
import PadicLittlewood.CountWindows
import PadicLittlewood.PerfectReturns
import PadicLittlewood.ReturnGap
import PadicLittlewood.LoopMinors
import PadicLittlewood.TileContent
import PadicLittlewood.PowerNearest
import PadicLittlewood.GreedyEndpoint
import PadicLittlewood.TowerRate
import PadicLittlewood.EscapeRate
import PadicLittlewood.TowerContent
import PadicLittlewood.TileTraceContent
import PadicLittlewood.EscapePowers
import PadicLittlewood.GreedyFinite
import PadicLittlewood.GreedyTriple
import PadicLittlewood.VolumeMinor
import PadicLittlewood.GreedyTransition
import PadicLittlewood.TagBasis
import PadicLittlewood.PairSpan
import PadicLittlewood.VisitDigit
import PadicLittlewood.VisitWindow
import PadicLittlewood.VisitPacking
import PadicLittlewood.FoldEdges
import PadicLittlewood.FoldCounts
import PadicLittlewood.PastFixation
import PadicLittlewood.LabelRadius
import PadicLittlewood.TowerMinorRate
import PadicLittlewood.PastModulus
import PadicLittlewood.TowerRadius
import PadicLittlewood.ShortBasis
import PadicLittlewood.TagRatios
import PadicLittlewood.FourIndex
import PadicLittlewood.OrderSpectrum
import PadicLittlewood.OrderGrowth
import PadicLittlewood.ScanBasis
import PadicLittlewood.TestedOrder
import PadicLittlewood.CountProducts
import PadicLittlewood.ReturnExceptions
import PadicLittlewood.FiberSpan
import PadicLittlewood.TrackThree
import PadicLittlewood.FillingResidues
import PadicLittlewood.FourthWords
import PadicLittlewood.RowCrossing
import PadicLittlewood.PeriodExclusion

open PadicLittlewood

-- Exercise the public entry point at the original quantifiers, including
-- b = 0. A proof needing an extra covering hypothesis cannot pass this test.
example (p : ℕ) [Fact p.Prime] (ε : ℝ) (hε : 0 < ε) :
    TrackThree.ZeroBox {z : ℝ × ℚ_[p] | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧
      ∀ a b : ℤ, 1 ≤ a → 0 ≤ b →
        ε ≤ max |(a : ℝ)| |(b : ℝ)| * |a * z.1 - b| * ‖(a : ℚ_[p]) * z.2 - b‖} :=
  TrackThree.uniformBBEK p ε hε

example {p : ℕ} [Fact p.Prime] {x : ℝ} (hc : 0 < tailConstant p x) :
    TrackThree.ZeroBox (TrackThree.forwardCluster x) :=
  TrackThree.regular_forward_zero hc

#print axioms TrackThree.cutBound_of_limits
#print axioms TrackThree.forward_chart
#print axioms TrackThree.shear_chart
#print axioms TrackThree.real_projection_zero
#print axioms TrackThree.cylinder_bound_pair
#print axioms TrackThree.zeroBox_of_covers
#print axioms TrackThree.many_fillings
#print axioms TrackThree.word_of_edge
#print axioms TrackThree.filling_residue_bound
#print axioms AffineEntropy.info_nonneg
#print axioms AffineEntropy.independent
#print axioms AffineEntropy.deterministic
#print axioms AffineEntropy.uniform
#print axioms AffineEntropy.conditional
#print axioms FiniteInformation.digit_bound
#print axioms FiniteInformation.information_window
#print axioms FiniteInformation.block_charge
#print axioms FiniteInformation.path_cost
#print axioms FiniteInformation.collision_cond_of_rowBound
#print axioms FiniteInformation.finite_bound
#print axioms TrackThree.zero_of_information_rate
#print axioms TrackThree.regular_information_zero
#print axioms TrackThree.regular_word_entropy_zero
#print axioms TrackThree.all_rate_zero
#print axioms TrackThree.family_zeroBox
#print axioms TrackThree.sector_path
#print axioms TrackThree.sector_entropy
#print axioms TrackThree.sector_real_zero
#print axioms TrackThree.fixedPairs_real_zero
#print axioms TrackThree.uniformBBEK_iff_padic
#print axioms TrackThree.Sector.shift
#print axioms TrackThree.common_balance
#print axioms TrackThree.Balanced.basis
#print axioms TrackThree.code_of_basis_abs
#print axioms TrackThree.Sector.transport
#print axioms TrackThree.balanced_witness
#print axioms FiberMotion.rational_packing
#print axioms TrackThree.SectorAlignment.packing_signed
#print axioms TrackThree.count_of_close
#print axioms TrackThree.balanced_count
#print axioms TrackThree.uniformBBEK_of_balancedCount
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
#print axioms TrackThree.Returns.Tower.length_scale
#print axioms TrackThree.Returns.Tower.factor_infix
#print axioms TrackThree.Returns.Tower.cover
#print axioms TrackThree.Returns.Tower.linear_past
#print axioms TrackThree.Returns.LinearPast.rich
#print axioms TrackThree.Returns.bounded_towers_of_linear
#print axioms TrackThree.Returns.bounded_tower_iff
#print axioms TrackThree.Returns.Tower.bounded_replacement
#print axioms TrackThree.Returns.Radius.rank_lower
#print axioms TrackThree.Returns.unbounded_visit_schedule
#print axioms TrackThree.Returns.visit_rank_of_short_tile
#print axioms TrackThree.Returns.visit_rank_of_transitions
#print axioms TrackThree.Returns.visit_transition_local
#print axioms TrackThree.Returns.bounded_of_overlaps
#print axioms TrackThree.Returns.zero_of_arbitrary_radii
#print axioms TrackThree.Returns.linear_radius_of_short_tiles
#print axioms TrackThree.Returns.TransitionBound.linear_radius
#print axioms TrackThree.Returns.visit_bounds_iff_linear
#print axioms TrackThree.Returns.suffix_basis
#print axioms TrackThree.Returns.Radius.short_basis
#print axioms TrackThree.Returns.past_long_shift
#print axioms TrackThree.Returns.past_full_rank
#print axioms TrackThree.Returns.short_rank
#print axioms TrackThree.Returns.short_transitions
#print axioms TrackThree.Returns.WordBasis.min_triple
#print axioms TrackThree.Returns.WordBasis.volume_eq
#print axioms TrackThree.Returns.Tower.tag_rank
#print axioms TrackThree.Returns.Tower.tag_compression
#print axioms TrackThree.Returns.tower_cost_rate
#print axioms TrackThree.Returns.Greedy.transition
#print axioms TrackThree.Returns.Greedy.cost
#print axioms TrackThree.Returns.Transition.index_eq
#print axioms TrackThree.Returns.Greedy.index_bound
#print axioms TrackThree.Returns.suffix_index_bound
#print axioms TrackThree.Returns.zero_of_index_tests
#print axioms TrackThree.Returns.tower_index_rate
#print axioms TrackThree.Returns.tag_ratio_expansion
#print axioms TrackThree.Returns.Combination.triple_dvd
#print axioms TrackThree.Returns.WordBasis.tag_ratio_dvd
#print axioms TrackThree.Returns.WordBasis.card_of_triple
#print axioms TrackThree.Returns.movement_index
#print axioms TrackThree.Returns.four_index
#print axioms TrackThree.Returns.Greedy.four_index
#print axioms TrackThree.Returns.zero_of_four_indices
#print axioms TrackThree.Returns.PairTest.Selected.iff
#print axioms PadicLittlewood.TrackThree.Returns.PairTest.Scans.selected
#print axioms PadicLittlewood.TrackThree.Returns.PairTest.triple_criterion
#print axioms PadicLittlewood.TrackThree.Returns.PairTest.Selected.raw_test
#print axioms PadicLittlewood.TrackThree.Returns.PairTest.Selected.raw_basis
#print axioms PadicLittlewood.TrackThree.Returns.PairTest.Selected.product_basis
#print axioms TrackThree.Returns.Radius.interval_test
#print axioms TrackThree.Returns.Radius.terminal_test
#print axioms TrackThree.Returns.suffix_index_test
#print axioms TrackThree.Returns.RootLoops.tripleValues_subset
#print axioms TrackThree.Returns.RootLoops.algebra_eq
#print axioms TrackThree.Returns.Radius.interval_index
#print axioms TrackThree.Returns.Radius.terminal_index
#print axioms TrackThree.Returns.TripleDiv.raise
#print axioms TrackThree.Returns.TripleDiv.suffix
#print axioms TrackThree.Returns.TripleDiv.checks
#print axioms TrackThree.Returns.fast_of_orders
#print axioms TrackThree.Returns.zero_of_order_tests
#print axioms TrackThree.Returns.zero_of_short_pairs
#print axioms TrackThree.Returns.suffix_order_rate
#print axioms TrackThree.Returns.tested_index_eq
#print axioms TrackThree.Returns.tested_order_rate
#print axioms TrackThree.Returns.ShiftTests.stays_higher
#print axioms TrackThree.Returns.ShiftTests.fail_lower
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
#print axioms TrackThree.forwardValues_zero
#print axioms TrackThree.regular_forward_zero
#print axioms TrackThree.regular_forward_zero_of_lowerLimit_pos
#print axioms FactorLanguage.two_special
#print axioms FourthFree.Stage.small_overlap
#print axioms FourthFree.Stage.count_step
#print axioms FourthFree.Profile.classify
#print axioms FourthFree.two_tails
#print axioms RowCrossing.Steps.hit
#print axioms RowCrossing.no_positive_floor
#print axioms QuadraticTail.periodic
#print axioms QuadraticTail.zero_of_quadratic
#print axioms QuadraticTail.late_of_quadratic_cut
#print axioms QuadraticTail.late_of_quadratic_backward
#print axioms PeriodicEdge.fixed_phase
#print axioms PeriodicEdge.limit_at_mismatch
#print axioms PeriodicEdge.HasPast.orbit
#print axioms OrbitBall.covering
#print axioms CutData.Limit.fixed_of_orbit
#print axioms CutData.Limit.finite_orbit_bound
#print axioms PeriodicEdge.HasPast.continuation
#print axioms PeriodicEdge.zero_of_fixed_powers
#print axioms PeriodicEdge.zero_of_quadratic_forward
#print axioms PeriodicEdge.zero_of_quadratic_backward
#print axioms PeriodicEdge.zero_of_quadratic_row
#check TrackThree.regular_forward_zero
#check TrackThree.regular_forward_zero_of_lowerLimit_pos
#check TrackThree.forwardValues_zero
#check TrackThree.regular_word_entropy_zero
#check TrackThree.fixedPairs_real_zero
#check TrackThree.uniformBBEK_iff_padic
#check TrackThree.uniformBBEK
#check TrackThree.fixedPairs_zero
#check TrackThree.fixedPairs_padic_zero
#check FourthFree.two_tails
#check PeriodicEdge.zero_of_fixed_powers
#check PeriodicEdge.zero_of_quadratic_row

-- These reductions take a single positive constant or a projected countability
-- assertion. Neither requires an extra recurrence or scale hypothesis.
example {p : ℕ} [Fact p.Prime] {x : ℝ} (hc : 0 < tailConstant p x) :
    ∃ f : (ℕ → Bool) → ℚ_[p], Set.range f ⊆
      Prod.snd '' TrackThree.fixedPairs p (tailConstant p x / 2) ∧
      Continuous f ∧ Function.Injective f :=
  TrackThree.exceptional_cantor hc

example {p : ℕ} [Fact p.Prime] (x : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → (Prod.snd '' TrackThree.fixedPairs p ε).Countable) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 :=
  TrackThree.zero_of_countable_projection h
