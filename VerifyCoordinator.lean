import PadicLittlewood.TrackThree
import PadicLittlewood.PrefixPacking
import PadicLittlewood.FiniteCollision
import PadicLittlewood.ProductBudget
import PadicLittlewood.RelativeRate
import PadicLittlewood.ReturnLog
import PadicLittlewood.ReturnExceptions
import PadicLittlewood.ReturnDivisor
import PadicLittlewood.EscapePowers
import PadicLittlewood.GreedyDigit
import PadicLittlewood.FoldMinor
import PadicLittlewood.GreedyPivot
import PadicLittlewood.TowerContent
import PadicLittlewood.ReturnRadius
import PadicLittlewood.VisitDigit
import PadicLittlewood.TileTraceContent

open PadicLittlewood PadicLittlewood.TrackThree

-- Confirm the exact set of tests, both coordinates, and all covering scales.
-- Neither a named dimension statement nor an auxiliary premise occurs here.
theorem coordinator_pair_cover (p : ℕ) [Fact p.Prime] (ε : ℝ) (hε : 0 < ε) :
    ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ n : ℕ, n * r ^ δ ≤ K ∧ ∃ f : Fin n → ℝ × ℚ_[p],
        ∀ z : ℝ × ℚ_[p],
        (0 ≤ z.1 ∧ z.1 ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧
          ∀ a b : ℤ, 1 ≤ a → 0 ≤ b →
            ε ≤ max |(a:ℝ)| |(b:ℝ)| * |a*z.1-b| * ‖(a:ℚ_[p])*z.2-b‖) →
          ∃ i, dist z (f i) ≤ r :=
  fixedPairs_zero p ε hε

#print axioms coordinator_pair_cover
#print axioms FiberMotion.collision_rows
#print axioms FiberMotion.collision_finite_rows
#print axioms FiniteInformation.collision_cond_of_finiteRow
#print axioms FiniteInformation.collision_step
#print axioms regular_information_zero
#print axioms regular_forward_zero
#print axioms fixedPairs_real_zero
#print axioms Sector.shift
#print axioms common_balance
#print axioms Balanced.basis
#print axioms code_of_basis_abs
#print axioms FiberMotion.trace_rational_choice
#print axioms FiberMotion.rational_packing
#print axioms SectorAlignment.packing_signed
#print axioms count_of_close
#print axioms balanced_count
#print axioms fixedPairs_padic_zero
#print axioms uniformBBEK
#print axioms prefix_packing
#print axioms ProductSector.sector
#print axioms ProductSector.forms
#print axioms ProductSector.shift
#print axioms ProductSector.column_at
#print axioms product_delay
#print axioms productLog_subadditive
#print axioms productLog_mono
#print axioms restored_basis
#print axioms codes_via_shift
#print axioms product_balanced_eventually
#print axioms product_code_count
#print axioms product_budget
#print axioms product_limit
#print axioms limit_mem_productCodes
#print axioms product_rates
#print axioms relative_rows_product
#print axioms relative_rows_rate
#print axioms relative_limits_rate
#print axioms Returns.chain_rate
#print axioms Returns.sparse_log_window
#print axioms Returns.zero_of_log_windows
#print axioms Returns.zero_of_dyadic_windows
#print axioms Returns.zero_of_count_windows
#print axioms Returns.zero_of_count_depths
#print axioms Returns.CountWindow.few_zeros
#print axioms Returns.CountWindow.cover_marks
#print axioms Returns.Legal.sublist
#print axioms Returns.Chain.in_window
#print axioms Returns.zero_of_marked_depths
#print axioms Returns.return_bound_trimmed_real
#print axioms Returns.noncommuting_pair
#print axioms Returns.badReturns_bound
#print axioms Returns.simultaneous_returns
#print axioms Returns.select_returns
#print axioms Returns.lateLabel_card
#print axioms Returns.Legal.single_length
#print axioms Returns.Legal.tuple_length
#print axioms Returns.first_of_pair
#print axioms Returns.simultaneous_supply
#print axioms Returns.Supply.first
#print axioms Returns.searchDigits_le
#print axioms Returns.short_of_pair
#print axioms Returns.first_depth_of_cap
#print axioms Returns.first_depth
#print axioms Returns.content_dvd
#print axioms Returns.divisor_before_first
#print axioms Returns.earlier_of_not_dvd
#print axioms Returns.Delay.divisors
#print axioms Returns.zero_of_divisor_failures
#print axioms Returns.TerminalWindow.force
#print axioms Returns.TerminalSystem.force
#print axioms Returns.endpoint_obstruction
#print axioms Returns.system_divisor
#print axioms Returns.EscapePair.growth
#print axioms Returns.escape_sparse
#print axioms Returns.zero_of_escape_pairs
#print axioms Returns.Breaks.escape_three
#print axioms Returns.zero_of_low_cost_pairs
#print axioms Returns.Fold.sound
#print axioms Returns.insertion_loop
#print axioms Returns.stays_inner
#print axioms Returns.Greedy.inner_bound
#print axioms Returns.Greedy.inner_growth
#print axioms Returns.Greedy.force_inner
#print axioms Returns.zero_of_inner_tests
#print axioms Returns.greedy_inner_commute
#print axioms Returns.Greedy.vertex
#print axioms Returns.Greedy.vertex_collision
#print axioms Returns.Greedy.edge_cost
#print axioms Returns.Greedy.force_edge
#print axioms Returns.zero_of_folded_edges
#print axioms Returns.Tower.rate
#print axioms Returns.Tower.superlinear
#print axioms Returns.Tower.triple_divisor
#print axioms Returns.Tower.one_divisor
#print axioms Returns.minimal_past
#print axioms Returns.RichPast.radii
#print axioms Returns.FoldMatrix.fail
#print axioms Returns.FailsAt.of_inner
#print axioms Returns.Greedy.pivot
#print axioms Returns.Pivot.failure_bound
#print axioms Returns.Greedy.first_failure
#print axioms Returns.Radius.fold_iff
#print axioms Returns.Radius.fail_iff
#print axioms Returns.Radius.moving
#print axioms Returns.Tagged.trace_threshold
#print axioms Returns.Tiled.prefix_fold
#print axioms Returns.Radius.prefix_iff
#print axioms Returns.Greedy.visit_digit
#print axioms Returns.zero_of_visit_digits
#print axioms Returns.Tagged.odd_trace_threshold
