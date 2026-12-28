import SquarePeg.PairedDepthsMatched
import SquarePeg.PairedDepthsProfiles
import SquarePeg.PairedDepthsSwitch
import SquarePeg.PairedDepthsOuterIndex
import SquarePeg.PairedDepthsInterpolation
import SquarePeg.PairedDepthsStationary
import SquarePeg.PairedDepthsLocalSquare
import SquarePeg.PairedDepthsSharePair
import SquarePeg.PairedDepthsForcedPassage
import SquarePeg.PairedDepthsTransverseFamily
import SquarePeg.PairedDepthsBalancedFamily
import SquarePeg.PairedDepthsCorrectedStrip
import SquarePeg.PairedDepthsSlit
import SquarePeg.PairedDepthsRayMotion
import SquarePeg.PairedDepthsRayNear
import SquarePeg.PairedDepthsPatch
import SquarePeg.PairedDepthsTipAxis
#print SquarePeg.ArcReturn.PairedDepths.PairedCuts
#print SquarePeg.ArcReturn.PairedDepths.CoversRises

#check SquarePeg.ArcReturn.PairedDepths.shared_depression
#check SquarePeg.ArcReturn.PairedDepths.forced_falls
#check SquarePeg.ArcReturn.PairedDepths.forced_rises
#check SquarePeg.ArcReturn.PairedDepths.outer_cut_geometry
#check SquarePeg.ArcReturn.PairedDepths.suspension_bound
#check SquarePeg.ArcReturn.PairedDepths.mixed_left_edge
#check SquarePeg.ArcReturn.PairedDepths.mixed_right_edge
#print axioms SquarePeg.ArcReturn.PairedDepths.actual_mean_deficit
#print axioms SquarePeg.ArcReturn.PairedDepths.adjusted_diagonal
#print axioms SquarePeg.ArcReturn.PairedDepths.affine_minorant
#print axioms SquarePeg.ArcReturn.PairedDepths.all_shifts_cut
#print axioms SquarePeg.ArcReturn.PairedDepths.averaged_shift
#print axioms SquarePeg.ArcReturn.PairedDepths.axes_excluded
#print axioms SquarePeg.ArcReturn.PairedDepths.backward_sum
#print axioms SquarePeg.ArcReturn.PairedDepths.bottom_left
#print axioms SquarePeg.ArcReturn.PairedDepths.bottom_right
#print axioms SquarePeg.ArcReturn.PairedDepths.boundary_zero_time
#print axioms SquarePeg.ArcReturn.PairedDepths.common_span
#print axioms SquarePeg.ArcReturn.PairedDepths.cone_record
#print axioms SquarePeg.ArcReturn.PairedDepths.continuous_shift
#print axioms SquarePeg.ArcReturn.PairedDepths.cost_bound
#print axioms SquarePeg.ArcReturn.PairedDepths.depth_pair
#print axioms SquarePeg.ArcReturn.PairedDepths.diagonal_face
#print axioms SquarePeg.ArcReturn.PairedDepths.double_level_data
#print axioms SquarePeg.ArcReturn.PairedDepths.earlier_low_point
#print axioms SquarePeg.ArcReturn.PairedDepths.earlier_south
#print axioms SquarePeg.ArcReturn.PairedDepths.endpoint_tents
#print axioms SquarePeg.ArcReturn.PairedDepths.envelope_derivative
#print axioms SquarePeg.ArcReturn.PairedDepths.every_outgoing_shift
#print axioms SquarePeg.ArcReturn.PairedDepths.exact_positive_count
#print axioms SquarePeg.ArcReturn.PairedDepths.exists_unique_shift
#print axioms SquarePeg.ArcReturn.PairedDepths.exit_height_data
#print axioms SquarePeg.ArcReturn.PairedDepths.first_variation
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_falls
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_rise_point
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_rises
#print axioms SquarePeg.ArcReturn.PairedDepths.full_floor
#print axioms SquarePeg.ArcReturn.PairedDepths.genuine_inner_depths
#print axioms SquarePeg.ArcReturn.PairedDepths.incompatible_index
#print axioms SquarePeg.ArcReturn.PairedDepths.index_zero
#print axioms SquarePeg.ArcReturn.PairedDepths.initial_fraction
#print axioms SquarePeg.ArcReturn.PairedDepths.joint_derivative
#print axioms SquarePeg.ArcReturn.PairedDepths.left_extension
#print axioms SquarePeg.ArcReturn.PairedDepths.local_height_cut
#print axioms SquarePeg.ArcReturn.PairedDepths.lower_chord
#print axioms SquarePeg.ArcReturn.PairedDepths.mark_order
#print axioms SquarePeg.ArcReturn.PairedDepths.mark_to_shift
#print axioms SquarePeg.ArcReturn.PairedDepths.mean_budget
#print axioms SquarePeg.ArcReturn.PairedDepths.mean_deficit
#print axioms SquarePeg.ArcReturn.PairedDepths.minimizing_shift
#print axioms SquarePeg.ArcReturn.PairedDepths.mixed_heights
#print axioms SquarePeg.ArcReturn.PairedDepths.mixed_left_edge
#print axioms SquarePeg.ArcReturn.PairedDepths.mixed_right_edge
#print axioms SquarePeg.ArcReturn.PairedDepths.negative_turn_impossible
#print axioms SquarePeg.ArcReturn.PairedDepths.nonnegative_height
#print axioms SquarePeg.ArcReturn.PairedDepths.normal_split
#print axioms SquarePeg.ArcReturn.PairedDepths.octant_total
#print axioms SquarePeg.ArcReturn.PairedDepths.one_sided_cut
#print axioms SquarePeg.ArcReturn.PairedDepths.one_sided_order
#print axioms SquarePeg.ArcReturn.PairedDepths.ordered_contacts
#print axioms SquarePeg.ArcReturn.PairedDepths.outer_cut_geometry
#print axioms SquarePeg.ArcReturn.PairedDepths.positive_cut
#print axioms SquarePeg.ArcReturn.PairedDepths.positive_first_mark
#print axioms SquarePeg.ArcReturn.PairedDepths.potential_D
#print axioms SquarePeg.ArcReturn.PairedDepths.potential_t
#print axioms SquarePeg.ArcReturn.PairedDepths.potential_x
#print axioms SquarePeg.ArcReturn.PairedDepths.profile_chord
#print axioms SquarePeg.ArcReturn.PairedDepths.profile_derivative
#print axioms SquarePeg.ArcReturn.PairedDepths.profile_full
#print axioms SquarePeg.ArcReturn.PairedDepths.profile_lower
#print axioms SquarePeg.ArcReturn.PairedDepths.record_conflict
#print axioms SquarePeg.ArcReturn.PairedDepths.record_mark_sign
#print axioms SquarePeg.ArcReturn.PairedDepths.reduced_gradient
#print axioms SquarePeg.ArcReturn.PairedDepths.rise_floor
#print axioms SquarePeg.ArcReturn.PairedDepths.rise_shortening
#print axioms SquarePeg.ArcReturn.PairedDepths.running_record
#print axioms SquarePeg.ArcReturn.PairedDepths.scale_quadratic
#print axioms SquarePeg.ArcReturn.PairedDepths.sector_average
#print axioms SquarePeg.ArcReturn.PairedDepths.sector_cut
#print axioms SquarePeg.ArcReturn.PairedDepths.sector_floor
#print axioms SquarePeg.ArcReturn.PairedDepths.sector_shortening
#print axioms SquarePeg.ArcReturn.PairedDepths.shared_depression
#print axioms SquarePeg.ArcReturn.PairedDepths.shift_gap_sum
#print axioms SquarePeg.ArcReturn.PairedDepths.shift_growth
#print axioms SquarePeg.ArcReturn.PairedDepths.shift_order
#print axioms SquarePeg.ArcReturn.PairedDepths.shift_to_mark
#print axioms SquarePeg.ArcReturn.PairedDepths.shortening_estimate
#print axioms SquarePeg.ArcReturn.PairedDepths.signed_excess_example
#print axioms SquarePeg.ArcReturn.PairedDepths.slope_charge
#print axioms SquarePeg.ArcReturn.PairedDepths.south_is_real
#print axioms SquarePeg.ArcReturn.PairedDepths.square_floor
#print axioms SquarePeg.ArcReturn.PairedDepths.square_from_zero
#print axioms SquarePeg.ArcReturn.PairedDepths.stationary_order
#print axioms SquarePeg.ArcReturn.PairedDepths.strict_rescale
#print axioms SquarePeg.ArcReturn.PairedDepths.support_with_slack
#print axioms SquarePeg.ArcReturn.PairedDepths.supporting_slope_bound
#print axioms SquarePeg.ArcReturn.PairedDepths.suspension_bound
#print axioms SquarePeg.ArcReturn.PairedDepths.tangent_formula
#print axioms SquarePeg.ArcReturn.PairedDepths.three_record_obstructions
#print axioms SquarePeg.ArcReturn.PairedDepths.turning_obstruction
#print axioms SquarePeg.ArcReturn.PairedDepths.uniform_gap
#print axioms SquarePeg.ArcReturn.PairedDepths.unique_shift
#print axioms SquarePeg.ArcReturn.PairedDepths.upper_clearance
#print axioms SquarePeg.ArcReturn.PairedDepths.vertical_at_zero
#print axioms SquarePeg.ArcReturn.PairedDepths.wedge_boundary
#print axioms SquarePeg.ArcReturn.PairedDepths.wide_face
#print axioms SquarePeg.ArcReturn.PairedDepths.wrong_side_forbidden

-- Coupled contacts
#print SquarePeg.ArcReturn.PairedDepths.CornerLift
#print SquarePeg.ArcReturn.PairedDepths.TopFailures
#print SquarePeg.ArcReturn.PairedDepths.SharedExits
#print SquarePeg.ArcReturn.PairedDepths.CommonLevel
#check SquarePeg.ArcReturn.PairedDepths.joined_drops
#check SquarePeg.ArcReturn.PairedDepths.mixed_drop
#check SquarePeg.ArcReturn.PairedDepths.paired_leads
#check SquarePeg.ArcReturn.PairedDepths.contact_family
#check SquarePeg.ArcReturn.PairedDepths.negative_cutoff
#check SquarePeg.ArcReturn.PairedDepths.exit_of_top_failures
#check SquarePeg.ArcReturn.PairedDepths.opposite_at_cut
#check SquarePeg.ArcReturn.PairedDepths.inner_gaps
#check SquarePeg.ArcReturn.PairedDepths.exit_band_separation
#check SquarePeg.ArcReturn.PairedDepths.split_exits
#check SquarePeg.ArcReturn.PairedDepths.three_at_cut
#check SquarePeg.ArcReturn.PairedDepths.square_of_common_level
#check SquarePeg.ArcReturn.PairedDepths.outer_dichotomy
#check SquarePeg.ArcReturn.PairedDepths.outer_index_one
#check SquarePeg.ArcReturn.PairedDepths.IndexedLift.grid
#check SquarePeg.ArcReturn.PairedDepths.grid_invariant
#check SquarePeg.ArcReturn.PairedDepths.suspension_size
#check SquarePeg.ArcReturn.PairedDepths.suspension_zero

#print axioms SquarePeg.ArcReturn.PairedDepths.Avoids.no_crossing
#print axioms SquarePeg.ArcReturn.PairedDepths.CommonLevel.contact
#print axioms SquarePeg.ArcReturn.PairedDepths.ContactFamily.by_rule
#print axioms SquarePeg.ArcReturn.PairedDepths.ContactFamily.hit
#print axioms SquarePeg.ArcReturn.PairedDepths.ContactFamily.left_slice
#print axioms SquarePeg.ArcReturn.PairedDepths.ContactFamily.negative_slice
#print axioms SquarePeg.ArcReturn.PairedDepths.ContactFamily.negative_sweep
#print axioms SquarePeg.ArcReturn.PairedDepths.ContactFamily.right_slice
#print axioms SquarePeg.ArcReturn.PairedDepths.ContactFamily.slice
#print axioms SquarePeg.ArcReturn.PairedDepths.CornerLift.edge_high
#print axioms SquarePeg.ArcReturn.PairedDepths.CornerLift.edge_low
#print axioms SquarePeg.ArcReturn.PairedDepths.CornerLift.high
#print axioms SquarePeg.ArcReturn.PairedDepths.CornerLift.low
#print axioms SquarePeg.ArcReturn.PairedDepths.CornerLift.south
#print axioms SquarePeg.ArcReturn.PairedDepths.ExitAt.level
#print axioms SquarePeg.ArcReturn.PairedDepths.ExitAt.nonnegative
#print axioms SquarePeg.ArcReturn.PairedDepths.ExitOn.positive
#print axioms SquarePeg.ArcReturn.PairedDepths.IndexedLift.grid
#print axioms SquarePeg.ArcReturn.PairedDepths.NegativeAt.level
#print axioms SquarePeg.ArcReturn.PairedDepths.NegativeAt.outside
#print axioms SquarePeg.ArcReturn.PairedDepths.NegativeAt.strict
#print axioms SquarePeg.ArcReturn.PairedDepths.NonnegativeInner.data
#print axioms SquarePeg.ArcReturn.PairedDepths.RootData.flatten
#print axioms SquarePeg.ArcReturn.PairedDepths.RootData.freeze
#print axioms SquarePeg.ArcReturn.PairedDepths.RootData.inside
#print axioms SquarePeg.ArcReturn.PairedDepths.SharedExits.cuts
#print axioms SquarePeg.ArcReturn.PairedDepths.SmoothTop.weak
#print axioms SquarePeg.ArcReturn.PairedDepths.SouthNorth.obstructions
#print axioms SquarePeg.ArcReturn.PairedDepths.above_height
#print axioms SquarePeg.ArcReturn.PairedDepths.above_ray
#print axioms SquarePeg.ArcReturn.PairedDepths.arm_marks
#print axioms SquarePeg.ArcReturn.PairedDepths.arm_positive
#print axioms SquarePeg.ArcReturn.PairedDepths.axis_correction
#print axioms SquarePeg.ArcReturn.PairedDepths.below_ray
#print axioms SquarePeg.ArcReturn.PairedDepths.bend_chart
#print axioms SquarePeg.ArcReturn.PairedDepths.bend_order
#print axioms SquarePeg.ArcReturn.PairedDepths.bent_records
#print axioms SquarePeg.ArcReturn.PairedDepths.blend_neg
#print axioms SquarePeg.ArcReturn.PairedDepths.blend_pos
#print axioms SquarePeg.ArcReturn.PairedDepths.chart_argument
#print axioms SquarePeg.ArcReturn.PairedDepths.chart_positive
#print axioms SquarePeg.ArcReturn.PairedDepths.clockwise_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.clockwise_im
#print axioms SquarePeg.ArcReturn.PairedDepths.clockwise_lift
#print axioms SquarePeg.ArcReturn.PairedDepths.clockwise_ne
#print axioms SquarePeg.ArcReturn.PairedDepths.clockwise_re
#print axioms SquarePeg.ArcReturn.PairedDepths.column_curl
#print axioms SquarePeg.ArcReturn.PairedDepths.compact_arm
#print axioms SquarePeg.ArcReturn.PairedDepths.compact_inner_band
#print axioms SquarePeg.ArcReturn.PairedDepths.complement_record
#print axioms SquarePeg.ArcReturn.PairedDepths.cone_upper
#print axioms SquarePeg.ArcReturn.PairedDepths.contact_family
#print axioms SquarePeg.ArcReturn.PairedDepths.coords_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.coords_im
#print axioms SquarePeg.ArcReturn.PairedDepths.coords_re
#print axioms SquarePeg.ArcReturn.PairedDepths.corner_zero
#print axioms SquarePeg.ArcReturn.PairedDepths.crossing_zero
#print axioms SquarePeg.ArcReturn.PairedDepths.cut_coordinates
#print axioms SquarePeg.ArcReturn.PairedDepths.cutoff_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.cutoff_family
#print axioms SquarePeg.ArcReturn.PairedDepths.delta_from_arg
#print axioms SquarePeg.ArcReturn.PairedDepths.diagonal_family
#print axioms SquarePeg.ArcReturn.PairedDepths.drop_between
#print axioms SquarePeg.ArcReturn.PairedDepths.drop_margin
#print axioms SquarePeg.ArcReturn.PairedDepths.equal_grid_index
#print axioms SquarePeg.ArcReturn.PairedDepths.equal_share
#print axioms SquarePeg.ArcReturn.PairedDepths.error_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.exit_band_separation
#print axioms SquarePeg.ArcReturn.PairedDepths.exit_cover
#print axioms SquarePeg.ArcReturn.PairedDepths.exit_of_top_failures
#print axioms SquarePeg.ArcReturn.PairedDepths.extend_argument
#print axioms SquarePeg.ArcReturn.PairedDepths.far_positive
#print axioms SquarePeg.ArcReturn.PairedDepths.flat_count
#print axioms SquarePeg.ArcReturn.PairedDepths.gap_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.genuine_negative
#print axioms SquarePeg.ArcReturn.PairedDepths.genuine_of_signs
#print axioms SquarePeg.ArcReturn.PairedDepths.graph_square
#print axioms SquarePeg.ArcReturn.PairedDepths.grid_invariant
#print axioms SquarePeg.ArcReturn.PairedDepths.height_lower
#print axioms SquarePeg.ArcReturn.PairedDepths.high_at_height
#print axioms SquarePeg.ArcReturn.PairedDepths.horizontal_delta
#print axioms SquarePeg.ArcReturn.PairedDepths.indexed_lift
#print axioms SquarePeg.ArcReturn.PairedDepths.inner_complement
#print axioms SquarePeg.ArcReturn.PairedDepths.inner_continuous
#print axioms SquarePeg.ArcReturn.PairedDepths.inner_floor
#print axioms SquarePeg.ArcReturn.PairedDepths.inner_gaps
#print axioms SquarePeg.ArcReturn.PairedDepths.inner_im
#print axioms SquarePeg.ArcReturn.PairedDepths.inner_re
#print axioms SquarePeg.ArcReturn.PairedDepths.inner_share
#print axioms SquarePeg.ArcReturn.PairedDepths.inner_signs
#print axioms SquarePeg.ArcReturn.PairedDepths.interpolation_bound
#print axioms SquarePeg.ArcReturn.PairedDepths.joined_drops
#print axioms SquarePeg.ArcReturn.PairedDepths.leads_left
#print axioms SquarePeg.ArcReturn.PairedDepths.leads_right
#print axioms SquarePeg.ArcReturn.PairedDepths.left_anchor
#print axioms SquarePeg.ArcReturn.PairedDepths.left_correction
#print axioms SquarePeg.ArcReturn.PairedDepths.left_half_delta
#print axioms SquarePeg.ArcReturn.PairedDepths.mixed_drop
#print axioms SquarePeg.ArcReturn.PairedDepths.negative_cutoff
#print axioms SquarePeg.ArcReturn.PairedDepths.negative_floor
#print axioms SquarePeg.ArcReturn.PairedDepths.no_two_turns
#print axioms SquarePeg.ArcReturn.PairedDepths.odd_compare
#print axioms SquarePeg.ArcReturn.PairedDepths.odd_row
#print axioms SquarePeg.ArcReturn.PairedDepths.odd_row_step
#print axioms SquarePeg.ArcReturn.PairedDepths.opposite_at_cut
#print axioms SquarePeg.ArcReturn.PairedDepths.ordered_gaps
#print axioms SquarePeg.ArcReturn.PairedDepths.ordered_levels
#print axioms SquarePeg.ArcReturn.PairedDepths.outer_continuous
#print axioms SquarePeg.ArcReturn.PairedDepths.outer_dichotomy
#print axioms SquarePeg.ArcReturn.PairedDepths.outer_index_bounds
#print axioms SquarePeg.ArcReturn.PairedDepths.outer_index_one
#print axioms SquarePeg.ArcReturn.PairedDepths.outer_no_zero
#print axioms SquarePeg.ArcReturn.PairedDepths.outer_share
#print axioms SquarePeg.ArcReturn.PairedDepths.outer_signs
#print axioms SquarePeg.ArcReturn.PairedDepths.paired_leads
#print axioms SquarePeg.ArcReturn.PairedDepths.paired_steps
#print axioms SquarePeg.ArcReturn.PairedDepths.past_left
#print axioms SquarePeg.ArcReturn.PairedDepths.past_right
#print axioms SquarePeg.ArcReturn.PairedDepths.profile_share
#print axioms SquarePeg.ArcReturn.PairedDepths.profile_tests
#print axioms SquarePeg.ArcReturn.PairedDepths.rectangle_curl
#print axioms SquarePeg.ArcReturn.PairedDepths.right_anchor
#print axioms SquarePeg.ArcReturn.PairedDepths.right_half_delta
#print axioms SquarePeg.ArcReturn.PairedDepths.rule_of_direction
#print axioms SquarePeg.ArcReturn.PairedDepths.same_half_delta
#print axioms SquarePeg.ArcReturn.PairedDepths.scale_gap
#print axioms SquarePeg.ArcReturn.PairedDepths.shared_exits_of_top_failures
#print axioms SquarePeg.ArcReturn.PairedDepths.shared_inner_bound
#print axioms SquarePeg.ArcReturn.PairedDepths.shares_closed
#print axioms SquarePeg.ArcReturn.PairedDepths.shares_component
#print axioms SquarePeg.ArcReturn.PairedDepths.shares_eq
#print axioms SquarePeg.ArcReturn.PairedDepths.shares_forced
#print axioms SquarePeg.ArcReturn.PairedDepths.shares_nonpos
#print axioms SquarePeg.ArcReturn.PairedDepths.short_edge_orders
#print axioms SquarePeg.ArcReturn.PairedDepths.short_floor
#print axioms SquarePeg.ArcReturn.PairedDepths.smooth_cut
#print axioms SquarePeg.ArcReturn.PairedDepths.smooth_radius
#print axioms SquarePeg.ArcReturn.PairedDepths.south_count_at
#print axioms SquarePeg.ArcReturn.PairedDepths.south_increment
#print axioms SquarePeg.ArcReturn.PairedDepths.south_north_gap
#print axioms SquarePeg.ArcReturn.PairedDepths.southwest_sign
#print axioms SquarePeg.ArcReturn.PairedDepths.split_changes
#print axioms SquarePeg.ArcReturn.PairedDepths.split_exits
#print axioms SquarePeg.ArcReturn.PairedDepths.square_of_common_level
#print axioms SquarePeg.ArcReturn.PairedDepths.strict_sum
#print axioms SquarePeg.ArcReturn.PairedDepths.suspension_bottom
#print axioms SquarePeg.ArcReturn.PairedDepths.suspension_sides
#print axioms SquarePeg.ArcReturn.PairedDepths.suspension_size
#print axioms SquarePeg.ArcReturn.PairedDepths.suspension_top
#print axioms SquarePeg.ArcReturn.PairedDepths.suspension_zero
#print axioms SquarePeg.ArcReturn.PairedDepths.switch_level
#print axioms SquarePeg.ArcReturn.PairedDepths.three_at_cut
#print axioms SquarePeg.ArcReturn.PairedDepths.truncated_arm
#print axioms SquarePeg.ArcReturn.PairedDepths.uniform_order
#print axioms SquarePeg.ArcReturn.PairedDepths.upper_argument
#print axioms SquarePeg.ArcReturn.PairedDepths.vertical_coordinates
#print axioms SquarePeg.ArcReturn.PairedDepths.vertical_delta
#print axioms SquarePeg.ArcReturn.PairedDepths.weak_compact
#print axioms SquarePeg.ArcReturn.PairedDepths.weak_exit
#print axioms SquarePeg.ArcReturn.PairedDepths.weight_control

-- Inherited inner index and forced paired cuts
#check SquarePeg.ArcReturn.PairedDepths.transfer_index
#check SquarePeg.ArcReturn.PairedDepths.inherit_inner
#check SquarePeg.ArcReturn.PairedDepths.Lattice.euler_bound
#check SquarePeg.ArcReturn.PairedDepths.Lattice.fine_transport
#check SquarePeg.ArcReturn.PairedDepths.Lattice.RegularBox.failure
#check SquarePeg.ArcReturn.PairedDepths.forced_smooth_top
#check SquarePeg.ArcReturn.PairedDepths.forced_paired_cuts
#check SquarePeg.ArcReturn.PairedDepths.forced_shared_exits
#check SquarePeg.ArcReturn.PairedDepths.forced_three
#check SquarePeg.ArcReturn.PairedDepths.Lattice.component_at_test
#check SquarePeg.ArcReturn.PairedDepths.forced_action_trace
#check SquarePeg.ArcReturn.PairedDepths.zero_action_trace
#check SquarePeg.ArcReturn.PairedDepths.earlier_segments
#check SquarePeg.ArcReturn.PairedDepths.forced_fixed_shift
#check SquarePeg.ArcReturn.PairedDepths.three_stationary
#check SquarePeg.ArcReturn.PairedDepths.square_of_stationary_family
#check SquarePeg.ArcReturn.PairedDepths.ShiftChart.prescribed_trace
#check SquarePeg.ArcReturn.PairedDepths.forced_outgoing
#check SquarePeg.ArcReturn.PairedDepths.forced_low_point
#check SquarePeg.ArcReturn.PairedDepths.both_arms_oscillate
#check SquarePeg.ArcReturn.PairedDepths.square_or_index_or_oscillation
#check SquarePeg.ArcReturn.PairedDepths.StationaryWindow.projection
#check SquarePeg.ArcReturn.PairedDepths.forced_stationary_interval
#check SquarePeg.ArcReturn.PairedDepths.square_of_stationary_windows
#check SquarePeg.ArcReturn.PairedDepths.FlowCut.edges
#check SquarePeg.ArcReturn.PairedDepths.exists_shift_flow
#check SquarePeg.ArcReturn.PairedDepths.forced_outer_trace
#check SquarePeg.ArcReturn.PairedDepths.forced_all_shares
#check SquarePeg.ArcReturn.PairedDepths.forced_share_alternative
#check SquarePeg.ArcReturn.PairedDepths.sheet_or_three_stationary
#check SquarePeg.ArcReturn.PairedDepths.ShiftLine.dichotomy
#check SquarePeg.ArcReturn.PairedDepths.forced_shift_arc
#check SquarePeg.ArcReturn.PairedDepths.forced_shift_passage
#check SquarePeg.ArcReturn.PairedDepths.ShiftPassage.hit
#check SquarePeg.ArcReturn.PairedDepths.GraphAction.negative_order
#check SquarePeg.ArcReturn.PairedDepths.GraphAction.positive_order
#check SquarePeg.ArcReturn.PairedDepths.ShiftLine.InsideRun.ordered
#check SquarePeg.ArcReturn.PairedDepths.transverse_strip
#check SquarePeg.ArcReturn.PairedDepths.ShiftLine.transverse
#check SquarePeg.ArcReturn.PairedDepths.equalTest_rectangle
#check SquarePeg.ArcReturn.PairedDepths.equalTest_perpendicular
#check SquarePeg.ArcReturn.PairedDepths.equalTest_defect_bound
#check SquarePeg.ArcReturn.PairedDepths.diagonal_order
#check SquarePeg.ArcReturn.PairedDepths.AllShares.diagonal_pair
#check SquarePeg.ArcReturn.PairedDepths.forced_diagonal_alternative
#check SquarePeg.ArcReturn.PairedDepths.DoubleRetreat.diagonal_family
#check SquarePeg.ArcReturn.PairedDepths.forced_diagonal_geometry
#check SquarePeg.ArcReturn.PairedDepths.Localization.corrected_strip
#check SquarePeg.ArcReturn.PairedDepths.Localization.select_ray
#check SquarePeg.ArcReturn.PairedDepths.Localization.ray_avoid
#check SquarePeg.ArcReturn.PairedDepths.Localization.covers_level
#check SquarePeg.ArcReturn.PairedDepths.Localization.make_patch
#check SquarePeg.ArcReturn.PairedDepths.Localization.axis_lift

#print axioms SquarePeg.ArcReturn.PairedDepths.ActionTrace.exit
#print axioms SquarePeg.ArcReturn.PairedDepths.ActionTrace.segments
#print axioms SquarePeg.ArcReturn.PairedDepths.AllShares.alternative
#print axioms SquarePeg.ArcReturn.PairedDepths.AllShares.compact_prior
#print axioms SquarePeg.ArcReturn.PairedDepths.AllShares.diagonal_pair
#print axioms SquarePeg.ArcReturn.PairedDepths.AllShares.exact_shift
#print axioms SquarePeg.ArcReturn.PairedDepths.AllShares.exists_prior
#print axioms SquarePeg.ArcReturn.PairedDepths.AllShares.prior_segments
#print axioms SquarePeg.ArcReturn.PairedDepths.AllShares.prior_strict
#print axioms SquarePeg.ArcReturn.PairedDepths.AllShares.sheets
#print axioms SquarePeg.ArcReturn.PairedDepths.AllShares.split
#print axioms SquarePeg.ArcReturn.PairedDepths.CornerLift.positive_index
#print axioms SquarePeg.ArcReturn.PairedDepths.Diagonal.balanced
#print axioms SquarePeg.ArcReturn.PairedDepths.Diagonal.defects
#print axioms SquarePeg.ArcReturn.PairedDepths.Diagonal.dot_eq
#print axioms SquarePeg.ArcReturn.PairedDepths.Diagonal.dot_sides
#print axioms SquarePeg.ArcReturn.PairedDepths.Diagonal.first_eq
#print axioms SquarePeg.ArcReturn.PairedDepths.Diagonal.meanSpan_eq
#print axioms SquarePeg.ArcReturn.PairedDepths.Diagonal.meanSpan_pos
#print axioms SquarePeg.ArcReturn.PairedDepths.Diagonal.midDiff_eq
#print axioms SquarePeg.ArcReturn.PairedDepths.Diagonal.second_eq
#print axioms SquarePeg.ArcReturn.PairedDepths.Diagonal.sides
#print axioms SquarePeg.ArcReturn.PairedDepths.DirectedPair.label_or_diagonal
#print axioms SquarePeg.ArcReturn.PairedDepths.DoubleRetreat.diagonal_family
#print axioms SquarePeg.ArcReturn.PairedDepths.EarlierSegments.interval
#print axioms SquarePeg.ArcReturn.PairedDepths.EarlierSegments.prior
#print axioms SquarePeg.ArcReturn.PairedDepths.EarlierSegments.prior_range
#print axioms SquarePeg.ArcReturn.PairedDepths.EarlierSegments.prior_strict
#print axioms SquarePeg.ArcReturn.PairedDepths.EarlierSegments.share
#print axioms SquarePeg.ArcReturn.PairedDepths.EarlierSegments.stationary_point
#print axioms SquarePeg.ArcReturn.PairedDepths.EarlierSegments.trace
#print axioms SquarePeg.ArcReturn.PairedDepths.EarlierSegments.window
#print axioms SquarePeg.ArcReturn.PairedDepths.FixedShiftStationary.bounded
#print axioms SquarePeg.ArcReturn.PairedDepths.FixedShiftStationary.opposite
#print axioms SquarePeg.ArcReturn.PairedDepths.FlowCut.Valid.at_slice
#print axioms SquarePeg.ArcReturn.PairedDepths.FlowCut.Valid.pos
#print axioms SquarePeg.ArcReturn.PairedDepths.FlowCut.action_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.FlowCut.action_point
#print axioms SquarePeg.ArcReturn.PairedDepths.FlowCut.approximate_trace
#print axioms SquarePeg.ArcReturn.PairedDepths.FlowCut.coord_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.FlowCut.edges
#print axioms SquarePeg.ArcReturn.PairedDepths.FlowCut.error_closed
#print axioms SquarePeg.ArcReturn.PairedDepths.FlowCut.exists_approx
#print axioms SquarePeg.ArcReturn.PairedDepths.FlowCut.in_band
#print axioms SquarePeg.ArcReturn.PairedDepths.FlowCut.point_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.FlowCut.regular
#print axioms SquarePeg.ArcReturn.PairedDepths.FlowCut.slopes
#print axioms SquarePeg.ArcReturn.PairedDepths.FlowCut.tangent
#print axioms SquarePeg.ArcReturn.PairedDepths.GraphAction.drop
#print axioms SquarePeg.ArcReturn.PairedDepths.GraphAction.first_bound
#print axioms SquarePeg.ArcReturn.PairedDepths.GraphAction.lower_max
#print axioms SquarePeg.ArcReturn.PairedDepths.GraphAction.max_drop
#print axioms SquarePeg.ArcReturn.PairedDepths.GraphAction.negative_order
#print axioms SquarePeg.ArcReturn.PairedDepths.GraphAction.positive_order
#print axioms SquarePeg.ArcReturn.PairedDepths.GraphAction.reverse_inner
#print axioms SquarePeg.ArcReturn.PairedDepths.GraphAction.reverse_outer
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Collar.transport
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Connects.edge
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Connects.mono
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Connects.refl
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Connects.symm
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Connects.trans
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.bound
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.cancel
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.chain
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.corner_step
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.cube_iff
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.edges_iff
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.euler_eq
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.exact_faces
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.faces_edges
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.fill
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.global_curl
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.layer_iff
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.spread_add
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.spread_out
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Cubical.spread_smul
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Linked.connects
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Moving.uphill
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Moving.zero
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Parallel.cancel
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Passage.above
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Passage.lower
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.RegularBox.action_window
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.RegularBox.failure
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Rising.back
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Rising.backward
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Rising.cancel
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Rising.direct
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.SeparatesLevel.patch_bottom
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.SeparatesLevel.patch_top
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.ToRail.mem
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.Up.unit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.adjoins_close
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.at_first
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.at_last
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.away_ends
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.basin_edge
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.basin_mono
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.basin_sub
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.boundary_sum
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.cancel_count
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.cancel_parallel
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.change_apply
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.change_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.change_mem
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.change_same
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.change_twice
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.component_at_test
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.connects_corners
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.connects_rect
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.corner_near
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.count_above
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.count_basin
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.count_high_basin
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.count_on
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.count_wall
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.critical_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.crossings_compact
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.discrete_transport
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.domain_compact
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.edge_mvt
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.edges_of_deriv
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.end_total
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.euler_basin
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.euler_bound
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.euler_wall
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.exists_rank
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.face_room
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_all
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_basin
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_choose
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_collar
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_connects
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_ends
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_high
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_imp
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_joins
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_left
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_low
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_negative
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_pos
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_rail
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_right
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_room
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_segment
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_summit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_top
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_total
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_trace_collar
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_trace_sum
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fine_transport
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.fixed_coordinate
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.flat_prism
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.high_sub
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.increasing_edge
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.interior_step
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.joins_ends
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.layer_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.layer_move
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.layer_parallel
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.layer_rising
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.layer_top
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.level_compact
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.lift_in_box
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.lift_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.lift_top
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.linked_basin
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.linked_basin_compl
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.linked_high
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.linked_low
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.low_column
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.lower_corner
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.margins_of_not_failed
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.mask_empty
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.mask_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.mask_summit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.mem_basin
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.mem_box
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.mem_cellsOn
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.mem_high
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.mem_mask
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.mem_owned
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.mem_patch
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.mem_wall
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.mesh_zero
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.move_adjoins
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.move_back
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.move_eq
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.move_mem_box
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.move_move
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.move_ne
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.move_neg_box
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.move_one
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.move_pos_box
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.near_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.near_move
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.no_separation
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.no_separation_pos
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.own_flat
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.own_prism
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.owner_exists
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.patch_bottom
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.patch_top
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.prism_corner
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.prism_flat
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.rectangleOf.fixed
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.rectangle_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.rectangle_mem
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.rising_sample
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.room_box
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.room_neg
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.room_pos
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.row_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.row_mem
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.sample_close
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.sample_lift
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.sample_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.sample_mem
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.sample_move
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.sample_one
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.sample_zero
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.selected_of_inner
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.selected_of_outer
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.slice_deriv
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.step_height
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.stop_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.stop_neg
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.stop_pos
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.sum_above
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.sum_count
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.sum_on
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.summit_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.summit_segment
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.tangent_step
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.thin_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.top_mask
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.trace_crossing
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.trace_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.transport_count
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.up_of_ne
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.wall_sub
#print axioms SquarePeg.ArcReturn.PairedDepths.Lattice.weight_prism
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.Patch.field_real
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.Patch.tip_bounds
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.TipBranch.normalized
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.TipBranch.of_range
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.TipBranch.split
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.TipBranch.transport
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.arg_split_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.arg_sub_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.axis_lift
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.cap_near
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.col_mem
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.corrected_strip
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.covers_cap
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.covers_level
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.depth_local
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.far_bound
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.field_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.field_descend
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.field_horizontal
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.field_im
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.field_im_neg
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.field_im_zero
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.field_nonzero
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.field_re
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.field_real_zero
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.field_record
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.field_vertical
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.fourth_local
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.horizontal_mem
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.inner_axis
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.inner_contact
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.lower_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.lower_im
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.lower_nonzero
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.lower_pos
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.lower_re
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.lower_record
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.make_patch
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.nearCoord_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.nearCoord_le
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.nearCoord_one
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.principal_bottom
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.principal_vertical
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.ray_avoid
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.ray_avoid_closed
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.ray_cone
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.ray_near
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.record_lower
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.record_row
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.rot_im
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.rot_re
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.rotated_horizontal
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.rotated_record
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.rotated_vertical
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.row_mem
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.select_ray
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.strict_support
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.third_local
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.tip_height
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.tip_outer_nonzero
#print axioms SquarePeg.ArcReturn.PairedDepths.Localization.vertical_mem
#print axioms SquarePeg.ArcReturn.PairedDepths.NonnegativeInner.strict_gap
#print axioms SquarePeg.ArcReturn.PairedDepths.PositiveDiagonal.geometry
#print axioms SquarePeg.ArcReturn.PairedDepths.RootLabel.approach
#print axioms SquarePeg.ArcReturn.PairedDepths.RootLabel.opposite
#print axioms SquarePeg.ArcReturn.PairedDepths.SeparatesSigns.at_root
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.Valid.u_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.action_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.action_point
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.between
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.bounds
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.critical
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.deriv
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.diff
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.failed
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.forced
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.inner
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.inner_shift
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.monotone_pair
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.outer
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.passage
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.passage_small
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.point_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.prescribed_data
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.prescribed_failed
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.prescribed_trace
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.prescribed_u
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.prescribed_valid
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.prescribed_zero
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.primitive_cap
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.rail
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.regular
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.shift_lt
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.signedCut_const
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.slopes
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.tangent
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.tapered_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.tapered_eq
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.tapered_range
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.top
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.uniform_ends
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.zero_failed
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftChart.zero_top
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.Excursion.covers
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.Excursion.dual_marks
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.Excursion.extra
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.Excursion.ne
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.Excursion.nonpos
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.Excursion.outer_arc
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.Excursion.reference_action
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.Excursion.returns
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.Excursion.side
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.InsideRun.excursion
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.InsideRun.ordered
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.InsideRun.three
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.Labelled.inside
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.at_inner
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.at_stationary
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.at_sum
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.continuous_A
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.continuous_B
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.continuous_placement
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.dichotomy
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.dual_sum
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.endpoint_arc
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.graph_action
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.label_pair
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.move_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.move_end
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.move_fixed
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.move_inner
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.move_marks
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.move_start
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.negative_order
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.nonzero
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.passage
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.placement_gap
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.placement_marks
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.positive_order
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.prior_ne
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.prior_signs
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.returning_identity
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.stationary
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.sum
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.surface_identity
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.transverse
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftLine.values
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftPassage.equal
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftPassage.gap
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftPassage.hit
#print axioms SquarePeg.ArcReturn.PairedDepths.ShiftPassage.sum
#print axioms SquarePeg.ArcReturn.PairedDepths.StationaryBounds.bounded
#print axioms SquarePeg.ArcReturn.PairedDepths.StationaryBounds.open_set
#print axioms SquarePeg.ArcReturn.PairedDepths.StationaryInterval.bounded
#print axioms SquarePeg.ArcReturn.PairedDepths.StationaryInterval.sign
#print axioms SquarePeg.ArcReturn.PairedDepths.StationaryWindow.bounds
#print axioms SquarePeg.ArcReturn.PairedDepths.StationaryWindow.continuous_clip
#print axioms SquarePeg.ArcReturn.PairedDepths.StationaryWindow.continuous_point
#print axioms SquarePeg.ArcReturn.PairedDepths.StationaryWindow.interval
#print axioms SquarePeg.ArcReturn.PairedDepths.StationaryWindow.project_bounds
#print axioms SquarePeg.ArcReturn.PairedDepths.StationaryWindow.projection
#print axioms SquarePeg.ArcReturn.PairedDepths.StationaryWindow.start
#print axioms SquarePeg.ArcReturn.PairedDepths.StationaryWindow.stationary
#print axioms SquarePeg.ArcReturn.PairedDepths.StationaryWindow.step_mem
#print axioms SquarePeg.ArcReturn.PairedDepths.StationaryWindow.stop
#print axioms SquarePeg.ArcReturn.PairedDepths.TransverseFamily.balanced
#print axioms SquarePeg.ArcReturn.PairedDepths.actionBand_closed
#print axioms SquarePeg.ArcReturn.PairedDepths.actionBand_zero
#print axioms SquarePeg.ArcReturn.PairedDepths.action_retreat_deriv
#print axioms SquarePeg.ArcReturn.PairedDepths.action_trace_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.arc_or_run
#print axioms SquarePeg.ArcReturn.PairedDepths.arm_oscillation
#print axioms SquarePeg.ArcReturn.PairedDepths.both_arms_oscillate
#print axioms SquarePeg.ArcReturn.PairedDepths.change_sum
#print axioms SquarePeg.ArcReturn.PairedDepths.chart_mono
#print axioms SquarePeg.ArcReturn.PairedDepths.clampProfile_cone
#print axioms SquarePeg.ArcReturn.PairedDepths.clampProfile_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.clampProfile_lip
#print axioms SquarePeg.ArcReturn.PairedDepths.clampProfile_rise
#print axioms SquarePeg.ArcReturn.PairedDepths.compact_connected_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.depthAction_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.depthAction_terrain
#print axioms SquarePeg.ArcReturn.PairedDepths.diagonal_endpoints
#print axioms SquarePeg.ArcReturn.PairedDepths.diagonal_order
#print axioms SquarePeg.ArcReturn.PairedDepths.diagonal_share
#print axioms SquarePeg.ArcReturn.PairedDepths.earlierResidual_add
#print axioms SquarePeg.ArcReturn.PairedDepths.earlierResidual_stationary
#print axioms SquarePeg.ArcReturn.PairedDepths.earlier_deficit
#print axioms SquarePeg.ArcReturn.PairedDepths.earlier_segments
#print axioms SquarePeg.ArcReturn.PairedDepths.earlier_segments_aux
#print axioms SquarePeg.ArcReturn.PairedDepths.earlier_stationary
#print axioms SquarePeg.ArcReturn.PairedDepths.equalTest_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.equalTest_defect_bound
#print axioms SquarePeg.ArcReturn.PairedDepths.equalTest_dot
#print axioms SquarePeg.ArcReturn.PairedDepths.equalTest_dot_factor
#print axioms SquarePeg.ArcReturn.PairedDepths.equalTest_dot_neg
#print axioms SquarePeg.ArcReturn.PairedDepths.equalTest_dot_pos
#print axioms SquarePeg.ArcReturn.PairedDepths.equalTest_iff
#print axioms SquarePeg.ArcReturn.PairedDepths.equalTest_norm
#print axioms SquarePeg.ArcReturn.PairedDepths.equalTest_perpendicular
#print axioms SquarePeg.ArcReturn.PairedDepths.equalTest_rectangle
#print axioms SquarePeg.ArcReturn.PairedDepths.equalTest_separates
#print axioms SquarePeg.ArcReturn.PairedDepths.equalTest_stationary
#print axioms SquarePeg.ArcReturn.PairedDepths.exists_shift_flow
#print axioms SquarePeg.ArcReturn.PairedDepths.exists_velocity
#print axioms SquarePeg.ArcReturn.PairedDepths.face_index
#print axioms SquarePeg.ArcReturn.PairedDepths.fiber_separator
#print axioms SquarePeg.ArcReturn.PairedDepths.first_nonnegative_after
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_action_trace
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_all_shares
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_diagonal_alternative
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_diagonal_geometry
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_failure
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_fixed_shift
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_low_point
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_outer_trace
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_outgoing
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_paired_cuts
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_share_alternative
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_shared_exits
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_shift_arc
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_shift_passage
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_smooth_top
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_stationary_interval
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_three
#print axioms SquarePeg.ArcReturn.PairedDepths.forced_top_failures
#print axioms SquarePeg.ArcReturn.PairedDepths.gap_oscillation
#print axioms SquarePeg.ArcReturn.PairedDepths.inherit_inner
#print axioms SquarePeg.ArcReturn.PairedDepths.inner_between_actions
#print axioms SquarePeg.ArcReturn.PairedDepths.inner_index
#print axioms SquarePeg.ArcReturn.PairedDepths.inner_nonzero
#print axioms SquarePeg.ArcReturn.PairedDepths.last_nonnegative_before
#print axioms SquarePeg.ArcReturn.PairedDepths.leftShare_range
#print axioms SquarePeg.ArcReturn.PairedDepths.moving_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.moving_endpoints
#print axioms SquarePeg.ArcReturn.PairedDepths.moving_sides
#print axioms SquarePeg.ArcReturn.PairedDepths.no_arm_test
#print axioms SquarePeg.ArcReturn.PairedDepths.no_height_test
#print axioms SquarePeg.ArcReturn.PairedDepths.outer_trace_limit
#print axioms SquarePeg.ArcReturn.PairedDepths.outward_deriv
#print axioms SquarePeg.ArcReturn.PairedDepths.prior_closed
#print axioms SquarePeg.ArcReturn.PairedDepths.profile_primitive
#print axioms SquarePeg.ArcReturn.PairedDepths.ratio_spread
#print axioms SquarePeg.ArcReturn.PairedDepths.root_label
#print axioms SquarePeg.ArcReturn.PairedDepths.section_continuous
#print axioms SquarePeg.ArcReturn.PairedDepths.section_finish
#print axioms SquarePeg.ArcReturn.PairedDepths.section_mem
#print axioms SquarePeg.ArcReturn.PairedDepths.section_start
#print axioms SquarePeg.ArcReturn.PairedDepths.section_sum
#print axioms SquarePeg.ArcReturn.PairedDepths.share_alternative
#print axioms SquarePeg.ArcReturn.PairedDepths.sheet_or_three_stationary
#print axioms SquarePeg.ArcReturn.PairedDepths.shift_flow_bound
#print axioms SquarePeg.ArcReturn.PairedDepths.sign_arc
#print axioms SquarePeg.ArcReturn.PairedDepths.sign_gap_between
#print axioms SquarePeg.ArcReturn.PairedDepths.signed_share_pair
#print axioms SquarePeg.ArcReturn.PairedDepths.smooth_chart_deriv
#print axioms SquarePeg.ArcReturn.PairedDepths.smooth_chart_u
#print axioms SquarePeg.ArcReturn.PairedDepths.smooth_chart_valid
#print axioms SquarePeg.ArcReturn.PairedDepths.smooth_chart_weight
#print axioms SquarePeg.ArcReturn.PairedDepths.smooth_trace
#print axioms SquarePeg.ArcReturn.PairedDepths.square_of_outer_zero
#print axioms SquarePeg.ArcReturn.PairedDepths.square_of_stationary_family
#print axioms SquarePeg.ArcReturn.PairedDepths.square_of_stationary_windows
#print axioms SquarePeg.ArcReturn.PairedDepths.square_or_index_or_oscillation
#print axioms SquarePeg.ArcReturn.PairedDepths.stationary_between_sheets
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_between
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_bounds
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_critical
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_deriv
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_diff
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_failed
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_failed_inner
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_in_band
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_inner
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_outer
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_passage
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_point_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_rail
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_regular
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_slopes
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_tangent
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_top
#print axioms SquarePeg.ArcReturn.PairedDepths.terrain_top_failures
#print axioms SquarePeg.ArcReturn.PairedDepths.three_from_outer
#print axioms SquarePeg.ArcReturn.PairedDepths.three_stationary
#print axioms SquarePeg.ArcReturn.PairedDepths.transfer_grid
#print axioms SquarePeg.ArcReturn.PairedDepths.transfer_index
#print axioms SquarePeg.ArcReturn.PairedDepths.transverse_strip
#print axioms SquarePeg.ArcReturn.PairedDepths.zero_action_trace
#print axioms SquarePeg.ArcReturn.PairedDepths.zero_outer_trace
