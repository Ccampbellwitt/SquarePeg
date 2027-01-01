import SquarePeg.CappedPair
import SquarePeg.AngularMask
import SquarePeg.AngularIndex
import SquarePeg.AngularPhysical
import SquarePeg.AngularWeighted
import SquarePeg.AllGapMarks
import SquarePeg.EndpointNeighborhood
import SquarePeg.GridRefinement
import SquarePeg.GridBoundary
import SquarePeg.EndpointPaths
import SquarePeg.DiagonalMarkerDisk
import SquarePeg.IntegerFlux
import SquarePeg.MarkerComplement
import SquarePeg.ObserverMarker
import SquarePeg.MaskedFlux
import SquarePeg.ContactTurn
import SquarePeg.ArcBalance
import SquarePeg.ChordSplit
import SquarePeg.SignedMidpoint
import SquarePeg.FoldedRays
import SquarePeg.GapSector
import SquarePeg.MovingProbes
import SquarePeg.NormalSweep
import SquarePeg.InwardPassage
import SquarePeg.RhombusSweep
import SquarePeg.CollapseJunction
import SquarePeg.SpiralClosure
import SquarePeg.SpiralCancellation
import SquarePeg.NestedTransport
import SquarePeg.MarkedHeight
import SquarePeg.SpiralSupportWall
import SquarePeg.LiftedRise
import SquarePeg.PivotPassage
import SquarePeg.AnglePassage
import SquarePeg.SidePassage
import SquarePeg.OrderedObservers
import SquarePeg.DoubleProjection
import SquarePeg.NearestWinding
import SquarePeg.TurningSectors
import SquarePeg.DiagonalFibers
import SquarePeg.FoldTransport
import SquarePeg.CommonSection
import SquarePeg.RadialReach
import SquarePeg.JordanRows
import SquarePeg.PhysicalSideIndex
import SquarePeg.OutwardRay
import SquarePeg.ReturnBand
import SquarePeg.SideBridge
import SquarePeg.JordanSide
import SquarePeg.CapSector
import SquarePeg.JordanCarrier
import SquarePeg.JointSlice
import SquarePeg.JointBoundary
import SquarePeg.PhysicalWinding
import SquarePeg.PhysicalCells
import SquarePeg.JointGrid
import SquarePeg.JointForm
import SquarePeg.FiberAngle
import SquarePeg.JointAssembly
import SquarePeg.ReturnSector
import SquarePeg.RadiusTransfer
import SquarePeg.ReversePassage
import SquarePeg.ReturnSides
import SquarePeg.ReturnIteration
import SquarePeg.ReturnChord
import SquarePeg.ReturnOrder

import SquarePeg.StripEnds
import SquarePeg.UpperCarrier
import SquarePeg.ReverseLimit

import SquarePeg.RayMarker
import SquarePeg.AngularReadout
import SquarePeg.AngularRecut
import SquarePeg.AngularFactor

import SquarePeg.RayLadder
import SquarePeg.MarkedProduct
import SquarePeg.ObliqueCut
import SquarePeg.MatchedChart
import SquarePeg.MovingMarkedCut
import SquarePeg.MatchedWeighted

import SquarePeg.LocalMiddleCharge
import SquarePeg.OutwardMarker
import SquarePeg.ActualGapChart
import SquarePeg.ProtectedObserverOrder
import SquarePeg.DiagonalAlternation
import SquarePeg.SymmetricGap
import SquarePeg.MovingArcThreshold
import SquarePeg.ThreeSupport
import SquarePeg.SupportShear
import SquarePeg.BrokenChord
import SquarePeg.AspectTransfer

import SquarePeg.PolarRecut

import SquarePeg.SelectedJump
import SquarePeg.ProbeEnd
import SquarePeg.ProbePassage
import SquarePeg.ProbePolygon
import SquarePeg.ProbeSeed
import SquarePeg.FiniteArm
import SquarePeg.ProbeCut
import SquarePeg.FiniteDeletion
import SquarePeg.InflatedRadii
import SquarePeg.CenterRays
import SquarePeg.CenterPhase
import SquarePeg.MedialContact
import SquarePeg.MedialBranch
import SquarePeg.MedialFan
import SquarePeg.WeightedExcursion
import SquarePeg.AcutePin
import SquarePeg.AcuteSweep
import SquarePeg.ChordSweep
import SquarePeg.AcuteArm
import SquarePeg.PinExcision
import SquarePeg.PinSphere
import SquarePeg.PinLimit
import SquarePeg.CommonTangent
import SquarePeg.TwoPoles
import SquarePeg.RadialPair

import SquarePeg.BisectorFiber

import SquarePeg.SupportIncidence

import SquarePeg.MarkerSideBridge

import SquarePeg.SideAspectTransfer

import SquarePeg.UnmarkedAspect

import SquarePeg.RectangleDiagonal
import SquarePeg.SupportLabel
import SquarePeg.AcuteLabel
import SquarePeg.ExceptionalUnitWinding

open SquarePeg
#print axioms ContactTurn.continuous_err
#print axioms ContactTurn.err_rot
#print axioms ContactTurn.err_ne
#print axioms ContactTurn.field
#print axioms ContactTurn.compact_targets
#print axioms ContactTurn.at_level
#print axioms ContactTurn.fixed_side
#print axioms ContactTurn.square_or_passage
#print axioms ContactTurn.errors
#print axioms ContactTurn.raw_ne
#print axioms ContactTurn.continuous_arc
#print axioms ContactTurn.arc_unit
#print axioms ContactTurn.on_arc
#print axioms ContactTurn.law_iff
#print axioms ContactTurn.detour
#print axioms ContactTurn.square_or_detour
#print axioms ContactTurn.square_or_turns
#print axioms ContactTurn.sight
#print axioms ContactTurn.sample_errors
#print axioms ContactTurn.sample_inverse
#print axioms ContactTurn.requested_phase
#print axioms ContactTurn.inside_turns
#print axioms ContactTurn.square_or_both_passages

#print axioms OrderedDeformation.contract_along
#print axioms ArcBalance.nested_order
#print axioms ArcBalance.protected_order
#print axioms ArcBalance.motion
#print axioms ArcBalance.must_hit
#print axioms ArcBalance.response
#print axioms ArcBalance.factor
#print axioms ArcBalance.bearing_product
#print axioms ArcBalance.direction
#print axioms ArcBalance.arms_eq
#print axioms ArcBalance.blends
#print axioms ArcBalance.square_or_simultaneous
#print axioms ArcBalance.diagonal_match
#print axioms ArcBalance.diagonals_zero
#print axioms ArcBalance.midpoint_finish
#print axioms ArcBalance.sweep_of_answers
#print axioms ArcBalance.square_or_sweep
#print axioms ArcBalance.example_identities
#print axioms ArcBalance.example_separation

#print axioms PhysicalLevel.side_path_half
#print axioms ContactTurn.fixed_side_half
#print axioms ContactTurn.square_or_short_turns
#print axioms ChordSplit.dominant
#print axioms ChordSplit.scaled
#print axioms ChordSplit.equal_height
#print axioms ChordSplit.relative_pairs
#print axioms ChordSplit.continuous_phase
#print axioms ChordSplit.square_or_pairs
#print axioms ChordSplit.opposite
#print axioms ChordSplit.exact_average
#print axioms ChordSplit.same_vector
#print axioms ChordSplit.short_splice
#print axioms ChordSplit.split_ratio
#print axioms ChordSplit.ratio_bracket
#print axioms ChordSplit.shared_base
#print axioms ChordSplit.square_or_bracket
#print axioms ChordSplit.difference
#print axioms ChordSplit.component_formula
#print axioms ChordSplit.one_bisection
#print axioms ChordSplit.both_bisections

#print axioms SignedMidpoint.projections
#print axioms SignedMidpoint.side_identity
#print axioms SignedMidpoint.sign_by_edges
#print axioms SignedMidpoint.axis_ne
#print axioms SignedMidpoint.square_at_zero
#print axioms SignedMidpoint.signed_continuous
#print axioms SignedMidpoint.exact_crossing
#print axioms SignedMidpoint.monotone_obstruction
#print axioms SignedMidpoint.circle_zero
#print axioms SignedMidpoint.closed_kites
#print axioms SignedMidpoint.select_crossing
#print axioms SignedMidpoint.protected_crossing
#print axioms SignedMidpoint.shell_estimates
#print axioms SignedMidpoint.shell_bound
#print axioms SignedMidpoint.no_shell_face
#print axioms SignedMidpoint.no_two_ray_tip
#print axioms SignedMidpoint.acute_view

#print axioms FoldedRays.chord_sums
#print axioms FoldedRays.sight
#print axioms FoldedRays.ray_distance
#print axioms FoldedRays.depth_bound
#print axioms FoldedRays.det_budget
#print axioms FoldedRays.determinants
#print axioms FoldedRays.center_bounds
#print axioms FoldedRays.inward_gap
#print axioms FoldedRays.first_exit
#print axioms FoldedRays.center_clearance
#print axioms FoldedRays.inverse_increment
#print axioms FoldedRays.cone_gain
#print axioms FoldedRays.motion_zero
#print axioms FoldedRays.common_start
#print axioms FoldedRays.adjusted_motion
#print axioms FoldedRays.corrected_nonzero
#print axioms FoldedRays.sweep_projections
#print axioms FoldedRays.sweep_sight
#print axioms FoldedRays.past_axis
#print axioms FoldedRays.sector_collision

#print axioms GapSector.second_continuous
#print axioms GapSector.coordinates
#print axioms GapSector.ordered
#print axioms GapSector.projections
#print axioms GapSector.sector
#print axioms GapSector.only_collision
#print axioms GapSector.signs_of_requests
#print axioms GapSector.same_family
#print axioms GapSector.expansion
#print axioms GapSector.point_formula
#print axioms GapSector.polar_identity
#print axioms GapSector.product_bound
#print axioms GapSector.far_radius
#print axioms GapSector.angle_bounds
#print axioms GapSector.pair_obstruction
#print axioms GapSector.polar_product
#print axioms GapSector.sharp_far
#print axioms GapSector.narrow_cone
#print axioms GapSector.flux_switch
#print axioms GapSector.flux_decay
#print axioms GapSector.recover_pair
#print axioms GapSector.polar_square
#print axioms GapSector.cutoff_side
#print axioms GapSector.excess_law
#print axioms GapSector.equal_excess
#print axioms GapSector.strict_excess

#print axioms MovingProbes.moving_target
#print axioms MovingProbes.phase_component
#print axioms MovingProbes.concentration
#print axioms MovingProbes.tracking
#print axioms MovingProbes.arm_bounds
#print axioms MovingProbes.corner_products
#print axioms MovingProbes.acute_band
#print axioms MovingProbes.transfer
#print axioms MovingProbes.power_balance
#print axioms MovingProbes.excess_bound
#print axioms MovingProbes.central_angle
#print axioms MovingProbes.angle_products
#print axioms MovingProbes.longer
#print axioms MovingProbes.depth_margin
#print axioms MovingProbes.overhang
#print axioms MovingProbes.restored_corner
#print axioms MovingProbes.oblique
#print axioms MovingProbes.strip_impossible
#print axioms MovingProbes.true_triangle
#print axioms MovingProbes.radial_segment
#print axioms MovingProbes.diagonal_disk
#print axioms MovingProbes.interior_mark
#print axioms MovingProbes.side_formula
#print axioms MovingProbes.side_lower
#print axioms MovingProbes.upper_radius
#print axioms MovingProbes.attached
#print axioms MovingProbes.box_transfer
#print axioms MovingProbes.rectangle_diagonals
#print axioms MovingProbes.rectangle_defect
#print axioms MovingProbes.central_overhang
#print axioms MovingProbes.half_turn_leg
#print axioms MovingProbes.uniform_base
#print axioms MovingProbes.trapezoid_diagonals
#print axioms MovingProbes.trapezoid_products
#print axioms MovingProbes.common_zero
#print axioms MovingProbes.protected_box

#print axioms NormalSweep.midpoint
#print axioms NormalSweep.opposite_side
#print axioms NormalSweep.diagonal_factor
#print axioms NormalSweep.orthogonal
#print axioms NormalSweep.lengths
#print axioms NormalSweep.equal_iff
#print axioms NormalSweep.midpoint_iff
#print axioms NormalSweep.joint_iff
#print axioms NormalSweep.square_frame
#print axioms NormalSweep.axis_frame
#print axioms NormalSweep.short_base
#print axioms NormalSweep.radius
#print axioms NormalSweep.left_end
#print axioms NormalSweep.right_end
#print axioms NormalSweep.leg_clearance
#print axioms NormalSweep.legs
#print axioms NormalSweep.axis_clearance
#print axioms NormalSweep.hub_coordinates
#print axioms NormalSweep.shear_identity
#print axioms NormalSweep.reciprocal
#print axioms NormalSweep.leg_product
#print axioms NormalSweep.passage
#print axioms NormalSweep.side_ratio
#print axioms NormalSweep.diagonal_turn
#print axioms NormalSweep.common_midpoint
#print axioms NormalSweep.signed_slice
#print axioms NormalSweep.signed_square
#print axioms NormalSweep.collision
#print axioms NormalSweep.end_swap
#print axioms NormalSweep.side_squares
#print axioms NormalSweep.band_clearance
#print axioms NormalSweep.signed_gap
#print axioms NormalSweep.kite
#print axioms NormalSweep.fixed_excess_zero
#print axioms NormalSweep.sector_bound
#print axioms NormalSweep.ray_sector
#print axioms NormalSweep.ray_errors

#print axioms InwardPassage.ratio
#print axioms InwardPassage.perp
#print axioms InwardPassage.equal_test
#print axioms InwardPassage.solve
#print axioms InwardPassage.recovered
#print axioms InwardPassage.clearance
#print axioms InwardPassage.no_adjacent
#print axioms InwardPassage.real_floor
#print axioms InwardPassage.centered_rhombus
#print axioms InwardPassage.real_center
#print axioms InwardPassage.apex_offsets
#print axioms InwardPassage.sight_products
#print axioms InwardPassage.sight_bounds
#print axioms InwardPassage.sight_end
#print axioms InwardPassage.reflected
#print axioms InwardPassage.diagonal_coordinates
#print axioms InwardPassage.gaps
#print axioms InwardPassage.mean_bound
#print axioms InwardPassage.all_gaps
#print axioms InwardPassage.windows
#print axioms InwardPassage.comparison
#print axioms InwardPassage.exact_center
#print axioms InwardPassage.square_at_crossing
#print axioms InwardPassage.square_on_family
#print axioms InwardPassage.physical_window
#print axioms InwardPassage.center_coordinates
#print axioms InwardPassage.physical_size

#print axioms RhombusSweep.coordinates
#print axioms RhombusSweep.cross_heights
#print axioms RhombusSweep.horizontal_gaps
#print axioms RhombusSweep.vertical_band
#print axioms RhombusSweep.one_pair
#print axioms RhombusSweep.homotopy_gap
#print axioms RhombusSweep.ratio_bounds
#print axioms RhombusSweep.transverse
#print axioms RhombusSweep.span
#print axioms RhombusSweep.width_floor
#print axioms RhombusSweep.shape_equation
#print axioms RhombusSweep.flat_sign
#print axioms RhombusSweep.flat_model
#print axioms RhombusSweep.flat_uniqueness
#print axioms RhombusSweep.diagonal_ratio
#print axioms RhombusSweep.strict_imbalance
#print axioms RhombusSweep.rhombus_sides
#print axioms RhombusSweep.diagonal_identity
#print axioms RhombusSweep.positive_diagonals
#print axioms RhombusSweep.protected_ratio
#print axioms RhombusSweep.square_length
#print axioms RhombusSweep.square_at_ratio_one
#print axioms RhombusSweep.connected_square

#print axioms CollapseJunction.reverse_base
#print axioms CollapseJunction.reverse_errors
#print axioms CollapseJunction.reverse_gap
#print axioms CollapseJunction.reverse_twice
#print axioms CollapseJunction.compose_centers
#print axioms CollapseJunction.sector_swap
#print axioms CollapseJunction.centers
#print axioms CollapseJunction.four_sides
#print axioms CollapseJunction.vectors
#print axioms CollapseJunction.normalized_gap
#print axioms CollapseJunction.signed_gap
#print axioms CollapseJunction.imaginary_unit
#print axioms CollapseJunction.square_here
#print axioms CollapseJunction.no_bridge
#print axioms CollapseJunction.rescale
#print axioms CollapseJunction.matched_scale
#print axioms CollapseJunction.spiral_floors
#print axioms CollapseJunction.spiral_gap
#print axioms CollapseJunction.monotone_exclusion
#print axioms CollapseJunction.parity_transfer
#print axioms CollapseJunction.unmatched
#print axioms CollapseJunction.clear_contact
#print axioms CollapseJunction.acute_observers
#print axioms CollapseJunction.chord_clearance
#print axioms CollapseJunction.paired_reach
#print axioms CollapseJunction.disk_mouth
#print axioms CollapseJunction.two_circle_hits

#print axioms SpiralClosure.turn
#print axioms SpiralClosure.midpoint
#print axioms SpiralClosure.diagonal
#print axioms SpiralClosure.ratio
#print axioms SpiralClosure.perpendicular
#print axioms SpiralClosure.leg
#print axioms SpiralClosure.other_leg
#print axioms SpiralClosure.leg_floor
#print axioms SpiralClosure.six_bounds
#print axioms SpiralClosure.square
#print axioms SpiralClosure.spans
#print axioms SpiralClosure.band
#print axioms SpiralClosure.counted_square
#print axioms SpiralClosure.force_compensation
#print axioms SpiralClosure.sign_sectors
#print axioms SpiralClosure.mixture
#print axioms SpiralClosure.outside_turning
#print axioms SpiralClosure.bisector_dist
#print axioms SpiralClosure.inside_turning
#print axioms SpiralClosure.root_two
#print axioms SpiralClosure.stop_radius
#print axioms SpiralClosure.ray_floor
#print axioms SpiralClosure.branch_floor
#print axioms SpiralClosure.completion

#print axioms SpiralCancellation.transport
#print axioms SpiralCancellation.double_sweep
#print axioms SpiralCancellation.observer_turns
#print axioms SpiralCancellation.first_barrier
#print axioms SpiralCancellation.second_barrier
#print axioms SpiralCancellation.acute_ratio
#print axioms SpiralCancellation.blocks
#print axioms SpiralCancellation.joints
#print axioms SpiralCancellation.passage_scale
#print axioms SpiralCancellation.opposite_charges

#print axioms NestedTransport.same_first
#print axioms NestedTransport.same_second
#print axioms NestedTransport.strict_order
#print axioms NestedTransport.same_side
#print axioms NestedTransport.pivot_exit
#print axioms NestedTransport.pivot_geometry
#print axioms NestedTransport.lifted_rise
#print axioms NestedTransport.radial_return
#print axioms NestedTransport.turning_obstruction
#print axioms NestedTransport.cap_floor
#print axioms MarkedHeight.same_degree_at_equality
#print axioms MarkedHeight.rotated_chords
#print axioms MarkedHeight.seed_sheet
#print axioms MarkedHeight.outer_derivative
#print axioms MarkedHeight.outer_order
#print axioms MarkedHeight.inner_crossing
#print axioms MarkedHeight.comparison_barrier
#print axioms MarkedHeight.strip_bounds
#print axioms MarkedHeight.height_square
#print axioms MarkedHeight.marked_transfer
#print axioms MarkedHeight.height_range
#print axioms MarkedHeight.family_square
#print axioms MarkedHeight.middle_cap_square
#print axioms SpiralSupportWall.upper_support
#print axioms SpiralSupportWall.lower_support
#print axioms SpiralSupportWall.paired_support
#print axioms SpiralSupportWall.lower_side
#print axioms SpiralSupportWall.radial_faces
#print axioms SpiralSupportWall.partner_square
#print axioms SpiralSupportWall.transport_hit
#print axioms SpiralSupportWall.projection_deriv
#print axioms SpiralSupportWall.projection_le
#print axioms SpiralSupportWall.tilted_bound
#print axioms SpiralSupportWall.linear_identity
#print axioms SpiralSupportWall.decay_obstruction
#print axioms SpiralSupportWall.aligned_loss
#print axioms SpiralSupportWall.tail_bound
#print axioms SpiralSupportWall.noise_secant
#print axioms SpiralSupportWall.opposite_radii
#print axioms SpiralSupportWall.farthest_rise
#print axioms SpiralSupportWall.rise_sector
#print axioms SpiralSupportWall.rise_angle
#print axioms SpiralSupportWall.aligned_unit
#print axioms SpiralSupportWall.quarter_squeeze
#print axioms LiftedRise.K_pos
#print axioms LiftedRise.K_sq
#print axioms LiftedRise.common_lift
#print axioms LiftedRise.lift_drop
#print axioms LiftedRise.minimum_exit
#print axioms LiftedRise.no_collision
#print axioms LiftedRise.predicted
#print axioms LiftedRise.negative_quarter
#print axioms LiftedRise.face_norms
#print axioms LiftedRise.small_face
#print axioms LiftedRise.large_face
#print axioms LiftedRise.rise_either_arc
#print axioms LiftedRise.pivot_exit
#print axioms LiftedRise.forced_rise
#print axioms LiftedRise.positive_quarter
#print axioms LiftedRise.quarter_excess
#print axioms LiftedRise.quarter_deficit
#print axioms LiftedRise.level_before_cut
#print axioms LiftedRise.two_levels
#print axioms LiftedRise.perpendicular_rise
#print axioms LiftedRise.rise_step
#print axioms LiftedRise.high_start
#print axioms PivotPassage.resolve
#print axioms PivotPassage.anchor_face
#print axioms PivotPassage.other_face
#print axioms PivotPassage.norm_pos_ray
#print axioms PivotPassage.norm_neg_ray
#print axioms PivotPassage.anchor_radii
#print axioms PivotPassage.other_radii
#print axioms PivotPassage.lifted_indices
#print axioms PivotPassage.opposite_index
#print axioms PivotPassage.radial_excess
#print axioms PivotPassage.band_exclusion
#print axioms PivotPassage.radius_pair
#print axioms PivotPassage.pivot_norms
#print axioms PivotPassage.pivot_stays_inside
#print axioms PivotPassage.side_floor
#print axioms PivotPassage.component_floor
#print axioms PivotPassage.lifted_endpoint
#print axioms PivotPassage.positive_hit
#print axioms PivotPassage.second_pivot
#print axioms PivotPassage.component_balance
#print axioms PivotPassage.positive_component
#print axioms PivotPassage.pair_reconnect

#print axioms AnglePassage.positive_local
#print axioms AnglePassage.meets
#print axioms AnglePassage.finite_charge
#print axioms AnglePassage.forbidden_phase
#print axioms AnglePassage.lost_mark
#print axioms AnglePassage.collapsed_limit
#print axioms AnglePassage.negative_frame
#print axioms AnglePassage.angle_margin
#print axioms AnglePassage.separated_ray
#print axioms AnglePassage.radius_margin
#print axioms AnglePassage.observer_margin
#print axioms AnglePassage.ray_nonneg
#print axioms AnglePassage.b_index
#print axioms AnglePassage.c_index
#print axioms AnglePassage.no_exit
#print axioms AnglePassage.side_and_diagonals
#print axioms AnglePassage.extend_ray
#print axioms AnglePassage.observer_bound
#print axioms AnglePassage.positive_contact

#print axioms SidePassage.active_closed
#print axioms SidePassage.active_piece
#print axioms SidePassage.lift_positive
#print axioms SidePassage.common_seed
#print axioms SidePassage.observer_turns
#print axioms SidePassage.paired_cuts
#print axioms SidePassage.slit_exclusion
#print axioms SidePassage.side_alternative
#print axioms SidePassage.graph_heights
#print axioms SidePassage.no_double_predecessors
#print axioms SidePassage.shear_slopes
#print axioms SidePassage.barrier_dot

#print axioms OrderedObservers.involution
#print axioms OrderedObservers.run_append
#print axioms OrderedObservers.cancel_pair
#print axioms OrderedObservers.odd_action
#print axioms OrderedObservers.model_lengths
#print axioms OrderedObservers.block_action
#print axioms OrderedObservers.word_action
#print axioms OrderedObservers.no_fixed_point
#print axioms OrderedObservers.rotate_fixed
#print axioms OrderedObservers.ordered_transport
#print axioms OrderedObservers.remove_small
#print axioms OrderedObservers.second_heights
#print axioms OrderedObservers.second_turn
#print axioms OrderedObservers.phase_separation
#print axioms OrderedObservers.positive_piece
#print axioms OrderedObservers.positive_transport
#print axioms OrderedObservers.common_positive_seed

#print axioms DoubleProjection.prefix_identity
#print axioms DoubleProjection.local_charge
#print axioms DoubleProjection.flux_identity
#print axioms DoubleProjection.squares_nonneg
#print axioms DoubleProjection.vanishing
#print axioms DoubleProjection.original_component
#print axioms DoubleProjection.side_collision
#print axioms DoubleProjection.strict_quadrant
#print axioms DoubleProjection.no_first_hit_descent

#print axioms NearestWinding.pairing_mix
#print axioms NearestWinding.radius_chord
#print axioms NearestWinding.move_center
#print axioms NearestWinding.slit_change
#print axioms NearestWinding.chord_must_hit
#print axioms NearestWinding.middle_off_cut
#print axioms NearestWinding.angle_gap
#print axioms NearestWinding.predicted_gap
#print axioms NearestWinding.height_exists
#print axioms NearestWinding.Height.integer
#print axioms NearestWinding.Height.constant
#print axioms NearestWinding.probe_weight
#print axioms NearestWinding.weighted_annulus
#print axioms NearestWinding.row_increment
#print axioms TurningSectors.cylinder
#print axioms TurningSectors.degree_eq
#print axioms TurningSectors.degree_constant
#print axioms TurningSectors.fiber_degree
#print axioms TurningSectors.marked_degree
#print axioms TurningSectors.closed_row
#print axioms TurningSectors.probe_conservation
#print axioms TurningSectors.acute_penetration
#print axioms TurningSectors.right_penetration
#print axioms TurningSectors.radial_clearance
#print axioms TurningSectors.move_cutoff
#print axioms TurningSectors.row_balance
#print axioms TurningSectors.axis_detour
#print axioms TurningSectors.away_ray
#print axioms TurningSectors.axis_square
#print axioms DiagonalFibers.include_cont
#print axioms DiagonalFibers.mass_eq
#print axioms DiagonalFibers.mass_add
#print axioms DiagonalFibers.transport
#print axioms DiagonalFibers.connected_lift
#print axioms DiagonalFibers.second_mark
#print axioms DiagonalFibers.choose_turn
#print axioms DiagonalFibers.diagonal_readings
#print axioms DiagonalFibers.squeeze
#print axioms DiagonalFibers.midpoint_bound
#print axioms DiagonalFibers.opposite_turns
#print axioms DiagonalFibers.later_choice
#print axioms DiagonalFibers.earlier_choice
#print axioms DiagonalFibers.forbidden_order
#print axioms DiagonalFibers.no_repeated_step
#print axioms DiagonalFibers.later_diagonal
#print axioms FoldTransport.same_triangle
#print axioms FoldTransport.box_swap
#print axioms FoldTransport.box_zero
#print axioms FoldTransport.Chain.telescope
#print axioms FoldTransport.Chain.expand
#print axioms FoldTransport.Chain.reciprocity
#print axioms FoldTransport.Cut.segment
#print axioms FoldTransport.Cut.section_sum
#print axioms FoldTransport.Cut.rotate_row
#print axioms FoldTransport.compare_rows
#print axioms FoldTransport.marked_compare
#print axioms FoldTransport.SectionData.grid
#print axioms FoldTransport.SectionData.partition_exists
#print axioms FoldTransport.SectionData.Partition.total
#print axioms FoldTransport.SectionData.Partition.matched
#print axioms FoldTransport.SectionData.common_section
#print axioms RadialReach.norm_sq_strict
#print axioms RadialReach.avoids_C
#print axioms RadialReach.strict_reach
#print axioms RadialReach.norm_sq_reach
#print axioms RadialReach.no_outer_P
#print axioms RadialReach.ray_lift
#print axioms FoldTransport.SectionData.geometric_compare
#print axioms JordanRows.shift
#print axioms JordanRows.total
#print axioms JordanRows.reading
#print axioms JordanRows.mapped_around
#print axioms JordanRows.mapped_reading
#print axioms JordanRows.miss
#print axioms JordanRows.Collar.bc
#print axioms JordanRows.Collar.ac
#print axioms JordanRows.Collar.ckd
#print axioms JordanRows.Collar.cks
#print axioms JordanRows.Collar.WeightData.diagonal_inside
#print axioms JordanRows.Collar.WeightData.lateral_inside
#print axioms JordanRows.Collar.WeightData.agreement
#print axioms JordanRows.Collar.WeightData.jordan_rows
#print axioms JordanRows.Collar.key_pair
#print axioms JordanRows.Collar.gap_cont
#print axioms JordanRows.Collar.X_diag
#print axioms JordanRows.Collar.marker_cont
#print axioms JordanRows.Collar.jordan_marked_compare
#print axioms PhysicalSideIndex.Label.read_on
#print axioms PhysicalSideIndex.Label.trace_cont
#print axioms PhysicalSideIndex.Label.index_eq_row
#print axioms PhysicalSideIndex.Label.index_recut
#print axioms PhysicalSideIndex.Label.index_congr
#print axioms PhysicalSideIndex.Label.index_add
#print axioms PhysicalSideIndex.Label.index_zero
#print axioms PhysicalSideIndex.Label.marked_congr
#print axioms OutwardRay.left_of_support
#print axioms OutwardRay.angle_exp
#print axioms OutwardRay.angle_continuous
#print axioms OutwardRay.angle_signs
#print axioms OutwardRay.semicircle_bounds
#print axioms OutwardRay.ray_at_angle
#print axioms OutwardRay.outward_ray
#print axioms OutwardRay.marked_ray
#print axioms OutwardRay.cap_width
#print axioms OutwardRay.contact_gain
#print axioms ReturnBand.moving_level
#print axioms ReturnBand.full_band
#print axioms ReturnBand.width
#print axioms ReturnBand.detour
#print axioms SideBridge.same_mass
#print axioms SideBridge.compare_initial
#print axioms ReturnBand.across_observers
#print axioms ReturnBand.observer_rectangle
#print axioms JordanSide.prior_rim
#print axioms JordanSide.rim_pos
#print axioms JordanSide.rim_floor
#print axioms JordanSide.H_cont
#print axioms JordanSide.inner_walls
#print axioms JordanSide.inner_rim
#print axioms JordanSide.rim_marker
#print axioms JordanSide.physical_compare
#print axioms CapSector.bounds
#print axioms CapSector.sector
#print axioms JordanCarrier.Data.cleared
#print axioms JordanCarrier.Data.compare
#print axioms JordanCarrier.Data.value
#print axioms JordanCarrier.Data.physical_closed
#print axioms JordanCarrier.Data.section_closed
#print axioms JordanCarrier.Data.physical_hit
#print axioms JordanCarrier.Data.vanish
#print axioms JordanCarrier.Data.same_component
#print axioms JordanCarrier.point_eq
#print axioms JordanCarrier.point_cont
#print axioms JordanCarrier.rawInner_cont
#print axioms JordanCarrier.rawOuter_cont
#print axioms JordanCarrier.local_cluster
#print axioms JointSlice.fine
#print axioms JointSlice.sign_near
#print axioms JointSlice.germ
#print axioms JointSlice.adjusted_near
#print axioms JointSlice.edge_radius
#print axioms JointSlice.column_near
#print axioms JointBoundary.embed_cont
#print axioms JointBoundary.embed_inj
#print axioms JointBoundary.exists_gate
#print axioms JointBoundary.gate_column
#print axioms PhysicalWinding.edge_change
#print axioms PhysicalWinding.safe_edge
#print axioms PhysicalWinding.exists_gate
#print axioms PhysicalWinding.Gate.continuous
#print axioms PhysicalWinding.Gate.joint_zero
#print axioms PhysicalWinding.Gate.circulation_eq
#print axioms PhysicalWinding.index_scale
#print axioms PhysicalWinding.Gate.singleton
#print axioms PhysicalWinding.part_sum
#print axioms PhysicalWinding.weighted_winding
#print axioms PhysicalCells.continuous_raw
#print axioms PhysicalCells.local_cells
#print axioms PhysicalCells.unchanged
#print axioms PhysicalCells.gated_cells
#print axioms PhysicalCells.gated_total
#print axioms PhysicalCells.physical_cells
#print axioms JointGrid.unique
#print axioms JointGrid.product
#print axioms JointGrid.continuous_det
#print axioms JointGrid.selector_exists
#print axioms JointGrid.jordan_degree
#print axioms JointGrid.both_rows
#print axioms JointGrid.supported_iff
#print axioms JointGrid.prescribed
#print axioms JointForm.entry_eq
#print axioms JointForm.total_eq
#print axioms FiberAngle.signal_cont
#print axioms FiberAngle.signal_ne_zero
#print axioms FiberAngle.signal_change
#print axioms FiberAngle.endpoint
#print axioms FiberAngle.family
#print axioms JointAssembly.weights
#print axioms JointAssembly.total_weight
#print axioms ReturnSector.corner
#print axioms ReturnSector.outward
#print axioms ReturnSector.incompatible
#print axioms ReturnSector.radial_gap
#print axioms ReturnSector.moving_dot
#print axioms ReturnSector.transverse
#print axioms ReturnSector.strong_transverse
#print axioms JointAssembly.marker_ends
#print axioms JointAssembly.physical_lift
#print axioms JointAssembly.cofinal_cluster
#print axioms ReturnSector.outgoing_gap
#print axioms ReturnSector.incoming_gap
#print axioms ReturnSector.chord_excess
#print axioms ReturnSector.observer_contact
#print axioms ReturnSector.observer_residual
#print axioms ReturnSector.quarter_contact
#print axioms DoubleProjection.exterior_difference
#print axioms DoubleProjection.exterior_readings
#print axioms DoubleProjection.exterior_earlier
#print axioms DoubleProjection.exterior_clearance
#print axioms DoubleProjection.exterior_depth
#print axioms DoubleProjection.probe_opposite
#print axioms DoubleProjection.common_base_error
#print axioms DoubleProjection.common_base_contact
#print axioms RadiusTransfer.incompatible_increments
#print axioms RadiusTransfer.localize
#print axioms RadiusTransfer.transfer
#print axioms RadiusTransfer.corner
#print axioms ReversePassage.middle_index
#print axioms ReversePassage.selected_crossing
#print axioms ReversePassage.outside_crossing
#print axioms ReversePassage.third_visit
#print axioms ReversePassage.reverse_turns
#print axioms ReversePassage.later_turns
#print axioms ReversePassage.threshold_jump
#print axioms ReversePassage.calibrated_crossing
#print axioms ReturnSides.level_identity
#print axioms ReturnSides.alternating
#print axioms ReturnSides.alternating_of_switch
#print axioms ReturnSides.alternating_unordered
#print axioms ReturnSides.stripMap_injective
#print axioms ReturnSides.strip_alternating
#print axioms ReturnSides.complementary_side
#print axioms ReturnSides.smaller_gap
#print axioms ReturnSides.common_gap
#print axioms ReturnSides.contact
#print axioms ReturnIteration.separator
#print axioms ReturnIteration.advance
#print axioms ReturnIteration.wide_member
#print axioms ReturnIteration.compose_reset
#print axioms ReturnIteration.no_iteration
#print axioms ReturnChord.beyond_apex
#print axioms ReturnChord.chord_observer_width
#print axioms ReturnChord.marked_angles
#print axioms ReturnOrder.bounded_descent
#print axioms ReturnOrder.carrier_after
#print axioms ReturnOrder.transfer_after
#print axioms ReturnOrder.strict_upper
#print axioms ReturnOrder.reverse_apex
#print axioms ReturnOrder.auxiliary_after
#print axioms ReturnOrder.auxiliary_gap

#print axioms SquarePeg.ObserverMarker.positive_balance
#print axioms SquarePeg.ObserverMarker.reverse_balance
#print axioms SquarePeg.ObserverMarker.nonzero_marker
#print axioms SquarePeg.ObserverMarker.level_interior
#print axioms SquarePeg.ObserverMarker.three_arc_level

#print axioms SquarePeg.Grid.masked_flux_weighted
#print axioms SquarePeg.Grid.selected_masked_cube_flux

#print axioms SquarePeg.Grid.exists_layer_mask
#print axioms SquarePeg.Grid.exists_finite_masks
#print axioms SquarePeg.Grid.integer_flux_transport
#print axioms SquarePeg.Grid.masked_end_zero
#print axioms SquarePeg.Grid.integer_flux_zero_end
#print axioms SquarePeg.MarkerComplement.offset_contact
#print axioms SquarePeg.MarkerComplement.complementary_square

#print axioms SquarePeg.Grid.range_summation_by_parts
#print axioms SquarePeg.Grid.weighted_face_boundary
#print axioms SquarePeg.BoxWinding.local_path_delta
#print axioms SquarePeg.BoxWinding.compact_path_delta
#print axioms SquarePeg.DiagonalMarkerDisk.polygon_bound
#print axioms SquarePeg.DiagonalMarkerDisk.squared_radius_bound
#print axioms SquarePeg.DiagonalMarkerDisk.uniform_squared_radius

#print axioms SquarePeg.AllGapMarks.gap_bound
#print axioms SquarePeg.AllGapMarks.gap_tendsto_zero
#print axioms SquarePeg.AllGapMarks.no_alternate_gap
#print axioms SquarePeg.BoxWinding.uniform_endpoint_neighborhood
#print axioms SquarePeg.BoxWinding.uniform_surviving_path
#print axioms SquarePeg.BoxWinding.uniform_subface_mask
#print axioms SquarePeg.BoxWinding.uniform_grid_surviving_paths
#print axioms SquarePeg.Grid.sliceFlux_refinement
#print axioms SquarePeg.Grid.sliceFlux_stable
#print axioms SquarePeg.Grid.sliceFlux_boundary


#print axioms StripEnds.approaches_of_mem
#print axioms StripEnds.Approaches.subset_closure
#print axioms StripEnds.link_near
#print axioms StripEnds.close_in_order
#print axioms StripEnds.bend_injective
#print axioms StripEnds.bend_zero
#print axioms StripEnds.bend_one
#print axioms StripEnds.no_alternation
#print axioms UpperCarrier.Attached.low
#print axioms UpperCarrier.Attached.high
#print axioms UpperCarrier.Attached.off
#print axioms UpperCarrier.right_of_start
#print axioms UpperCarrier.lower_left_forbidden
#print axioms UpperCarrier.lower_right_clear
#print axioms UpperCarrier.upper_right_forbidden
#print axioms UpperCarrier.first_apex
#print axioms UpperCarrier.match_last
#print axioms UpperCarrier.strict_barrier
#print axioms UpperCarrier.to_right_side
#print axioms UpperCarrier.to_left_side
#print axioms UpperCarrier.reverse_bound
#print axioms UpperCarrier.disk_turn
#print axioms UpperCarrier.incoming_impossible
#print axioms UpperCarrier.lower_impossible
#print axioms UpperCarrier.no_upper
#print axioms UpperCarrier.upper_clearance

#print axioms SquarePeg.CappedPair.low_equal
#print axioms SquarePeg.CappedPair.equal_or_above
#print axioms SquarePeg.CappedPair.comparable
#print axioms SquarePeg.AngularIndex.weightedSlice_congr
#print axioms SquarePeg.AngularIndex.localFlux_congr
#print axioms SquarePeg.AngularIndex.localFlux_zero
#print axioms SquarePeg.AngularIndex.localFlux_add
#print axioms SquarePeg.AngularIndex.localFlux_germ_congr
#print axioms SquarePeg.AngularIndex.exists_mask
#print axioms SquarePeg.AngularIndex.mask_stable
#print axioms SquarePeg.AngularIndex.index_holds_for
#print axioms SquarePeg.AngularIndex.index_empty
#print axioms SquarePeg.AngularIndex.index_union
#print axioms SquarePeg.AngularIndex.index_germ_congr
#print axioms SquarePeg.AngularIndex.index_all_circulation
#print axioms SquarePeg.AngularIndex.physicalLayer_index
#print axioms SquarePeg.AngularIndex.Multiplicity.exists_support
#print axioms SquarePeg.AngularIndex.Multiplicity.finiteIndex_congr
#print axioms SquarePeg.AngularIndex.Multiplicity.index_read
#print axioms SquarePeg.AngularIndex.MovingMultiplicity.index_transport

#print axioms SquarePeg.RayMarker.positive_ray
#print axioms SquarePeg.RayMarker.reverse_ray
#print axioms SquarePeg.RayMarker.positive_odd
#print axioms SquarePeg.RayMarker.reverse_negative_odd
#print axioms SquarePeg.RayMarker.reverse_positive_zero
#print axioms SquarePeg.RayMarker.kite_charge
#print axioms SquarePeg.AngularIndex.index_boundary
#print axioms SquarePeg.AngularIndex.weightedSlice_sum_scale
#print axioms SquarePeg.AngularIndex.index_signed_balance
#print axioms SquarePeg.AngularIndex.index_all_of_turn
#print axioms SquarePeg.AngularIndex.diagonalMeans_index
#print axioms SquarePeg.AngularIndex.exists_pullback_selection
#print axioms SquarePeg.AngularIndex.index_reparameterize
#print axioms SquarePeg.AngularIndex.rectangleMap_cont
#print axioms SquarePeg.AngularIndex.rectangleSweep_cont
#print axioms SquarePeg.AngularIndex.rectangleSweep_clear
#print axioms SquarePeg.AngularIndex.index_rectangle_recut
#print axioms SquarePeg.AngularIndex.exists_factor_selection
#print axioms SquarePeg.AngularIndex.index_factor_sweep
#print axioms SquarePeg.AngularIndex.boxContract_cont
#print axioms SquarePeg.AngularIndex.nonzeroFactorSweep_cont
#print axioms SquarePeg.AngularIndex.nonzeroFactorSweep_ne_zero
#print axioms SquarePeg.AngularIndex.nonzeroFactorSweep_zero
#print axioms SquarePeg.AngularIndex.nonzeroFactorSweep_one
#print axioms SquarePeg.AngularIndex.index_nonzero_factor

#print axioms SquarePeg.RayLadder.short_threshold
#print axioms SquarePeg.RayLadder.long_short_threshold
#print axioms SquarePeg.RayLadder.long_threshold
#print axioms SquarePeg.RayLadder.short_long_threshold
#print axioms SquarePeg.RayLadder.prefix_endpoint
#print axioms SquarePeg.RayLadder.exterior_endpoints
#print axioms SquarePeg.RayLadder.interior_companion_endpoint
#print axioms SquarePeg.RayLadder.bridge_modes
#print axioms SquarePeg.RayLadder.prefix_telescope
#print axioms SquarePeg.RayLadder.ordered_product
#print axioms SquarePeg.MarkedProduct.MarkedSelection.fiberMass_cont
#print axioms SquarePeg.MarkedProduct.MarkedSelection.fiberMass_clear
#print axioms SquarePeg.MarkedProduct.actualJointHomeomorph
#print axioms SquarePeg.MarkedProduct.MarkedSelection.ofActual
#print axioms SquarePeg.MarkedProduct.exists_gate
#print axioms SquarePeg.MarkedProduct.gate_column
#print axioms SquarePeg.MarkedProduct.weightedSlice_sample_congr
#print axioms SquarePeg.MarkedProduct.marked_product
#print axioms SquarePeg.MarkedProduct.marked_gate_independent
#print axioms SquarePeg.ObliqueCut.product_rule
#print axioms SquarePeg.ObliqueCut.cutFlux_eq_top
#print axioms SquarePeg.ObliqueCut.masked_current_div
#print axioms SquarePeg.ObliqueCut.scalarCutFlux_from_ends
#print axioms SquarePeg.ObliqueCut.integerScalarCutFlux_from_ends
#print axioms SquarePeg.ObliqueCut.integer_cut_index
#print axioms SquarePeg.MatchedChart.ratio_ne_one
#print axioms SquarePeg.MatchedChart.normalFactor_ne_zero
#print axioms SquarePeg.MatchedChart.probe_factor
#print axioms SquarePeg.MatchedChart.factor_at_target
#print axioms SquarePeg.MatchedChart.chart_distinct
#print axioms SquarePeg.MatchedChart.shear_left_inv
#print axioms SquarePeg.MatchedChart.shear_right_inv
#print axioms SquarePeg.MatchedChart.shear_orientation
#print axioms SquarePeg.MatchedChart.shear_order
#print axioms SquarePeg.MatchedChart.chart_marks
#print axioms SquarePeg.MatchedChart.matched_probe_index
#print axioms SquarePeg.AngularIndex.Multiplicity.factor_index
#print axioms SquarePeg.MatchedChart.matched_probe_weighted
#print axioms SquarePeg.MovingMarkedCut.MarkedSelection.fiberMass_cont
#print axioms SquarePeg.MovingMarkedCut.MarkedSelection.fiberMass_clear
#print axioms SquarePeg.MovingMarkedCut.MarkedSelection.slice_mass
#print axioms SquarePeg.MovingMarkedCut.MarkedSelection.slice_multiplicity
#print axioms SquarePeg.MovingMarkedCut.MarkedSelection.marked_cut_index

#print axioms SquarePeg.LocalMiddleCharge.low_middle
#print axioms SquarePeg.LocalMiddleCharge.high_middle
#print axioms SquarePeg.LocalMiddleCharge.opposite_gap_difference
#print axioms SquarePeg.LocalMiddleCharge.balanced_odd_split
#print axioms SquarePeg.LocalMiddleCharge.opposite_odd
#print axioms SquarePeg.outward_marker_diff_sq
#print axioms SquarePeg.outward_marker_dot_bounds
#print axioms SquarePeg.outward_marker_midpoint
#print axioms SquarePeg.outward_marker_dot_B_zero
#print axioms SquarePeg.outward_marker_dot_C_zero
#print axioms SquarePeg.outward_marker_size_sq
#print axioms SquarePeg.ActualGapChart.ordered_cont
#print axioms SquarePeg.ActualGapChart.ordered_periodic
#print axioms SquarePeg.ActualGapChart.fullSide_cont
#print axioms SquarePeg.ActualGapChart.fullSide_zero
#print axioms SquarePeg.ActualGapChart.fullSide_one
#print axioms SquarePeg.ActualGapChart.uniform_end_small
#print axioms SquarePeg.ActualGapChart.fullSide_small_zero
#print axioms SquarePeg.ActualGapChart.fullSide_small_one
#print axioms SquarePeg.ActualGapChart.fullSide_pos
#print axioms SquarePeg.ActualGapChart.fullSide_floor
#print axioms SquarePeg.ActualGapChart.two_collar_bounds
#print axioms SquarePeg.ActualGapChart.Window.anchor_actual
#print axioms SquarePeg.ActualGapChart.Window.residual_cont
#print axioms SquarePeg.ActualGapChart.Window.side_cont
#print axioms SquarePeg.ActualGapChart.Window.side_eq_full
#print axioms SquarePeg.ActualGapChart.Window.side_pos
#print axioms SquarePeg.ActualGapChart.Window.side_floor
#print axioms SquarePeg.ActualGapChart.Window.not_zero_collision
#print axioms SquarePeg.ActualGapChart.Window.genuine
#print axioms SquarePeg.ActualGapChart.Window.ratio_root
#print axioms SquarePeg.ActualGapChart.Window.residual_eq_geometry
#print axioms SquarePeg.ActualGapChart.Window.geometry_root
#print axioms SquarePeg.ActualGapChart.Window.other_leg_size
#print axioms SquarePeg.ActualGapChart.Window.actualSelection
#print axioms SquarePeg.ActualGapChart.Window.sizeCut_cont
#print axioms SquarePeg.ActualGapChart.Window.physical_cut_index
#print axioms SquarePeg.ProtectedObserverOrder.short_gap_order
#print axioms SquarePeg.ProtectedObserverOrder.long_gap_order
#print axioms SquarePeg.ProtectedObserverOrder.low_sector
#print axioms SquarePeg.ProtectedObserverOrder.high_x_sector
#print axioms SquarePeg.ProtectedObserverOrder.high_y_sector
#print axioms SquarePeg.ProtectedObserverOrder.protected_low_nonzero
#print axioms SquarePeg.ProtectedObserverOrder.remaining_role_charge
#print axioms SquarePeg.ProtectedObserverOrder.negative_fiber_odd
#print axioms SquarePeg.DiagonalAlternation.same_sign_weight
#print axioms SquarePeg.DiagonalAlternation.same_sign_odd
#print axioms SquarePeg.DiagonalAlternation.some_sign_odd
#print axioms SquarePeg.SymmetricGap.first_residual
#print axioms SquarePeg.SymmetricGap.last_residual
#print axioms SquarePeg.SymmetricGap.middle_residual
#print axioms SquarePeg.SymmetricGap.distinct_third
#print axioms SquarePeg.SymmetricGap.ratio_equiv
#print axioms SquarePeg.SymmetricGap.turn_product
#print axioms SquarePeg.SymmetricGap.leg_norms
#print axioms SquarePeg.SymmetricGap.diagonal_norm_factor
#print axioms SquarePeg.SymmetricGap.positive_diagonal_factor
#print axioms SquarePeg.SymmetricGap.bracket_parity
#print axioms SquarePeg.MovingArcThreshold.noWide_iff
#print axioms SquarePeg.MovingArcThreshold.exceptional
#print axioms SquarePeg.MovingArcThreshold.transported_N
#print axioms SquarePeg.MovingArcThreshold.transported_L
#print axioms SquarePeg.MovingArcThreshold.sign_dichotomy
#print axioms SquarePeg.ThreeSupport.no_two_rows
#print axioms SquarePeg.ThreeSupport.sector_omits
#print axioms SquarePeg.ThreeSupport.other_role
#print axioms SquarePeg.ThreeSupport.positive_zero_middle
#print axioms SquarePeg.SupportShear.high_excluded
#print axioms SquarePeg.SupportShear.low_excluded
#print axioms SquarePeg.SupportShear.end_signs
#print axioms SquarePeg.SupportShear.right_completion
#print axioms SquarePeg.SupportShear.opposite_completion
#print axioms SquarePeg.SupportShear.kite_affine
#print axioms SquarePeg.SupportShear.open_marker_parameter
#print axioms SquarePeg.BrokenChord.fiber_reindex
#print axioms SquarePeg.BrokenChord.narrow_exterior_fiber
#print axioms SquarePeg.BrokenChord.split_sum
#print axioms SquarePeg.BrokenChord.split_protection
#print axioms SquarePeg.BrokenChord.nonzero_old_y
#print axioms SquarePeg.BrokenChord.marker_support_prediction
#print axioms SquarePeg.BrokenChord.midpoint_children
#print axioms SquarePeg.AspectTransfer.support_t_lt_one
#print axioms SquarePeg.AspectTransfer.exposed_average
#print axioms SquarePeg.AspectTransfer.halfturn_rhombus
#print axioms SquarePeg.AspectTransfer.halfturn_kite
#print axioms SquarePeg.AspectTransfer.shape_rows
#print axioms SquarePeg.AspectTransfer.reciprocal_labels
#print axioms SquarePeg.AspectTransfer.both_aspect_parity
#print axioms SquarePeg.AspectTransfer.nearer_collapse
#print axioms SquarePeg.AspectTransfer.unitary_area_step
#print axioms SquarePeg.AspectTransfer.area_deficit

#print axioms SquarePeg.PolarRecut.level_exclusion
#print axioms SquarePeg.PolarRecut.cluster_jacobian
#print axioms SquarePeg.PolarRecut.cluster_jacobian_nonzero

#print axioms SelectedJump.increment
#print axioms SelectedJump.transport
#print axioms SelectedJump.detour
#print axioms ProbeEnd.chord_zero
#print axioms ProbeEnd.chord_pos
#print axioms ProbeEnd.small_of_zero
#print axioms ProbeEnd.horizontal
#print axioms ProbeEnd.no_low_before
#print axioms ProbeEnd.reverse_floor
#print axioms ProbeEnd.chord_eq_size
#print axioms ProbeEnd.route_compact
#print axioms ProbeEnd.route_connected
#print axioms ProbeEnd.route_clear
#print axioms ProbeEnd.restrict_test
#print axioms ProbeEnd.reaches_route
#print axioms ProbeEnd.no_upper
#print axioms ProbeEnd.back_gap
#print axioms ProbeEnd.unique_gap
#print axioms ProbeEnd.lift_gap
#print axioms ProbeEnd.apex_cont
#print axioms ProbeEnd.side_cont
#print axioms ProbeEnd.apex_size
#print axioms ProbeEnd.apex_ne
#print axioms ProbeEnd.on_diagonal
#print axioms ProbeEnd.Over.same
#print axioms ProbeEnd.Over.small
#print axioms ProbeEnd.images_compact
#print axioms ProbeEnd.Auxiliary.visit
#print axioms ProbeEnd.Auxiliary.avoid
#print axioms ProbeEnd.short_diagonal
#print axioms ProbeEnd.diagonal_passage
#print axioms ProbeEnd.side_passage
#print axioms ProbeEnd.square_of_tests
#print axioms ProbePolygon.compact
#print axioms ProbePolygon.gap
#print axioms ProbePolygon.span
#print axioms ProbePolygon.liftable
#print axioms ProbePolygon.row_sub
#print axioms ProbePolygon.row_test
#print axioms ProbePolygon.rim_test
#print axioms ProbePolygon.edge_info
#print axioms ProbePolygon.fold_window
#print axioms ProbePolygon.no_return
#print axioms ProbePolygon.reaches_floor
#print axioms ProbePolygon.reaches_compact
#print axioms ProbePolygon.clip
#print axioms ProbePolygon.common
#print axioms ProbePolygon.floor_iff
#print axioms ProbePolygon.locus_compact
#print axioms ProbePolygon.seeds_compact
#print axioms ProbePolygon.seeded_visit
#print axioms ProbePolygon.locus_eq
#print axioms ProbePolygon.common_seed
#print axioms ProbePolygon.nested
#print axioms ExteriorTurn.boundary_change
#print axioms FiniteArm.record_cont
#print axioms FiniteArm.record_mono
#print axioms FiniteArm.record_bounds
#print axioms FiniteArm.radius_cont
#print axioms FiniteArm.radius_strict
#print axioms FiniteArm.radius_ends
#print axioms FiniteArm.radius_image
#print axioms FiniteArm.radius_error
#print axioms FiniteArm.straighten
#print axioms FiniteArm.arm_norm
#print axioms FiniteArm.arm_cont
#print axioms FiniteArm.core
#print axioms FiniteArm.recognize
#print axioms ProbeCut.curve
#print axioms ProbeCut.local_turn
#print axioms ProbeCut.safe
#print axioms ProbeCut.high
#print axioms ProbeCut.side_square
#print axioms ProbeCut.meet
#print axioms ProbeCut.separated
#print axioms ProbeCut.bound
#print axioms ProbeCut.tag_wide
#print axioms ProbeCut.tag_limit
#print axioms ProbeCut.TaggedSquare.square
#print axioms ProbeCut.tagged_bound
#print axioms FiniteDeletion.exclude
#print axioms FiniteDeletion.annulus
#print axioms FiniteDeletion.central
#print axioms FiniteDeletion.upper
#print axioms FiniteDeletion.at_limit
#print axioms FiniteDeletion.ends
#print axioms FiniteDeletion.high_end
#print axioms InflatedRadii.cost_nonneg
#print axioms InflatedRadii.cost_cont
#print axioms InflatedRadii.cost_cycle
#print axioms InflatedRadii.disc_cycle
#print axioms InflatedRadii.expansion
#print axioms InflatedRadii.sufficient
#print axioms InflatedRadii.no_change
#print axioms InflatedRadii.admissible
#print axioms InflatedRadii.critical
#print axioms InflatedRadii.closed_annulus
#print axioms InflatedRadii.realize
#print axioms InflatedRadii.proxy
#print axioms InflatedRadii.Fits.radii
#print axioms InflatedRadii.Fits.diameter
#print axioms InflatedRadii.Fits.tangent
#print axioms InflatedRadii.Fits.order
#print axioms InflatedRadii.Fits.side
#print axioms InflatedRadii.Fits.square
#print axioms InflatedRadii.unscaled
#print axioms InflatedRadii.Fits.side_floor
#print axioms CenterRays.k_pos
#print axioms CenterRays.kk
#print axioms CenterRays.one_lt
#print axioms CenterRays.radial_identity
#print axioms CenterRays.radial_change
#print axioms CenterRays.Exceptional.positive
#print axioms CenterRays.Exceptional.inflated
#print axioms CenterRays.Exceptional.other
#print axioms CenterRays.farther
#print axioms CenterRays.Exceptional.away
#print axioms CenterRays.Exceptional.comparable
#print axioms CenterRays.ray_iff
#print axioms CenterRays.predictions
#print axioms CenterRays.norm_rays
#print axioms CenterRays.equal_diagonals
#print axioms CenterRays.zero
#print axioms CenterRays.quadrant
#print axioms CenterRays.other_predictions
#print axioms CenterRays.Exceptional.restore
#print axioms CenterPhase.spanning
#print axioms CenterPhase.continuous_x
#print axioms CenterPhase.continuous_y
#print axioms CenterPhase.continuous_residual
#print axioms CenterPhase.nonzero
#print axioms CenterPhase.continuous_request
#print axioms CenterPhase.request_ne
#print axioms CenterPhase.sector_bound
#print axioms CenterPhase.sector
#print axioms CenterPhase.continuous_det
#print axioms CenterPhase.det_zero
#print axioms CenterPhase.sections
#print axioms MedialContact.dot_le
#print axioms MedialContact.dot_coords
#print axioms MedialContact.ordered
#print axioms MedialContact.strip_estimate
#print axioms MedialContact.graph
#print axioms MedialContact.open_cell
#print axioms MedialContact.disjoint_cells
#print axioms MedialContact.centroid
#print axioms MedialContact.countable_triple
#print axioms MedialContact.finite_patches
#print axioms MedialContact.spoke_identity
#print axioms MedialContact.unique_spoke
#print axioms MedialContact.no_spoke
#print axioms MedialContact.power
#print axioms MedialContact.tangent_bound
#print axioms MedialContact.wide_pair
#print axioms MedialBranch.pin
#print axioms MedialBranch.eventually_zero
#print axioms MedialBranch.excursion
#print axioms MedialBranch.slope
#print axioms MedialBranch.locked_arc
#print axioms MedialBranch.bracket_width
#print axioms MedialBranch.threshold
#print axioms MedialBranch.long_chord
#print axioms MedialBranch.fixed_contact
#print axioms MedialFan.sin_margin
#print axioms MedialFan.polynomial
#print axioms MedialFan.loss
#print axioms MedialFan.sin_loss
#print axioms MedialFan.sector
#print axioms MedialFan.unsorted
#print axioms MedialFan.forward_cone
#print axioms WeightedExcursion.off_gap
#print axioms WeightedExcursion.gap
#print axioms WeightedExcursion.ends
#print axioms WeightedExcursion.linked
#print axioms WeightedExcursion.joint
#print axioms WeightedExcursion.local_change_at_cuts
#print axioms WeightedExcursion.local_change
#print axioms AcutePin.dia_eq
#print axioms AcutePin.adj_eq
#print axioms AcutePin.dia_midpoint
#print axioms AcutePin.midpoint_dia
#print axioms AcutePin.adj_midpoint
#print axioms AcutePin.side_ratio
#print axioms AcutePin.square
#print axioms AcutePin.same_diagonal
#print axioms AcutePin.strip_zero
#print axioms AcutePin.strip_one
#print axioms AcutePin.strip_dia
#print axioms AcutePin.strip_affine
#print axioms AcutePin.middle_bound
#print axioms AcutePin.strict_strip
#print axioms AcutePin.strict_dia
#print axioms AcutePin.strip_frame
#print axioms AcutePin.slot
#print axioms AcutePin.clear
#print axioms AcutePin.three
#print axioms AcutePin.fromC_identity
#print axioms AcutePin.linked_arc
#print axioms AcuteSweep.along
#print axioms AcuteSweep.circle
#print axioms AcuteSweep.sizes
#print axioms AcuteSweep.exact_length
#print axioms AcuteSweep.above
#print axioms AcuteSweep.lower
#print axioms AcuteSweep.across
#print axioms AcuteSweep.before
#print axioms AcuteSweep.reach
#print axioms AcuteSweep.protected_contact
#print axioms ChordSweep.factor_ne
#print axioms ChordSweep.old_iff
#print axioms ChordSweep.ends
#print axioms ChordSweep.real_bound
#print axioms ChordSweep.norm_bound
#print axioms ChordSweep.region
#print axioms ChordSweep.bounds
#print axioms ChordSweep.pin_clear
#print axioms ChordSweep.chord
#print axioms ChordSweep.offset
#print axioms ChordSweep.strict_record
#print axioms AcuteArm.displacement
#print axioms AcuteArm.distinct_arms
#print axioms AcuteArm.same_arm
#print axioms PinExcision.pos_read
#print axioms PinExcision.neg_read
#print axioms PinExcision.glue
#print axioms PinExcision.ignore
#print axioms PinExcision.moving_cut
#print axioms PinExcision.outside
#print axioms PinExcision.localize
#print axioms PinSphere.upper
#print axioms PinSphere.lower_rim
#print axioms PinSphere.last
#print axioms PinSphere.first
#print axioms PinSphere.no_collapse
#print axioms PinSphere.times
#print axioms PinSphere.param
#print axioms PinSphere.coordinates
#print axioms PinSphere.sides
#print axioms PinSphere.sum
#print axioms PinSphere.vertical
#print axioms PinSphere.chord_bound
#print axioms PinLimit.continuum
#print axioms PinLimit.approximating_cuts
#print axioms CommonTangent.extend
#print axioms CommonTangent.closed_shared
#print axioms CommonTangent.every_center
#print axioms CommonTangent.compact_preimages
#print axioms CommonTangent.similarities
#print axioms CommonTangent.hit_eq
#print axioms CommonTangent.half_side
#print axioms CommonTangent.values
#print axioms CommonTangent.lower
#print axioms CommonTangent.simultaneous
#print axioms CommonTangent.forced
#print axioms TwoPoles.half_mem
#print axioms TwoPoles.compose
#print axioms TwoPoles.cleared_translate
#print axioms TwoPoles.pin_square
#print axioms TwoPoles.inward
#print axioms TwoPoles.comparison
#print axioms TwoPoles.escape
#print axioms RadialPair.off
#print axioms RadialPair.distinct
#print axioms RadialPair.same
#print axioms RadialPair.choose_marks
#print axioms RadialPair.active
#print axioms RadialPair.mixed
#print axioms RadialPair.nonnegative
#print axioms RadialPair.terminal

#print axioms SquarePeg.BisectorFiber.residual_dot
#print axioms SquarePeg.BisectorFiber.chord_parameter_zero
#print axioms SquarePeg.BisectorFiber.exact_split

#print axioms SquarePeg.SupportIncidence.supporting_mark
#print axioms SquarePeg.SupportIncidence.prediction_beyond_support
#print axioms SquarePeg.SupportIncidence.triangle_dichotomy

#print axioms SquarePeg.MarkerSideBridge.outside_true_triangle
#print axioms SquarePeg.MarkerSideBridge.half_flux
#print axioms SquarePeg.MarkerSideBridge.positive_angular_level
#print axioms SquarePeg.MarkerSideBridge.negative_angular_level

#print axioms SquarePeg.SideAspectTransfer.high_box_bounds
#print axioms SquarePeg.SideAspectTransfer.support_prediction_beyond
#print axioms SquarePeg.SideAspectTransfer.aspect_corner
#print axioms SquarePeg.SideAspectTransfer.extended_leg

#print axioms SquarePeg.UnmarkedAspect.diagonal_residual
#print axioms SquarePeg.UnmarkedAspect.diagonal_readout
#print axioms SquarePeg.UnmarkedAspect.exposing_no_extension
#print axioms SquarePeg.UnmarkedAspect.rectangle_graph
#print axioms SquarePeg.UnmarkedAspect.at_least_one_wide
#print axioms SquarePeg.UnmarkedAspect.both_wide

#print axioms SquarePeg.RectangleDiagonal.all_level_count
#print axioms SquarePeg.RectangleDiagonal.strict_inner_combo
#print axioms SquarePeg.RectangleDiagonal.reciprocal_product
#print axioms SquarePeg.RectangleDiagonal.local_jacobian
#print axioms SquarePeg.RectangleDiagonal.graph_determinant_negative
#print axioms SquarePeg.RectangleDiagonal.retarget_graph
#print axioms SquarePeg.RectangleDiagonal.retarget_one_collapse

#print axioms SquarePeg.RectangleDiagonal.rhombus_diagonal_dot
#print axioms SquarePeg.RectangleDiagonal.beyond_zero_angle_separation
#print axioms SquarePeg.RectangleDiagonal.no_antipodal_exposing
#print axioms SquarePeg.RectangleDiagonal.equal_fraction_of_positive_leg

#print axioms SquarePeg.RectangleDiagonal.rhombus_diagonal_difference
#print axioms SquarePeg.RectangleDiagonal.rhombus_diagonal_floor

#print axioms SquarePeg.RectangleDiagonal.local_shape_defect_D
#print axioms SquarePeg.RectangleDiagonal.local_shape_defect_T
#print axioms SquarePeg.RectangleDiagonal.collinear_wall_interval
#print axioms SquarePeg.RectangleDiagonal.outer_retarget_bracket
#print axioms SquarePeg.RectangleDiagonal.outer_retarget_beyond

#print axioms SquarePeg.RectangleDiagonal.bracket_row_determinant
#print axioms SquarePeg.RectangleDiagonal.bracket_row_det_pos
#print axioms SquarePeg.RectangleDiagonal.pocket_split_orientations
#print axioms SquarePeg.RectangleDiagonal.pocket_aspect_split_det
#print axioms SquarePeg.RectangleDiagonal.pocket_aspect_ceiling
#print axioms SquarePeg.RectangleDiagonal.pocket_midpoint_defect

#print axioms SquarePeg.RectangleDiagonal.reverse_mouth_det
#print axioms SquarePeg.RectangleDiagonal.reverse_mouth_outside
#print axioms SquarePeg.RectangleDiagonal.signed_ladder_relation
#print axioms SquarePeg.RectangleDiagonal.signed_ladder_telescopes
#print axioms SquarePeg.RectangleDiagonal.terminal_record_far_marker_bound
#print axioms SquarePeg.RectangleDiagonal.terminal_record_angle_bound

#print axioms SquarePeg.RectangleDiagonal.outside_strip_parity
#print axioms SquarePeg.RectangleDiagonal.bare_odd_compensation
#print axioms SquarePeg.RectangleDiagonal.tangent_marker_disk_strict

#print axioms SquarePeg.RectangleDiagonal.exterior_wide_marker_nonzero
#print axioms SquarePeg.RectangleDiagonal.interior_wide_marker_nonzero
#print axioms SquarePeg.RectangleDiagonal.opposite_pocket_index
#print axioms SquarePeg.RectangleDiagonal.nested_template_depth_separation
#print axioms SquarePeg.RectangleDiagonal.nested_template_splice_depth
#print axioms SquarePeg.RectangleDiagonal.vertical_bracket_aspects
#print axioms SquarePeg.RectangleDiagonal.reflected_favorable_exception
#print axioms SquarePeg.RectangleDiagonal.toward_zero_positive_threshold
#print axioms SquarePeg.RectangleDiagonal.toward_zero_negative_threshold
#print axioms SquarePeg.RectangleDiagonal.thales_virtual_prefix
#print axioms SquarePeg.RectangleDiagonal.thales_circle_right
#print axioms SquarePeg.RectangleDiagonal.thales_opposite_circle
#print axioms SquarePeg.RectangleDiagonal.thales_leg_difference
#print axioms SquarePeg.RectangleDiagonal.thales_lower_radius
#print axioms SquarePeg.RectangleDiagonal.marked_toward_zero_l1
#print axioms SquarePeg.RectangleDiagonal.compensated_contact_sweep
#print axioms SquarePeg.RectangleDiagonal.fixed_contact_min_eq_distance
#print axioms SquarePeg.RectangleDiagonal.contact_row_rotation
#print axioms SquarePeg.RectangleDiagonal.contact_endpoint_cancellation

#print axioms SquarePeg.RectangleDiagonal.common_contact_endpoint
#print axioms SquarePeg.RectangleDiagonal.contact_complement_winding
#print axioms SquarePeg.RectangleDiagonal.reversed_contact_A_charge
#print axioms SquarePeg.RectangleDiagonal.reversed_contact_B_charge
#print axioms SquarePeg.RectangleDiagonal.common_B_contact_recut
#print axioms SquarePeg.RectangleDiagonal.nonunit_contact_marker

#print axioms SquarePeg.RectangleDiagonal.opposite_support_heights
#print axioms SquarePeg.RectangleDiagonal.three_shape_face_parity
#print axioms SquarePeg.RectangleDiagonal.unit_fiber_contact_parity
#print axioms SquarePeg.RectangleDiagonal.opposite_ray_sum
#print axioms SquarePeg.RectangleDiagonal.opposite_ray_norm
#print axioms SquarePeg.RectangleDiagonal.opposite_ray_sum_mem_segment
#print axioms SquarePeg.RectangleDiagonal.opposite_ray_sum_eq_zero
#print axioms SquarePeg.RectangleDiagonal.opposite_ray_origin_mem_segment
#print axioms SquarePeg.RectangleDiagonal.opposite_ray_support_vanishes
#print axioms SquarePeg.RectangleDiagonal.same_ray_sum_norm_gt

#print axioms SquarePeg.SupportLabel.change_eq_zero_of_im_nonneg_loop
#print axioms SquarePeg.SupportLabel.change_eq_zero_of_halfplane_loop
#print axioms SquarePeg.SupportLabel.support_label_eq_zero
#print axioms SquarePeg.SupportLabel.obtuse_wall_label_eq_zero
#print axioms SquarePeg.SupportLabel.obtuse_wall_short_leg_no_nonzero_label
#print axioms SquarePeg.SupportLabel.change_exp_loop

#print axioms SquarePeg.AcuteLabel.change_loop_eq_two_pi_mul_int
#print axioms SquarePeg.AcuteLabel.label_transfer_of_observer_path
#print axioms SquarePeg.AcuteLabel.label_ne_zero_transfer
#print axioms SquarePeg.AcuteLabel.acute_wall_observer_beyond_chords
#print axioms SquarePeg.AcuteLabel.label_transfer_avoidance_sharp

#print axioms SquarePeg.ExceptionalUnitWinding.common_support_unique
#print axioms SquarePeg.ExceptionalUnitWinding.aspect_signs_share_support
#print axioms SquarePeg.ExceptionalUnitWinding.ghost_parity
#print axioms SquarePeg.ExceptionalUnitWinding.common_A_ghosts_even
#print axioms SquarePeg.ExceptionalUnitWinding.differing_endpoint_ghosts_odd
#print axioms SquarePeg.ExceptionalUnitWinding.wrong_sector_label_ne_zero_iff
#print axioms SquarePeg.ExceptionalUnitWinding.both_sectors_protected_of_ne
#print axioms SquarePeg.ExceptionalUnitWinding.unit_winding_wrong_sector_unprotected
#print axioms SquarePeg.ExceptionalUnitWinding.unit_fiber_levels
#print axioms SquarePeg.ExceptionalUnitWinding.parity_countermodel_no_recut_trigger
