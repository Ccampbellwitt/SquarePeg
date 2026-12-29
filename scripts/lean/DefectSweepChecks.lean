import SquarePeg.ExtendedContacts
import SquarePeg.FreeHeight
import SquarePeg.CornerStability
import SquarePeg.FluxBridge
import SquarePeg.JoinedFlux
import SquarePeg.TwoMotions
import SquarePeg.JumpFlux
import SquarePeg.ObliqueContacts
import SquarePeg.MotionData
import SquarePeg.MotionEdges
import SquarePeg.JoinedContacts
import SquarePeg.HorizontalExpansion
import SquarePeg.UpperTracks
import SquarePeg.TriangleTracks
import SquarePeg.UpperSweep
import SquarePeg.GapDeformation
import SquarePeg.MovingVertex
import SquarePeg.LevelContacts
import SquarePeg.HorizontalBases
import SquarePeg.DefectSector
import SquarePeg.DefectSweep
import SquarePeg.DefectTemplate
import SquarePeg.PairedDepthsGridTransfer
import SquarePeg.PairedDepthsOneLift
import SquarePeg.PairedDepthsSecant
import SquarePeg.MidpointMargin
import SquarePeg.MidpointSupport
import SquarePeg.MidpointThreshold
import SquarePeg.ScalarChords
import SquarePeg.ScalarMidpoints

#print axioms SquarePeg.DefectSector.collision_bound
#print axioms SquarePeg.DefectSector.excludes
#print axioms SquarePeg.DefectSector.request_cont
#print axioms SquarePeg.DefectSector.request_ne
#print axioms SquarePeg.DefectSector.request_bound
#print axioms SquarePeg.DefectSector.projected
#print axioms SquarePeg.DefectSector.forced_ray
#print axioms SquarePeg.DefectSector.sector_of_ray
#print axioms SquarePeg.DefectSector.free_of_sector
#print axioms SquarePeg.DefectSector.move_cont
#print axioms SquarePeg.DefectSector.compact_sector
#print axioms SquarePeg.DefectSector.sector_ray
#print axioms SquarePeg.DefectSector.nonzero_defect
#print axioms SquarePeg.DefectSector.requested_closed
#print axioms SquarePeg.DefectSector.sweep
#print axioms SquarePeg.DefectSector.orientation
#print axioms SquarePeg.DefectSector.layout
#print axioms SquarePeg.DefectSector.flip_cont
#print axioms SquarePeg.DefectSector.plus_layout
#print axioms SquarePeg.DefectSector.minus_layout
#print axioms SquarePeg.DefectSector.templates
#print axioms SquarePeg.DefectSector.circle_alternative
#print axioms SquarePeg.ArcReturn.PairedDepths.inner_nonvanishing
#print axioms SquarePeg.ArcReturn.PairedDepths.Transfer.cut_sum
#print axioms SquarePeg.ArcReturn.PairedDepths.Transfer.cut_mem
#print axioms SquarePeg.ArcReturn.PairedDepths.Transfer.field_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.Transfer.scalar_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.Transfer.bottom
#print axioms SquarePeg.ArcReturn.PairedDepths.Transfer.top
#print axioms SquarePeg.ArcReturn.PairedDepths.Transfer.inside
#print axioms SquarePeg.ArcReturn.PairedDepths.Transfer.stable
#print axioms SquarePeg.ArcReturn.PairedDepths.Transfer.cut_cont
#print axioms SquarePeg.ArcReturn.PairedDepths.Transfer.endpoint_grid
#print axioms SquarePeg.ArcReturn.PairedDepths.Transfer.outer_agree
#print axioms SquarePeg.ArcReturn.PairedDepths.Transfer.inner_agree
#print axioms SquarePeg.ArcReturn.PairedDepths.same_index
#print axioms SquarePeg.ArcReturn.PairedDepths.inner_index_from_outer
#print axioms SquarePeg.ArcReturn.PairedDepths.both_corners_of_nonzero
#print axioms SquarePeg.ArcReturn.PairedDepths.CornerLift.restrict
#print axioms SquarePeg.ArcReturn.PairedDepths.positive_of_corner
#print axioms SquarePeg.ArcReturn.PairedDepths.transfer_corners
#print axioms SquarePeg.ArcReturn.PairedDepths.three_at_cut_of_outer
#print axioms SquarePeg.ArcReturn.PairedDepths.Mixed.secant_identity
#print axioms SquarePeg.ArcReturn.PairedDepths.Mixed.steep
#print axioms SquarePeg.ArcReturn.PairedDepths.Mixed.square_of_balance
#print axioms SquarePeg.ArcReturn.PairedDepths.Mixed.square_or_steep
#print axioms SquarePeg.MidpointMargin.compact_pairs
#print axioms SquarePeg.MidpointMargin.continuous_score
#print axioms SquarePeg.MidpointMargin.same
#print axioms SquarePeg.MidpointMargin.lower
#print axioms SquarePeg.MidpointMargin.separation
#print axioms SquarePeg.MidpointMargin.finish
#print axioms SquarePeg.MidpointMargin.seed
#print axioms SquarePeg.MidpointMargin.beam_le
#print axioms SquarePeg.MidpointMargin.beam_at
#print axioms SquarePeg.MidpointMargin.smaller_impossible
#print axioms SquarePeg.MidpointMargin.supporting
#print axioms SquarePeg.MidpointMargin.circle_support
#print axioms SquarePeg.MidpointMargin.compact_band
#print axioms SquarePeg.MidpointMargin.nonzero_on_band
#print axioms SquarePeg.MidpointMargin.best_at
#print axioms SquarePeg.MidpointMargin.best_strict
#print axioms SquarePeg.MidpointMargin.family
#print axioms SquarePeg.ScalarChords.arcs
#print axioms SquarePeg.ScalarChords.cut
#print axioms SquarePeg.ScalarChords.complementary
#print axioms SquarePeg.ScalarChords.energy
#print axioms SquarePeg.ScalarChords.equidistant
#print axioms SquarePeg.GapDeformation.Safe.avoid
#print axioms SquarePeg.GapDeformation.hit
#print axioms SquarePeg.GapDeformation.Located.square
#print axioms SquarePeg.GapDeformation.moving
#print axioms SquarePeg.GapDeformation.strip_escape
#print axioms SquarePeg.GapDeformation.Clear.safe
#print axioms SquarePeg.GapDeformation.clipped_hit
#print axioms SquarePeg.GapDeformation.spanning
#print axioms SquarePeg.GapDeformation.Clear.down
#print axioms SquarePeg.GapDeformation.carry
#print axioms SquarePeg.GapDeformation.Sweep.initial
#print axioms SquarePeg.GapDeformation.Sweep.locate
#print axioms SquarePeg.GapDeformation.Sweep.horizontal
#print axioms SquarePeg.GapDeformation.Sweep.ratio
#print axioms SquarePeg.GapDeformation.barrier
#print axioms SquarePeg.GapDeformation.Sweep.triangles
#print axioms SquarePeg.GapDeformation.cut_hit
#print axioms SquarePeg.GapDeformation.upper_square
#print axioms SquarePeg.GapDeformation.upper_track
#print axioms SquarePeg.HorizontalExpansion.diagonals
#print axioms SquarePeg.HorizontalExpansion.mismatch
#print axioms SquarePeg.HorizontalExpansion.separated
#print axioms SquarePeg.HorizontalExpansion.coincide
#print axioms SquarePeg.FluxBridge.closed_outer
#print axioms SquarePeg.FluxBridge.local_zero
#print axioms SquarePeg.FluxBridge.sum_flux
#print axioms SquarePeg.FluxBridge.no_partition
#print axioms SquarePeg.FluxBridge.join_motions
#print axioms SquarePeg.FluxBridge.jump_flux
#print axioms SquarePeg.Oblique.coords
#print axioms SquarePeg.Oblique.diagonal
#print axioms SquarePeg.Oblique.difference
#print axioms SquarePeg.Oblique.midpoint_bound
#print axioms SquarePeg.Oblique.separated
#print axioms SquarePeg.Oblique.Setup.contF
#print axioms SquarePeg.Oblique.Setup.contg
#print axioms SquarePeg.Oblique.Setup.closed_zone
#print axioms SquarePeg.Oblique.Setup.readings
#print axioms SquarePeg.Oblique.Setup.hits
#print axioms SquarePeg.Oblique.Setup.origin
#print axioms SquarePeg.Oblique.Setup.points
#print axioms SquarePeg.Oblique.Setup.circulation_ne
#print axioms SquarePeg.Oblique.Setup.nonzero
#print axioms SquarePeg.Oblique.Setup.interior
#print axioms SquarePeg.Oblique.Setup.initial
#print axioms SquarePeg.Oblique.Setup.bridge
#print axioms SquarePeg.Oblique.Setup.square_or_crossing
#print axioms SquarePeg.CornerStability.nonneg
#print axioms SquarePeg.CornerStability.turn
#print axioms SquarePeg.CornerStability.triangle
#print axioms SquarePeg.CornerStability.sub
#print axioms SquarePeg.CornerStability.obstruction
#print axioms SquarePeg.Oblique.horizontal_margin
#print axioms SquarePeg.Oblique.from_initial
#print axioms SquarePeg.Oblique.Extended.contF
#print axioms SquarePeg.Oblique.Extended.readings
#print axioms SquarePeg.Oblique.Extended.hits
#print axioms SquarePeg.Oblique.Extended.origin
#print axioms SquarePeg.Oblique.Extended.clear
#print axioms SquarePeg.Oblique.Extended.separated
#print axioms SquarePeg.Oblique.Extended.locate
#print axioms SquarePeg.Oblique.Extended.continuation
#print axioms SquarePeg.Oblique.Extended.square
