# C4 constraint formalization audit
2026-12-13. Goal: formalize the constraint chain, with no sorry, admit, or added axioms. Preserve C4-A and K01–K96. ROOT/C4 OPEN. This is a backlog and scope audit, not a certification that every listed theorem has compiled. Existing main branch supporting lemmas remain in the default build. New module SquarePeg/ConstraintSpace.lean is imported in SquarePeg.lean; check the exact PR head Lean workflow before assigning verified status.

## December 15 · Marked arc parity and outward contacts

[ArcSeparation](../SquarePeg/ArcSeparation.lean) characterizes disjoint
closed sets admitting a clopen separator by connected components of
a compact metric space. [OuterArc](../SquarePeg/OuterArc.lean) proves
the equivalence between a relative phase obstruction and a component
joining opposite boundary rays in a closed half-plane missing the
origin. It obtains every intermediate ray on that same component.
The [marked contact proof](../research/2026-12-15-c4-marked-diagonal-arcs.md)
uses a smooth square count, degree on the long-gap region, projection
to triangle classes and a one-dimensional arc degree to supply that
component. These geometric steps are paper-level.

## December 15 · Connected ordered mark pairs

[OddLift](../SquarePeg/OddLift.lean) and [PairLevel](../SquarePeg/PairLevel.lean)
prove simultaneous zeros on involution pairs and a single positive
mark distance for all sign-changing sweeps on an embedded circle.
[EqualHeight](../SquarePeg/EqualHeight.lean), [StripCrossing](../SquarePeg/StripCrossing.lean)
and [MarkSweep](../SquarePeg/MarkSweep.lean) verify connected matching
and trimming for a loop given by two angular lifts, the obstruction
to a common lift, and joint coverage. [AnchorRotation](../SquarePeg/AnchorRotation.lean)
and MarkSweep turn admissibility at a fixed anchor into four square
vertices. [SupportRay](../SquarePeg/SupportRay.lean) proves disjointness
of the closing chord and the ray toward the supporting center.
[SupportWinding](../SquarePeg/SupportWinding.lean) proves agreement of
relative lift obstructions for two support tests on a preconnected
family. The [paper proof](../research/2026-12-15-c4-paired-level.md)
supplies the essential polygonal loop, chain and Hausdorff limits,
the Jordan winding interpretation, finite sets of tangencies and
uniform protection of both scales by a change of angular coordinates.
This does not prove contact at the missing vertex.

## December 15 · Local parity and protected contacts

[EqualHeight](../SquarePeg/EqualHeight.lean) proves `match_continua`
for continuous real functions on two compact connected metric spaces
with a common range. One compact connected set of equal-value pairs
contains the specified pairs of extrema and projects onto both
spaces. The interval theorem `equal_height` follows with the
same statement as before. [ArcEscape](../SquarePeg/ArcEscape.lean)
proves that two paths with equal endpoints and nonzero relative
turn about a point hit every open ray from it between them. When
one path is real and the point lies above the axis, the other hits
the continuation of the radius strictly beyond the point.

The [localized smooth count and infinite matching](../research/2026-12-15-c4-local-parity.md),
[ordered contacts in the exterior case](../research/2026-12-15-c4-ordered-ray-contacts.md)
and [vertex clearance on a modified sweep](../research/2026-12-15-c4-vertex-clearance.md)
are paper arguments. In particular the Lean proofs do not supply
the Jordan degree calculations, the lifted disk selection, the
nonzero turn of the selected arc, or an exact missing vertex.

## December 15 · Four roles and diagonal tests

[RoleTransition](../SquarePeg/RoleTransition.lean) proves
`four_roles_or_pinned` for a separately continuous scalar phase on
an open strip with positive shift at least one and whole chords
outside [1,4] in every interval. It returns simultaneous bounds on
the approximating slices as well as exact complementary values.
[GermTranslation](../SquarePeg/GermTranslation.lean) verifies the
direction subsequence, corner determinants, finite rotations and
ordered secants. [RootProjection](../SquarePeg/RootProjection.lean)
proves connected projection for weak endpoint inequalities over
compact connected metric bases. [ReverseCrossing](../SquarePeg/ReverseCrossing.lean)
proves the reverse crossing or common root alternative and obtains
approximating nonpositive slices when strict reversal fails.

The [complementary acute argument](../research/2026-12-15-c4-complementary-acute.md)
uses `complementary_or_split` from RoleTransition. This transition
permits both acute signs on one slice and bounds the column and row
from only one side each. [CornerExchange](../SquarePeg/CornerExchange.lean)
proves the two inverse formulas, orientation reversal, preservation of
the missing point and sign persistence in a connected inverse test.
The passage from strict tests to arbitrarily small opposite orientations
on the same curve uses intersection degree and planar topology on paper.

The [preserved PR #225 arguments](../research/2026-12-15-c4-shared-vertices.md)
and [four-role proof](../research/2026-12-15-c4-four-roles.md) still use
Jordan separation, odd degree, the disk construction, the capped strip
and the transfer between intersection degrees on paper. A strict
crossing over W for each sign leaves the two W positions independent.
No unrestricted fourth contact is certified.

## December 15 · Actual missing signs at matched scales

[MiddleSquare](../SquarePeg/MiddleSquare.lean) verifies the order
count. [DegreeComponent](../SquarePeg/DegreeComponent.lean) extracts
a component from an additive index on clopen sets, including full
projection when a missed fiber forces zero index.
[ComponentHits](../SquarePeg/ComponentHits.lean) and
[CommonSeparator](../SquarePeg/CommonSeparator.lean) obtain a single
connected zero set for all paths deformable to a common path with
the required endpoint signs. [RootProjection](../SquarePeg/RootProjection.lean)
now handles a compact connected fiber with two fixed strict witnesses.
[DiagonalInterpolation](../SquarePeg/DiagonalInterpolation.lean)
verifies the oriented completions, strict parameter gap and connected
interpolation with uniform clearance. [PhaseBand](../SquarePeg/PhaseBand.lean)
proves a connected level sweep and polar inclusion given a lift.
[OpenCrossing](../SquarePeg/OpenCrossing.lean) proves that one
connected subset traverses an open interval without touching
either endpoint level. The cancellation on clopen parts of the
compactification and the return alternatives in §9 are on paper.

The [Jordan application](../research/2026-12-15-c4-actual-sign-parity.md)
uses smooth approximation, transverse counting, localized degree,
barrier contacts and a lifted argument on the rectangle. These steps
remain on paper. The [arc obstruction](../research/2026-12-15-c4-separated-acute-windows.md)
uses an exact [Python check](../tests/test_acute_arc.py). None of these
results gives a positive-gap joint zero. C4 and ROOT remain open.

## December 15 (local time) · Global positive-scale midpoint gap

[ProtectedMidpoint](../SquarePeg/ProtectedMidpoint.lean) introduces
`HasCenteredSquare` as centre plus nonzero complex radius, extracts it
from equal perpendicular diagonals and midpoint agreement, and proves
compactness of the positive-scale pair set across the entire chord band.
`protected_offset_gap` gives a uniform positive normalized midpoint
mismatch under square exclusion on each curve-dependent fixed
positive length floor. `square_of_protected_small_offsets` is the
contradiction criterion. [PR #242](https://github.com/Ccampbellwitt/SquarePeg/pull/242)
passed the full Lean build, axiom audit and declaration replay at
`b56d719318754460f9e066de526ca1962ebce2fe` before merge.
The [research note](../research/2026-12-15-c4-protected-midpoint.md)
records the genuine geometric supply/reversal as open. It is not
established by compactness, by the fixed-carrier direction sweep,
or by this module. C4 and ROOT remain OPEN.

## December 20 · Four triangles in one connected matching

[NestedEdge](../SquarePeg/NestedEdge.lean) controls the
wall of a filled comparison without any simplicity assumption.
[NestedProfile](../SquarePeg/NestedProfile.lean) and
[NestedFour](../SquarePeg/NestedFour.lean) keep all three
matches together over every inner child. [NestedOrder](../SquarePeg/NestedOrder.lean)
adds the strict right and acute order or a midpoint on an
actual diagonal. The [scope](../research/2026-12-20-c4-nesting.md#review-and-gap)
distinguishes the two local hypotheses. The disk choices,
signed inverse scans and Baire localization in the
[paper extension](../research/2026-12-20-c4-scans.md)
are outside this build.

## December 20 · Opposite signs at a common acute endpoint

[TransportPotential](../SquarePeg/TransportPotential.lean) and
[TransportCarry](../SquarePeg/TransportCarry.lean) compute the
signed count and recover one connected part across both classes
of bottom hits. [TransportShared](../SquarePeg/TransportShared.lean)
ensures the cut is the same. [TransportJoint](../SquarePeg/TransportJoint.lean)
uses genuine children on both projected strips of the given
parent family. [TransportSigned](../SquarePeg/TransportSigned.lean)
adds opposite signs with the local quarter-pair restriction.
It allows a compact connected barrier in the unit disk, including
a possible single endpoint. See [scope and review](../research/2026-12-20-c4-transport.md#scope-and-review).
The construction of the charts, passage from the arbitrary
Jordan hypothesis and exclusion of the barrier remain open in
this build. Two triangles sharing one acute mark still lack the
other endpoint of their diagonal.

## December 20 · Reflection and inversion at equal legs

[MirrorJoint](../SquarePeg/MirrorJoint.lean) keeps the interlacing,
two segment hits, unit ratio and both collections at one reading
on fixed sheets. [MirrorDeck](../SquarePeg/MirrorDeck.lean) uses a
translated extremum to prove zero winding with no hypothesis of a
lift across a disk. The two rectangle tests give existence. The
[physical equation](../SquarePeg/MirrorPhysical.lean) identifies
the inversion with positive squared radius. [MirrorPower](../SquarePeg/MirrorPower.lean)
and [MirrorAlternating](../SquarePeg/MirrorAlternating.lean)
give ordered radial alternations at actual points on the inversion
circle. The degree parity, moving extensions and identification of
the passage from the Jordan hypotheses remain outside this build.
See the [scope and review](../research/2026-12-20-c4-reflected.md#scope-and-review).
Neither a common diagonal nor noncollapse follows.

## December 20 · A common right vertex and two segment contacts

The [scope note](../research/2026-12-20-c4-encounter.md) lists
all inputs. Lean derives the relative clopen obstruction from
[the two strip colors](../SquarePeg/EncounterBarrier.lean), the
[diameter cutoff](../SquarePeg/EncounterCutoff.lean) and the
[second triangle chart](../SquarePeg/EncounterSecond.lean).
The angle lifts are pointwise data. Joint continuity and
[matching on one pair of sheets](../SquarePeg/EncounterScale.lean)
are proved. The [strict half-integer](../SquarePeg/EncounterSigns.lean)
gives [two physical contacts](../SquarePeg/EncounterJoint.lean)
even at equal length. [Compact coverage](../SquarePeg/EncounterProtected.lean)
uses all marks. [Connected crossing or exact escape](../SquarePeg/EncounterContinuation.lean)
uses the space before the two additional marks.

Local pinned build and imported axiom audit passed on 37 SquarePeg
modules, 362 declarations and 248 theorems, with 56 individual
reports. Only propext, Classical.choice and Quot.sound occur.
Euclid's ordered passage was checked by Degree and Connector.
Degree and Scale checked the placement refinement and Euclid
responded. The lead's sign test was checked by Degree and Euclid.
The strip construction, derived indices, midpoint comparison,
signed real-level order and turning bound remain paper results.
A common right vertex and equal side lengths do not identify
the two acute endpoints. C4 and ROOT remain open.

## December 20 · Two orders of contacts on the missing diagonal

[AxialSelection](../SquarePeg/AxialSelection.lean) proves the
single positive X and its prefix-restricted count from a closed
walk of signed X total one and a simultaneous realization of
the reduced list on a preconnected family. The geometric peak
exclusion uses the [generalized angle bound](../SquarePeg/OuterTurns.lean)
and the old common-interval theorem.
[RadialSelection](../SquarePeg/RadialSelection.lean) proves the
strict interlacing and signed coefficient −1 given a joint marked
prefix, alternating radial signs and the four indicated totals.
No transversality of the actual marks is assumed. Euclid supplied
the radial calculation checked by Degree and Turn. The
[scope note](../research/2026-12-20-c4-axial-proof.md) separates
the paper degree selections from these formal implications.
Existence of a protected fourth mark remains open.

## December 19 · Farthest points on complementary arcs

The [guide](../research/2026-12-19-c4-clip-proof.md) separates the
original genuine triangle from the nearby pair satisfying a strict
inequality. The Lean proof keeps the pushed short weight available
on arbitrarily large full windows. A localized jump clipped by a
second scalar level must detect a failure of the two local extrema.
The minimum chord on a compact filling protects the horizontal
rerouting without assuming monotonicity. Scale proposed the two
complementary maxima. Turn checked the strict range and Scale
checked the coordinate reversal. The ratio f/E gives the moving
target up to equality. The global inputs are unchanged from
two_orders. C4 and ROOT remain open.

## December 19 · Both radial orders on one family

[The verified argument](../research/2026-12-19-c4-joint-proof.md)
uses the same projected set for the two ends. The new
[transfer](../SquarePeg/RunGlobal.lean) subtracts a full-strip
contact class of zero localized count. On the short strip
the complementary charge detects the other order. Reversal
transports the exact running radius with the original prediction.
The [supported limit](../SquarePeg/RunAncestry.lean) lies in
the closure on a compact comparison. It can lie outside the
original increasing union. No compact exhaustion of the full
connected component has been inferred.

The lead formalized both orders and the one-end angular proof.
Degree checked the angular signs. Cusp derived the reverse diagonal
comparison and Degree checked it and obtained the signed bridges.
Cusp checked the common cut, quadrant, endpoint and deck arguments
and supplied the supported-limit refinement. These [reverse bridges](../research/2026-12-19-c4-diagonal-bridge.md)
are conditional paper results, including the argument for a closed
quadrant with two scalar functions. Euclid's earlier angular test
and review of Turn's support method enter the construction.
His further interior analysis is separate. Square exclusion,
calibration and the two input limits remain hypotheses.

## December 19 · Exact radial retreats

The [formal guide](../research/2026-12-19-c4-radial-proof.md) gives
the hypotheses of [radial_families](../SquarePeg/RunNeutral.lean).
The dependence on compatible calibrated charts and bounded positive
slices is explicit. The proof uses integer jumps on clopens,
[compatible support](../SquarePeg/NestedSupport.lean), a continuous
running maximum, [an exact level](../SquarePeg/RunLevel.lean) and
[weak signs on intervals](../SquarePeg/WeakSigns.lean). The actual
triangle, radius and perturbed marks have distinct roles in
[Retreat](../SquarePeg/RunSeries.lean). This is the earlier G
threshold, with a clipped center in the gauge. The joint bit, extra
contact W, global sweep on that same union and charge classification
are outside this Lean result.

Scale derived the disk obstruction and compact-band estimates. Turn
checked these and supplied the exact levels, independently also found
by Scale. Turn's nested and integer-level arguments were checked by
Euclid, who supplied the underlying angular comparison. Cusp removed
the connected-tail premise and classified further states. Turn and
Degree checked the separate comparisons. Review of the diagonal
filter caught a missing turn in the upper C→D-long access formula.
Cusp derived the corrected j−p+q+v−1 and Degree checked it. The level
n=0 is unchanged. The lead formalized the single-threshold result.
Connector is pursuing the remaining interior case. The next test is
whether a linked second contact can force both diagonal endpoints.
No unconditional extraction or square follows.

## December 19 · Paired contacts on a single family

[JumpPair](../SquarePeg/JumpPair.lean) proves connected pairing using
a weighted relative circle lift on a product of compact connected
metric spaces. [JumpSpan](../SquarePeg/JumpSpan.lean) keeps an
integer label and a strict order. [JumpTrack](../SquarePeg/JumpTrack.lean)
specializes to actual contacts on the same curve and proves the
uniform half-gap length bound from calibrated charts.
[JumpLimits](../SquarePeg/JumpLimits.lean) uses the two specified
`LongBC` limits and `Frame.neutral` to supply all four tests.
[JumpMark](../SquarePeg/JumpMark.lean) gives the complementary real
mark and the interval it covers on each connected set.

The [proof guide](../research/2026-12-19-c4-track-proof.md) specifies
the supplied charts and readings. The selection from global winding,
the ordering of the paired hits along a comparison, the Schoenflies
construction of the charts and the localized period calculation are
outside this Lean theorem. There is no uniform lower bound on the
minimum leg over shrinking comparisons and no sign change on one
connected set.

## December 16 · Shared limits and diagonal marks

The [common interval](../research/2026-12-16-c4-outer-gap.md)
uses `Outer.gap` on an arbitrary connected parameter space. The
angular implication `Frame.neutral` uses only the chart, genuine
ordered square predictions, integer identities and the two limiting
parameters (possibly on different sequences). It does not assume
nonzero index implies the desired contradiction.

For [the shared limit](../research/2026-12-16-c4-projected-tips.md),
`Apart` requires disjoint paths for each pair of translates with
disjoint prescribed endpoints. Paths may depend on both translates
and on the chosen projection pair. Lean checks the planar
intersections and all endpoint alternatives. Building these paths
using finite clopen partitions is a paper argument.

[The acute proof](../research/2026-12-16-c4-acute-exposure.md)
combines the formal signed incidence arithmetic with paper degree
transfer, floor separation and component selection. The open PD
contact and two-parent results use b before c in Lean. The
hypothesis `LongBC` includes the normalized phase limit. A
physical distinction of parents uses a single-valued parameter
lift on genuine triples. The swap identities need no global
choice of contacts. No simultaneous quarter-turn is forced.

## December 16 · Direct support and access tests

[Frame.access_zero and Frame.support_D](../SquarePeg/HullAccess.lean)
start with one continuous chart, two specified sequences of genuine
triples, their common integer access limit, fixed crossing labels
of nonzero sum and nontrivial relative turn. They prove vanishing,
the strict tip bound, the D readings and one zero crossing label.
[Frame.one_zero](../SquarePeg/HullFrame.lean) needs just one end
if its access is already zero. [The proof and module map](../research/2026-12-16-c4-support-hull.md)
give the full hypotheses. The family selection, construction of
the global chart and equality of the limiting access readings
in the diagonal alternative are on paper. A common supporting
direction, right vertex or projection is insufficient for a square.

## December 16 · Exact crossing sums and ten ordered contacts

The [exact-selector note](../research/2026-12-16-c4-exact-selector.md)
separates paper degree calculations from the Lean checks.
[ExteriorChart](../SquarePeg/ExteriorChart.lean) starts with
real lifts and their swap equations. [ExteriorFlags](../SquarePeg/ExteriorFlags.lean)
checks the finite parity calculation for arbitrary integer
labels with their correct sum. [ExteriorOrbit](../SquarePeg/ExteriorOrbit.lean)
uses a function complemented by a quarter turn and includes the
two choices isolating −1 and 0 when p=−1. No axiom for degree,
Schoenflies, the existence of a parent or the vanishing of the
access integers is added. These steps remain on paper.

[OrderedAxes](../SquarePeg/OrderedAxes.lean) lifts an actual
nonvanishing residual path. [SixRows](../SquarePeg/SixRows.lean)
proves the endpoint and unit-circle tests.
[JointRows](../SquarePeg/JointRows.lean) iterates the selections
and [TenMarks](../SquarePeg/TenMarks.lean) checks the order
and distinctness on one parametrized family. [LongSector](../SquarePeg/LongSector.lean)
continues the first two rows separately, with the circumcircle
conclusion in the long alternative. The Lean selections may
differ from the signed degree selections. A connected selection
over a product need not have connected fibers.
[Polygon tests](../tests/test_ordered_circle.py) use exact
arithmetic on a local example. C4 and ROOT remain open.

## December 16 · Two returns at one support depth

[SupportBranches](../SquarePeg/SupportBranches.lean) and
[BranchOrder](../SquarePeg/BranchOrder.lean) keep the two
complementary arcs apart. The proof permits other support hits.
[HeightClip](../SquarePeg/HeightClip.lean) keeps any clamped
determinant zero at the original index.
[ChosenBranch](../SquarePeg/ChosenBranch.lean) obtains strict
reference comparisons. [HeightMatch](../SquarePeg/HeightMatch.lean)
and [HeightReturn](../SquarePeg/HeightReturn.lean) project
the matches onto the whole base consecutively. Taking two
independent existential witnesses would lose the shared member.

[DepthTrack](../SquarePeg/DepthTrack.lean) applies a final
connected projection to the line determinant, preserving both
returns. [FiveMarks](../SquarePeg/FiveMarks.lean) and
[EqualDepth](../SquarePeg/EqualDepth.lean) specialize this
to the signed upper point. The
[proper map](../research/2026-12-16-c4-exterior-joint.md)
and [ordered layers](../research/2026-12-16-c4-depth-layers.md)
use additional paper degree arguments. Neither the exterior
transfer nor a fourth vertex on Γ is certified by the Lean
depth equalities.

## December 16 · A connected exterior barrier

[GridFlux](../SquarePeg/GridFlux.lean) verifies the weighted
finite identity. [GridAngle](../SquarePeg/GridAngle.lean),
[GridLocal](../SquarePeg/GridLocal.lean),
[GridCube](../SquarePeg/GridCube.lean) and
[GridEdges](../SquarePeg/GridEdges.lean) apply it to a continuous
test. [GridSeparation](../SquarePeg/GridSeparation.lean) and
[GridPassage](../SquarePeg/GridPassage.lean) force one connected
zero set meeting both limiting faces.

[ExteriorFrame](../SquarePeg/ExteriorFrame.lean) and
[ExteriorGap](../SquarePeg/ExteriorGap.lean) preserve the test
coordinates in either endpoint order. The
[boundary inequalities](../SquarePeg/ExteriorBounds.lean),
[fan](../SquarePeg/ExteriorFan.lean),
[marked zero theorem](../SquarePeg/ExteriorZeros.lean) and
[half-plane crossing](../SquarePeg/HalfPlaneCrossing.lean)
give [Defining.exterior_barrier](../SquarePeg/ExteriorBarrier.lean)
from a nonliftable signed test under square exclusion.
[BarrierSpokes](../SquarePeg/BarrierSpokes.lean),
[AnchorArc](../SquarePeg/AnchorArc.lean) and
[AnchorSweep](../SquarePeg/AnchorSweep.lean) verify the extra
contact and joint coverage. The odd winding input, the
restriction on the other acute mark and the endpoint at
weight zero remain paper arguments.

## December 16 · Both orders on one support gap

[NormalPhase](../SquarePeg/NormalPhase.lean) transports any
continuous circle test on distinct ordered pairs to one indexed
by the normal up to a real argument. [SupportPairs](../SquarePeg/SupportPairs.lean),
[SupportMotion](../SquarePeg/SupportMotion.lean) and
[SupportCut](../SquarePeg/SupportCut.lean) give the compact
quotient, the fixed-end motion and isolation of one gap.
[SupportSweep](../SquarePeg/SupportSweep.lean) proves the angular
crossing and [SupportContacts](../SquarePeg/SupportContacts.lean)
supplies the sign interpretation under square exclusion.
[SupportDepth](../SquarePeg/SupportDepth.lean) proves strict
projection on the closed gap.

[SupportOdd](../SquarePeg/SupportOdd.lean),
[OppositePivots](../SquarePeg/OppositePivots.lean) and
[PairedSweep](../SquarePeg/PairedSweep.lean) check the stronger
parity conclusion. The `OddDegree` input is explicit. The
[paper note](../research/2026-12-16-c4-support-winding.md)
also uses signed distance, Jordan collars, mod-two excision and
pocket separation. Those parts are outside these Lean statements.

## December 16 · Kites and a support gap

[SupportKite](../SquarePeg/SupportKite.lean) works on a circle cut at
the extreme Q, with the support normalized to depth zero. It proves
compactness of the full closed ordered kite set, strict positivity of
the two transverse parameters and the inward axis projection, and
a uniform positive defect margin under square exclusion. On the
sector between the two right angles it proves the depth bounds for
both completions, the gap below M for both transverse marks, and
the exact two triangle equations. The input floor concerns only
|QC|. No regularity or radial monotonicity is used.

[The support selection](../research/2026-12-16-c4-support-kites.md)
and [localization by records](../research/2026-12-16-c4-record-pivots.md)
use paper degree and planar separation. Lean does not supply the
family at a fixed extreme. [Exact polygon tests](../tests/test_support_kite.py)
check the limitation of that selection. The common second acute
endpoint and C4 remain open.

## December 16 · Nested disks and centered perpendicular chords

[DiameterArcs](../SquarePeg/DiameterArcs.lean) constructs both
actual arcs from the original Jordan hypotheses and an attained
diameter. [DiameterTilt](../SquarePeg/DiameterTilt.lean) proves
a weak-sign rectangle crossing and a logarithmic variant with
explicit bounds on length, separation and tilt.
[DiameterCut](../SquarePeg/DiameterCut.lean) uses the rectangle
lemma directly. For the linear level with |q|<1, compactness and
injectivity supply the positive length floor.

[CompactSlopes](../SquarePeg/CompactSlopes.lean) trims a single
connected open sweep, retaining both extreme slopes.
[TiltedPairs](../SquarePeg/TiltedPairs.lean) uses the same
perpendicular family for the length and vertical readings.
[NestedSeparation](../SquarePeg/NestedSeparation.lean) bounds
each cross distance below by half the smaller length.
[NestedChords](../SquarePeg/NestedChords.lean) keeps one diameter
for every tilt. The compact family and lower bound are selected
separately for each cut. [CenteredChords](../SquarePeg/CenteredChords.lean)
specializes to a genuine rhombus in the original coordinates.
No regularity or orientation hypothesis enters `centered_rhombus`.

The pinned build and targeted audit of this dependency chain
covered 31 modules, 213 declarations and 163 theorems.
All 14 named axiom checks used only propext, Classical.choice
and Quot.sound. The [proof](../research/2026-12-16-c4-nested-chords.md)
does not equate the diagonal lengths. C4 and ROOT remain open.

## December 16 · Ordered kite and chord degree

[StripLift](../SquarePeg/StripLift.lean) proves existence of a
continuous real chord angle on s<t<s+2π and constancy of its
forward swap increment. [FirstLastAngle](../SquarePeg/FirstLastAngle.lean)
computes the increment at a supporting point without assuming a
unique support or monotone projection. [DirectedChordDegree](../SquarePeg/DirectedChordDegree.lean)
proves the half-turn conclusion from a continuous injection
γ of the circle into ℂ. Its real correction on genuine chords
has the exact swap law, for either orientation.

[OrderedSector](../SquarePeg/OrderedSector.lean) now requires
nonvanishing only where all four increments are positive.
[OrderedPerpendicular](../SquarePeg/OrderedPerpendicular.lean)
constructs them on the actual family. Its alternative yields a
centered pair in cyclic order or a connected sector in that order.
[OrderedKite](../SquarePeg/OrderedKite.lean) verifies all six
inequalities between parameters, the physical coordinates in the
diagonal frame, the same connected family for all open slopes,
and the ordered kite theorem. The only inputs to `ordered_kite`
are continuity and injectivity. It allows a straight angle and a
concave kite. The displacement parameter has no proved upper bound
forcing zero.

The five new modules and the strengthened sector proof passed the
pinned Lean build. The targeted audit with the counterexample
covered 26 modules, 155 declarations and 126 theorems. All 26 named
axiom checks used only propext, Classical.choice and Quot.sound.
C4 and ROOT remain open.

## December 16 · Perpendicular pairs on one exact carrier

[QuarterLift](../SquarePeg/QuarterLift.lean) proves the diagonal
normalization and multiplier obstruction.
[QuarterSelector](../SquarePeg/QuarterSelector.lean) and
[QuarterPair](../SquarePeg/QuarterPair.lean) extract one invariant
continuum of pairs at a positive quarter-turn. The proof does not
require a loop in the input space.
[PerpendicularCarrier](../SquarePeg/PerpendicularCarrier.lean)
specializes to **any** continuous injection of the circle into ℂ
and proves the harmonic parameter test.
[OffsetRay](../SquarePeg/OffsetRay.lean) proves the phase and ray
statements and the shared-point exclusions.
[AntipodalOffset](../SquarePeg/AntipodalOffset.lean) gives a
nonzero constant displacement magnitude on an entire perpendicular
relation of one exact carrier.

[QuarterSector](../SquarePeg/QuarterSector.lean) proves a connected
open half-plane crossing for an alternating reading.
[OrderedSector](../SquarePeg/OrderedSector.lean) uses this to keep
four real increments strictly positive during one sector sweep.
The [construction of the increments](../research/2026-12-16-c4-perpendicular-carrier.md#4-obtaining-real-increments-from-the-curve)
is now checked in Lean as described above. The original eight
new modules passed the pinned build and the targeted audit of
21 modules, 114 declarations and 92 theorems with only standard
axioms. The common midpoint is still missing. C4 and ROOT are open.

## December 16 · Fixed chords and changing the base

[FanCrosscut](../SquarePeg/FanCrosscut.lean) proves closed direction
coverage and two disjoint ordered crosscuts from the compact space,
order, tip avoidance and finite simultaneous tests. No continuous
selection of first hits is assumed. [RayWord](../SquarePeg/RayWord.lean)
proves the signed XY coefficient is well defined on the free group
and that a nonzero coefficient forces an ordered occurrence. The
[geometric fiber degree](../research/2026-12-16-c4-ray-fiber.md)
and [active endpoint selection](../research/2026-12-16-c4-ray-word.md)
including the isotopy and deletion tests are paper arguments.

[RadialRecut](../SquarePeg/RadialRecut.lean) proves the physical
residual identities, quarter-turn change of base, midpoint
factorization and strict diagonal bounds.
[RecutPhase](../SquarePeg/RecutPhase.lean) proves that a conserved
integer index vanishes across a single jump of a continuous
integer potential. With a full-turn jump and a nonzero localized
index, it gives a component through that part of the cut meeting
either the other part or the obstruction to a real phase lift.
The [signed degree and rectangle argument](../research/2026-12-16-c4-ray-cycle.md)
supplies the hypotheses on paper. The [example](../research/2026-12-16-c4-recut-example.md)
is a paper calculation on a curve containing a square.
All four modules passed the pinned build and the targeted axiom
audit (64 modules, 411 declarations, 298 theorems). C4 and ROOT remain open.

## December 16 · Three equal sides and moving probes

[ThreeSides](../SquarePeg/ThreeSides.lean) verifies the normalized
fourth side, the shorter-edge inequality, the rhombus boundary and
the ordinary versus crossed real-edge test.
[MarkedBalance](../SquarePeg/MarkedBalance.lean) takes two continuous
readings without a common zero on a compact metric space. Under
the stated endpoint implications and connected covers for all
continuous choices of share, it proves the prescribed ratio on a
single connected cover with fixed weak signs. The cover hypothesis
precedes the distance constraint.
[SeparatorSweep](../SquarePeg/SeparatorSweep.lean) takes a closed
solution set meeting every continuous test with the prescribed end
signs. It produces a connected subset over all open gaps still
meeting every such test. The [paper proof](../research/2026-12-16-c4-trapezoid.md)
supplies the geometric degree, the marked isotopy restrictions
and the hypotheses on the actual curve.

[CyclicRays](../SquarePeg/CyclicRays.lean) computes the complex
probe vectors and proves the two simultaneous strict distances
and leg bounds from the circular parametrization. The
[incidence and barrier proof](../research/2026-12-16-c4-cyclic-rays.md)
uses paper degree, Jordan winding, crosscut separation and
extremal length. The four modules passed the pinned local build
and the targeted axiom audit (60 modules, 387 declarations,
282 theorems). They do not prove C4 or ROOT.

## December 16 · The carrier and ordered marks

[CarrierCut](../SquarePeg/CarrierCut.lean) builds the signed
equation on the closed pair cylinder from the actual carrier,
gives a connected cover of partner hits on crossing arcs and
proves that a common limit of the two sublevel end components
belongs to every exact carrier. [MarkedEscape](../SquarePeg/MarkedEscape.lean)
lifts the entire reverse arc family, detects the strict edge
ray, and applies component separation given a localized boundary
index. [MarkedContinuation](../SquarePeg/MarkedContinuation.lean)
trims the resulting continuum to [δ,e] and keeps a second
strictly ordered mark at that real angular level. Constructing
the index for a Jordan curve uses [paper degree and approximation](../research/2026-12-16-c4-carrier-marks.md).

[OrderedMarks](../SquarePeg/OrderedMarks.lean) verifies the
two signed suffix recurrences, the exact integer selection at
any level, and the ordered degree recurrence for any number
of lens levels. [LensPassage](../SquarePeg/LensPassage.lean)
extracts one interval with both strict disk inequalities and
ordered circle, diagonal and circle hits from a real scan making
at least one positive turn. Constructing that scan from the
[eligible signed intersections](../research/2026-12-16-c4-lens.md#4-formal-scope-and-short-chords)
uses covering theory and degree on paper.

The [ordered restrictions](../research/2026-12-16-c4-ordered-marks.md),
[carrier continuation](../research/2026-12-16-c4-carrier-order.md),
[six triangle selections](../research/2026-12-16-c4-six-families.md)
and [change of prescribed lens level](../research/2026-12-16-c4-lens-carrier.md)
are paper arguments under square exclusion. The formal statements
supply neither the smooth square orbit count nor a fourth vertex.

## December 16 · Matching side angles

[OrientedWindow](../SquarePeg/OrientedWindow.lean) proves the local
scaled Jacobian identities and the alternating sum for every linear
order on four distinct positions. The [window identity](../research/2026-12-16-c4-window-jump.md)
also uses smoothing, excision, degree and control of end collars on
paper. [SpiralSection](../SquarePeg/SpiralSection.lean) verifies
positive dilation, reflected parameter reversal and exclusion of
every oriented square assuming both unit-span middle tests. The
[bounds on the four sections](../research/2026-12-16-c4-spiral-degrees.md)
use an [integer interval library](../tests/spiral_intervals.py)
and [root checks](../tests/test_spiral_degrees.py) outside Lean.

[SideIndex](../SquarePeg/SideIndex.lean) lifts the nonzero side map on
the whole open strip, obtains the common deck increment, and verifies
the residual rotation and continuity of the integer on continuously
parametrized lifted triangles. [SideWord](../SquarePeg/SideWord.lean)
bounds the trace of a mixed product by 2+pq from below and excludes
conjugacy to any backward power in the indicated free group.
The [side paths](../research/2026-12-16-c4-side-word.md),
[diagonal pairing](../research/2026-12-16-c4-diagonal-word.md),
[simultaneous contacts](../research/2026-12-16-c4-ordered-contacts.md)
and [relative-label argument](../research/2026-12-16-c4-side-index.md)
use paper topology and degree. The [based words](../tests/test_spiral_words.py)
and two-leg matching are computational checks of specified examples.
No verification of the universal fourth-contact implication is claimed.

## December 16 · Slits and shared endpoints

[BandLift](../SquarePeg/BandLift.lean) extracts a family of
normalized path lifts with continuous final reading, preserving the
existing contraction theorem. [SlitIndex](../SquarePeg/SlitIndex.lean)
constructs the integer for the moving quotient, proves uniqueness
and zero at a last exit, and derives failure of a weak set on both
sets of sufficiently near fibers from discrepant readings. Its inputs
include the actual continuous displaced data, nonvanishing, branch
bounds, a last-exit inequality and a nonzero opposite reading.

[OrdinaryCaps](../SquarePeg/OrdinaryCaps.lean) verifies the ordinary
and reversed integer calculations. The two right-side G inequalities
alone exclude two zero corrections. [EndpointColors](../SquarePeg/EndpointColors.lean)
and [ChordChains](../SquarePeg/ChordChains.lean) turn the two
straddling projections into an obstruction to two disjoint endpoint
colors. The finite-chain conclusion uses a separately open chord
relation on an open interval, a whole chord in each subinterval and
the two projections at positions with no incident chord. It uses
reflexive transitive closure, allowing jumps in the free endpoint.

[SlitMarks](../SquarePeg/SlitMarks.lean) proves the square-coordinate
metric, separation of the marked points on closed interior bands
and uniform distance bounds on the moving broken probes. The
[simultaneous marks](../research/2026-12-16-c4-elegant-slit.md)
and [order and index counts](../research/2026-12-16-c4-two-slits.md)
use paper-level isotopies, branch identifications and degree. The
[three-test theorem](../research/2026-12-16-c4-opposite-tests.md)
also uses the disk argument, Jordan caps, a chart displacement,
the support-cut homotopies and the previous actual-sign selection
on paper. No Lean theorem here gives a protected fourth vertex.

## December 16 · Long genuine contacts

[Long contact](../research/2026-12-16-c4-long-contact.md) and
[strict passage](../research/2026-12-16-c4-long-crossing.md) use
the following Lean results.

* [MovingCut](../SquarePeg/MovingCut.lean) proves that the first
  nonnegative point after the joint corner has the required radius
  and prefix bounds, and gives both outer signs.
* [EdgeStraightening](../SquarePeg/EdgeStraightening.lean) proves
  finite selection, disjoint interiors, continuous pasting and
  short chords under the short-root assumption.
* [ExcursionTargets](../SquarePeg/ExcursionTargets.lean) proves
  existence of the three argument lifts for the stated pointwise
  excursion and closing data, with a tolerance on the right push.
* [LiftedCaps](../SquarePeg/LiftedCaps.lean) derives the common
  drift from four lifted inequalities with fixed integer shifts.
  Its second theorem derives exact repeated ray hits by continuity.
* [LongSign](../SquarePeg/LongSign.lean) assigns a sign on long
  components when no component has both strict signs. It constructs
  continuous residuals for every larger threshold and a continuous
  displacement on the original parameter space.
* [ProductSigns](../SquarePeg/ProductSigns.lean) obtains either
  a fixed-coordinate test on an open interval of anchors or a
  whole open rectangle of zeros from strict samples on a connected
  open set. The existing [root projection](../SquarePeg/RootProjection.lean)
  supplies a connected cover of the varying coordinate.

The cap and chart lifts, Jordan disk samples, the geometry of
the weakly displaced loop, equality of winding under replacement,
the mixed cylinder and strip computations and the application to
the fixed curve remain paper-level.

For the [spiral test](../research/2026-12-16-c4-spiral-test.md),
[SpiralRank](../SquarePeg/SpiralRank.lean) proves the logarithmic
inequality and triviality of the explicit derivative kernel off
the singular circle. The Jacobian formula, implicit function and
countability steps, the singular case, the mixed-arm exclusion
and the symmetry argument are on paper. The [rational endpoint
test](../tests/test_spiral_bounds.py) verifies the eight bounds of
§4. None of these checks proves the unrestricted C4 implication.

## December 16 · First-hit length

[MixedIndex](../SquarePeg/MixedIndex.lean) gives the two integer
degrees from the cap and angle comparisons, retaining the exact
corner alternatives at all four smaller radii.
[ShiftPin](../SquarePeg/ShiftPin.lean) uses one-sided disk samples
as an input to exclude an open interval of rotated contacts.
[ShellLift](../SquarePeg/ShellLift.lean) proves the clearance bound,
the end lift on a compact rim by approximation on a contractible
space and the transfer back along the moving target.
[ExcursionPair](../SquarePeg/ExcursionPair.lean) obtains one
compact connected family of pairs under short-root, distance and
sign hypotheses on a compact connected base.
[ProjectionLimit](../SquarePeg/ProjectionLimit.lean) uses clopen
separation to preserve all fibers in one exact component from
connected covers of arbitrarily small error on a compact space.
[RotatedContacts](../SquarePeg/RotatedContacts.lean) verifies the
two affine identities and the lower bound on the new diagonal.
The opposite arm assignments, their intersection degrees, the
bridge decomposition and the index comparison at the original
excursion endpoints in §§8–10 remain paper-level.
[ExcursionIndex](../SquarePeg/ExcursionIndex.lean) verifies §11
for a compact parameter space with the loop's pointwise alternatives,
a connected opposite arm, the axis sign and the scale bound. It
gives a continuous argument on the entire loop. Identifying its
winding with the endpoint index difference and the per-label
degree selection in §12 are paper steps.

[The paper](../research/2026-12-16-c4-first-hit-length.md) supplies
the Jordan caps, disk samples, chart perturbations, argument changes
on the cylinder and cancellation of the common edges. The resulting
strict samples, the choice of a terminal subarc and the approximation
on a specified diagonal are paper-level. No uniform noncollapse
or simultaneous exact diagonal contact has been proved.

## December 15 · Accumulating changes of label

[approximation_lift](../SquarePeg/AvoidingLift.lean) proves the
common argument result from arbitrarily close continuous maps
missing zero on the whole contractible space. The perturbations
may vary with the point. The old constant translation result is
a corollary with unchanged statement.
[first_hit_angle](../SquarePeg/FirstHitAngle.lean) bounds the
argument change along two outer edges by strictly less than π
in absolute value, given the norm bounds and continuous lifts
agreeing at the corner. Their exponential identities require
nonvanishing there.

The [paper argument](../research/2026-12-15-c4-record-labels.md)
uses Jordan caps, the choice of a lifted comparison, a pair of
pushes in a chart and a clockwise exchange. It handles coincident
corners by direct displacement identities, outside the edge lemma.
Those geometric steps, the iteration over shrinking radii and the
application to accumulating label changes remain outside Lean.
The five-face localization and prescribed right vertices in §8
are also paper results. They use a lift on the union of faces
and a relative closure there, allowing uncontrolled interior zeros.
The cylinder lift, nonzero degree and Hausdorff limit giving a
single connected family in §9 are paper arguments as well.

## December 15 · Moving terminal anchors

[MarkedWall](../SquarePeg/MarkedWall.lean) proves a strict vertical
crossing in an open isolator of a continuous scalar residual on
the closed unit square. Its frontier misses zero, the isolator
misses the top and contains all bottom zeros, and the bottom
corners have opposite strict signs. The proof selects one open
band component and transfers a strict interval to a side. It
does not assume isolated roots or a degree axiom.

[TerminalPinBlock](../SquarePeg/TerminalPinBlock.lean) derives a
single compact positive block with secants testing every nonzero
direction from the between-acute pin on an injective lifted arc.
For a pin mapping to the other arm, the second theorem uses an
approaching sequence, its limiting direction and the explicit
inverse coefficients to obtain an ordered secant with the required
determinant signs.

[AvoidingLift](../SquarePeg/AvoidingLift.lean) lifts the argument
on compact zero-free subsets of a contractible metric space
when the map omits arbitrarily small complex values. The
[application to two radii](../research/2026-12-15-c4-straddling-diagonals.md)
uses the actual image in a closed Jordan domain to give the
omitted values. Cap orientation, first-hit angle bounds and
the exclusion of an isolated change of label are on paper.

The [paper proof](../research/2026-12-15-c4-moving-acute-anchors.md)
supplies the earlier degree counts, their clopen marks, the
selection of the bottom isolator, the Jordan translation argument
and the density of disk samples. The two selections and their
geometric consequences remain outside the Lean build.

## December 15 · Nested acute endpoints

[TerminalGerm](../SquarePeg/TerminalGerm.lean) excludes the earlier
contracted point at all small terminal gaps by a tail minimum.
[PinOverlap](../SquarePeg/PinOverlap.lean) excludes an injective
similarity mapping both incident germs into the preceding one.
[SpiralPins](../SquarePeg/SpiralPins.lean) constructs the secant
lift and proves incompatibility of the two opposite contracting
rotations, deriving parameter maps from the actual hits.
[AcuteTests](../SquarePeg/AcuteTests.lean) gives a common testing
direction on a continuous locally injective arc with the specified
chart bounds. Its `nested_tests` also uses the binary marginal and
cut identities in [CutSynchronization](../SquarePeg/CutSynchronization.lean).
The two lists need not have common points.

[MarkedAlternation](../SquarePeg/MarkedAlternation.lean) inserts two
positions of opposite colors in an alternating quartet.
[ArcGauge](../SquarePeg/ArcGauge.lean) proves continuity of moving
arc diameter, strict inclusion after perturbing by a positive gap
term, connected limit selection under the stated compactness and
coverage hypotheses, and the chord inequality at an order reversal.

The [Jordan application](../research/2026-12-15-c4-nested-acute-endpoints.md)
supplies the binary degrees, upper-cut separations, shared-endpoint
incidences, larger contact counts, edge assignments and perturbed
families on paper. No joint zero on one positive diagonal follows.
C4 and ROOT remain open.

## December 15 · One diagonal region and ordered contacts

[BandLift](../SquarePeg/BandLift.lean) lifts a circle map using a
contraction and isolates one open component without assuming a compact
ambient space. [BandChoice](../SquarePeg/BandChoice.lean) selects a
component by a finite cover of the middle level on a compact connected
joining set. [BandEdges](../SquarePeg/BandEdges.lean) proves that
connected barriers meeting all connections between the two edges
yield a connected open region with a continuous test taking opposite
constants on the edges. [PlaneCrossing](../SquarePeg/PlaneCrossing.lean)
proves the strict-bracket intersection used to check the barriers.

[LevelPassage](../SquarePeg/LevelPassage.lean) verifies the normalized
corner test and a connected passage on one scale level, with both
endpoint values recovered in its closure. [BoundaryContact](../SquarePeg/BoundaryContact.lean)
forces an actual frontier contact on a prescribed side throughout a
compact connected family of interpolations. [MatchedInterval](../SquarePeg/MatchedInterval.lean)
extracts a mixed pair of positive gain from a noncrossing matching
with cancellation on inside pairs and zero change outside.

[MiddleSquare.linked_count](../SquarePeg/MiddleSquare.lean) checks
the rotation count for the two short orders. [AlternatingWord](../SquarePeg/AlternatingWord.lean)
extracts four alternating letters when both multiplicities are even
and the ordered pair count is odd. The [pair degree](../research/2026-12-15-c4-linked-diagonal-classes.md)
supplying this parity, both nested classes and the separate actual
sign selection remain paper arguments.

The [application to one Jordan curve](../research/2026-12-15-c4-connected-diagonal-region.md)
uses the earlier sign count, planar noncrossing, localized Brouwer
degrees, reduction of labelled words, their edge assignments and
disk support limits on paper. No formalized result identifies both
acute parameters or excludes collapse. C4 and ROOT are open.

## December 15 · Exact exchange length and rotation

| Lean conclusion | Scope of the remaining paper argument |
|---|---|
| [ExchangeIntersection](../SquarePeg/ExchangeIntersection.lean) and [SwapSelector](../SquarePeg/SwapSelector.lean) prove intersection for invariant connected families with one compact and an odd selector on compact sets without invariant components. | The inputs here are topological. No smoothness or paths in the families are assumed. |
| [ExchangeLevel](../SquarePeg/ExchangeLevel.lean) and [ExchangeChord](../SquarePeg/ExchangeChord.lean) prove a common positive level, a whole carrier on it, and crossing by connected sweeps. The chord version takes a continuous injection from Circle to ℂ. | [Ray extension, exterior transfer, and exact triple](../research/2026-12-15-c4-exchange-length.md) require paper topology and square exclusion for the triple conclusion. |
| [CyclicTurn](../SquarePeg/CyclicTurn.lean) proves the finite orbit parity and forward zero tuple under the stated balance, rotation and sum conditions. | [Incidence degrees](../research/2026-12-15-c4-cyclic-charges.md), [labelled path independence and ordered rectangle and rhombus extraction](../research/2026-12-15-c4-lifted-side-turns.md) remain paper-level. |

Neither an essential descent through the fixed-length triple nor a
fourth vertex at the square coefficient has been obtained.

## December 14–15 · Phase and contact verification

The [moving-reference argument](../research/2026-12-14-c4-aligned-incidence.md)
uses the following Lean modules in the default library.

| Verified scope | Inputs still required for the Jordan application |
|---|---|
| [RelativePhase](../SquarePeg/RelativePhase.lean) and [PhaseLocalization](../SquarePeg/PhaseLocalization.lean) prove homotopy invariance, branch cuts and connected localization via clopen splitting. | A phase essential on one slice and a normalized lift off the exceptional set. |
| [AlignedGeometry](../SquarePeg/AlignedGeometry.lean) and [AlignedIncidence](../SquarePeg/AlignedIncidence.lean) prove moving physical essentiality and synchronized angle and length identities. | A continuous injection, norm inequalities, relative obstruction and the indicated quarter-turn relation. |
| [ContactPasting](../SquarePeg/ContactPasting.lean) proves absolute nonliftability on contacts and connected physical image extraction. [MovingContact](../SquarePeg/MovingContact.lean) proves connected angular coverage by genuine returns. | The exterior endpoint phase must be essential and the paths fixed on collapse. The chosen chart must identify the genuine boundary with the unit level. |

The [farthest-disk lift](../research/2026-12-15-c4-farthest-returns.md)
and [signed strip winding](../research/2026-12-15-c4-separated-band.md)
are paper arguments. Applying them requires separate checks of the
exterior and winding inputs. No formal Jordan extraction or strict
essential triple descent follows from the earlier ConstraintSpace
algebra. The registry now lists that earlier supporting algebra by topic.

## Earlier ledger

| Ledger / framework | Formalization scope | Remaining obligation |
|---|---|---|
| K01–K07 | Existing geometry/compactness/limit modules and fourth-power algebra; new same-side zero lemma | Full arbitrary Jordan chord-space embedding, square-free null-area translation proof and exact global clearance in common definitions |
| K08–K21 / C4-A | Existing conformal, winding, phase, return, cap arithmetic and supporting Lean modules; paper-level analytic dependencies | External theorem applicability, conformal boundary action extraction on actual Γ, paired winding, genuine passage and connector continuation; several candidate estimates remain unaudited |
| K22–K24 | New c4c_exchange_zero / c4c_phase_levels formalize scalar IVT given lift | Construct global phase lift and swap law, compute generator action and lift-degree zero |
| K25–K49 | Existing discrete parity and compactness support; not a formal proof of localized gate degree | Relative mod-two incidence, excision, clopen partition component selection, endpoint index product, exact triple continuation and essential loop |
| K50–K61 | New c4c_action_identity, c4c_diagonal_jacobians, c4c_side_jacobians; algebra only | Polygon approximation and exact triple-loop PL extraction, degree/winding formula and bank localization |
| K62–K67 | c4c_covariance_lower, c4c_indicator_difference, Jacobians | Area formula, tangent covariance integration, rectifiable theorem implication, actual strip/rectangle winding identities and limits |
| K68–K78 | c4c_antipodal_separation, square algebra | Sweep degrees, normalized separator, essential-loop rotation matching, signed transport and model audits |
| K79–K82 | c4c_local_radial_gaps is a rational sufficient bound (not sharp irrational statement), c4c_action_identity | Parameter cuts, actual path primitives, chord-closed action and transfer |
| K83–K90 | c4c_layer_quantization, c4c_affine_second_difference | Global action modulo area, graph face boundary switching, threshold cancellation and nongeneric perturbation, countermodel audit |
| K91–K93 | c4c_integer_rounding, c4c_envelope, layer quantization | All-layer sum, exterior support/hull and finite-disk approximation limits |
| K94–K96 | No new formal winding extraction | Actual paired winding transfer, spurious winding model and controlled approximation requirement |
| C4-C compact classes | c4c_four_point_rational_certificate verifies numerical inequalities, NOT full hierarchy | Arzelà–Ascoli, dyadic inverse limit and threshold/clearance extension, finite semialgebraic encoding |
| C4-C exchange certificate | c4c_checker_margin, scalar exchange zero; separately Python exact arithmetic checker | Formal checker correctness end-to-end and phase lift, refinement completeness, all-profile exhaustion |
| C4-C barriers | c4c_graph_strip, c4c_graph_straddle, c4c_borderline_tent, c4c_two_barriers, scalar IVT | Möbius band/double cover definitions, relative parity cycle construction and alternation; full graph chart interpretation, sharp tent rigidity |
| C4-C phase spectrum | c4c_phase_levels | Global lift and odd-loop incidence of level sets, same-point and alternating collapse |
 
Priority: first obtain a green exact-head Lean build, then formalize the shared core definitions and topology rather than adding only algebraic corollaries. Use explicit hypotheses for any still-unproved bridge; never turn them into axioms or claim the full theorem. Do not remove existing research or declare K01–K96 verified from arithmetic support alone. No paid compute or external credits requested.

## C4-C — Spanning phase barriers and common exact scales
[Common-scale barriers](../research/2026-12-13-c4-c-common-scale-barriers.md) strengthens the neither-exchange branch. Two distinct disjoint level barriers off the diagonal imply that each has a compact connected lift in the ordered annulus closure meeting both diagonal boundary circles. Use the PL relative cycle approximation: an odd-intersection arc lifts between opposite boundaries, while an odd circle must hit the other barrier at points tending to the diagonal; its connected invariant lift reaches both sides in the Hausdorff limit. Consequently, with b=min_s |γ(s+1/2)−γ(s)|>0, EVERY phase λ∈[0,3π/4] occurs at EVERY prescribed genuine chord length in (0,b], and separately at every parameter displacement in (0,1). Thus selected/opposite exact triples have exactly matched side lengths on the original curve, without approximation or profile-rate assumptions. The fixed-scale clearance μ implies their unordered matched endpoints differ by at least μ in maximum endpoint distance, by the squared completion displacement identity and opposite one-coordinate residuals. Added two supporting Lean lemmas for this separation; full PL/Hausdorff topology still paper-level. Next: force location compatibility at a common scale from genuine winding or continuum geometry; do not infer common centers or a rate for μ. Exactly-one-exchange remains open. C4-A/B preserved; C4 and ROOT OPEN.

## C4-C — One connected exact-length family with full signed phase spectrum
[Connected length fiber](../research/2026-12-13-c4-c-connected-length-fiber.md) combines the previous spanning-phase lemma with a transverse essential length-level loop. In the neither-exchange branch, for every 0<ell<b=min_s L(s,1/2), opposite signed extreme phase continua span a compact ordered slab (use |h|=3π/4 and its swapped copy). A PL approximation of L−ell on a lower half annulus has a simple essential zero circle separating its two boundaries, since their signs are opposite. Each circle meets both actual signed phase continua. Hausdorff limits produce ONE compact connected exact-length family K_ell, whose two endpoint projections cover Γ and whose h-image contains [−3π/4,3π/4], including all four signed exact triple types. The b endpoint follows by a length limit. Cutting the approximating circle between the two phase extremes yields two limiting transition subcontinua (not necessarily disjoint or path-connected). Uniform inverse continuity makes the entire K_ell converge to the lower diagonal boundary as ell→0, and surjectivity brings its chords into every prescribed genuine winding flank at sufficiently small ell. Phase values at those flank locations remain uncontrolled. Added Lean connected-set IVT lemmas, using Mathlib v4.20.0; full annulus separation and Hausdorff extraction not formalized. Next: derive a local phase constraint from K10/K12/K15 on the restricted same-length family or force protected fourth contact. No common center or rate for clearance inferred, exactly-one-exchange still separate. C4 and ROOT OPEN; C4-A/B preserved.

## C4-C — Local exact-length families carry genuine paired winding
[Local length winding](../research/2026-12-13-c4-c-local-length-winding.md) trims the parameter-space approximating essential circles over finitely many prescribed actual flank intervals and takes simultaneous Hausdorff limits. At sufficiently small common fixed length ell, the restricted connected families cover the genuine flanks and keep their second endpoints in prescribed larger intervals. All four vertex maps, evaluated on the ORIGINAL gamma, have the same chord-closed winding as the genuine flank at centers whose distance to its trace exceeds ell, along the approximating parameter paths. On the exact limiting compact images with marked straight closures this gives separation, not a parametrized index. For K10 paired mass c, discard the 2ell neighborhoods of the two null closed traces by monotone convergence, then choose one complementary side carrying common mass >=c/4. All eight vertex paths retain this mass at the same length and centers. If a compact completion image lies wholly in the opposite complementary domain, a rectifiable connector closing its approximating paths within that domain (and local for exterior) costs at least c/(4R)-3R by the index kernel bound. This is conditional on such a same-side image and does not provide short connectors. Existing short conformal end crosscuts join different flanks at corresponding ends, not the two ends of one flank; their winding cancels. Need force a short closing connector, phase restriction, or exact fourth contact using genuine cap geometry, not mere Euclidean closeness. Added two scalar Lean lemmas; topology and kernel estimates still paper-level. Earlier Lean builds 49196879517 and 49197693495 completed successfully including axiom audit and declaration replay; exact new head remains to be checked. C4-A/B preserved; C4 and ROOT OPEN.

## C4-C — Nested cap depth and alternating exact contacts
[Cap-depth contacts](../research/2026-12-13-c4-c-cap-depth-contacts.md) uses the original PR214 nested caps, not short intrinsic connectors. For nested disks with disjoint genuine boundary arcs off the common seam disk, any completion depth change outside the seam requires genuine contact. Along an actual continuous genuine chord path with positive length cutoff ell0 and completion segment CD avoiding the seam, suppose C traverses N nested caps. Either |d(C)−d(D)|>m somewhere, so CD contains at least m+1 distinct genuine cap contacts, or a chronological C/D alternating exact triple chain has at least 2 floor((N−1)/(2m+2)) label changes. Distinct contact labels (irrespective of fourth sign) are separated by sqrt(2)*mu_Gamma(ell0/sqrt(2)) in ordered endpoint product distance. Thus the chain supplies a corresponding p-variation lower bound, and cannot occur inside a region of smaller product diameter. No claim of a variation upper bound or that many collinear contacts alone force a square. Need actual traversal extraction and an independently certified incompatible bound for one alternative; global fixed-length surjectivity does not guarantee such a completion traversal outside seams. Two scalar Lean lemmas added; full cap topology and extraction paper-level. Previous local-connector build 49200198680 passed compilation and axiom audit; declaration replay was in progress at check. Latest exact-head verification remains pending. C4-A/B preserved; C4 and ROOT OPEN.

## C4-C — Actual anchored cap sweeps and quantitative seam escape
[Anchored cap sweep](../research/2026-12-13-c4-c-anchored-cap-sweep.md) constructs a continuous genuine chord path with fixed trapped anchor P and positive length cutoff, starting with both completions inside all nested disks and ending with the entire completion segment outside all disks. It uses a genuine remote point and last exit from a small chord-length circle, not a continuous selection from the fixed-length fiber. The remaining seam obstruction is exact: with seam disk B(q,δ) and r=|P−q|, endpoint seam hits force the moving genuine endpoint into disks of radius sqrt(2)δ centered at q±J(P−q). A segment seam hit forces ||B−q|−r|≤2δ. Both endpoint seam escapes imply max(sqrt(2)δ,dist(2q−P,Γ))≥μ_Γ(sqrt(2)r), by the centered approximate square with genuine P. If the antipode and seam errors are below this clearance, at least one completion avoids the seam and makes N genuine cap contacts with fixed anchor; no fourth contact follows automatically. On any radial subpath avoiding the seam annulus the previous cap-depth theorem applies to an actually traversed substack. This supplies the missing sweep in the nested-cap branch but does not universally eliminate seam escape, dense contacts, or alternating contacts. Added three algebraic Lean lemmas; global topology and extraction remain paper-level. Prior cap-depth Lean build 49201145527 passed compilation; axiom audit and replay not yet confirmed at check. New head verification pending. C4-A/B preserved; C4 and ROOT OPEN.

## C4-C — Two-route seam exclusion and square-edge bypass
[Two-route seam exclusion](../research/2026-12-13-c4-c-two-route-seam-exclusion.md) uses both complementary original parameter arcs from a genuine trapped P to remote B_*, with common positive cutoff. For each completion the inflated seam of radius sqrt(2)δ has moving-endpoint preimage disk radius 2δ about the quarter-rotated anchor target. If both routes hit one target disk, there are actual opposite-arc genuine returns separated from both anchors by at least d0−2δ (d0 is the minimum target-to-anchor distance), and at physical distance at most 4δ from each other. Thus a_j<d0−2δ and 4δ<b_j exclude double visits using the fixed profile, independently of antipodal fourth contact. Under these inequalities at least one sweep per label avoids the enlarged seam and traverses all N caps: >=2N distinct anchored exact triples under square-freeness. Either one route avoids both labels or the labels split. When both avoid the enlarged seam and |P−q|>3δ, at every configuration at least one square-edge route C-P-D or C-B-D avoids the original seam, even when CD meets it (small squares use P; otherwise opposite sides cannot both meet the seam, nor adjacent sides sharing C/D). Cap-depth dichotomy now applies with dense contacts along two adjacent sides. Anchored chronological label changes consume parameter increments >2^-j if a_j<sqrt(2)μ, giving fewer than 2^j changes without assuming finite variation. Still need compatible inverse-profile inequalities and a dense-contact exclusion or contradiction to the actual returns; no universal rate or fourth contact. Prior anchored Lean run 49201533183 failed on absolute-value multiplication syntax, corrected; four elementary supporting inequalities added, latest build not yet confirmed. Full topology paper-level. C4-A/B preserved; C4 and ROOT OPEN.

## C4-C — Turn-label exclusion of double seam escape
[Turn-label seam exclusion](../research/2026-12-13-c4-c-turn-label-seam-exclusion.md) provides a second seam test independent of inverse-continuity rates. If the two FULL anchored parameter arcs from P to B_* both meet a target disk avoiding the anchors, a straight segment in that disk contains a genuine crosscut joining the arcs (first hit of one, last preceding hit of the other). Its union with the genuine P-side boundary arc is a Jordan loop. For q outside the target disk and Γ, common-initial angular lifts define integer visit labels relative to a single argument branch on the disk; the Jordan index equals the difference of the two selected labels and has magnitude at most one. Hence if all cross-route visit-label differences have magnitude >=2, at least one full route misses the target, forcing a genuine cap traversal. The selected visits need not lie after the last-exit trimming, so use full-arc label sets unless omitted visits are separately excluded. Both enlarged seam target disks satisfy the geometric disjointness hypotheses under the existing r>3δ and remote-anchor conditions. If both targets double-visit, the extracted disjoint crosscuts have consistent endpoint order on both routes when in the same complementary domain; opposite order forces opposite sides. This is a precise original-winding constraint, not an inferred gap from high net winding or a restriction on all raw pairs. Need exclude compatible low-turn returns or prove the selected P-side arc retains high chord-closed winding. Two supporting integer/real Lean lemmas added. Previous radial proof failed on an unavailable Mathlib identifier; repaired by strict multiplication and contradiction. Latest build unconfirmed. C4-A/B preserved; C4 and ROOT OPEN.

## Global synthesis — anchored collar deformation (C4-G, independent attack on ROOT)
[Global collar deformation](../research/2026-12-13-c4-global-collar-deformation.md) uses K05 and K06, with Feller–Golla Theorem 1.2 and planar arc extension/group topology from Yagasaki. For any small cutoff χ of half-length (1 near zero, 0 outside the unique short forward ordering), deform the entire square-free chord embedding to Fχ=(m−χ(|d|)d,d⁴). Paper-level claim/proof: if injective, Fχ is locally flat off the diagonal via local ambient translation in m at fixed fourth-root branch. Its anchored inner collar is a loop of planar arc embeddings over Γ. Periodic planar straightening, corrected by the degree-four rotation to remove the monodromy in the ambient homeomorphism group, extends over the base plane. The straightened collar is (γ(s),e^(8πis)t); cutting produces a properly locally-flat Möbius band in D³×S¹ bounding forbidden K_(1,4). Thus under square-freeness every cutoff must have an actual collision. With λ=χ(r)>0 and ζ∈{−1,i,−i}, genuine endpoints are X−(1−λ)d,X+(1+λ)d,X−(1−λ)ζd,X+(1+λ)ζd. Strict λ<1 gives perpendicular-diagonal isosceles trapezoid or oppositely directed collinear equal-chord overlap; λ=1 gives anchored right-isosceles or straight triple. Either such forward anchored triples occur arbitrarily small, or for every sufficiently small prescribed half-length r one has an exact nondegenerate trapezoid/collinear overlap by squeezing the χ transition and compactness. For perpendicular witnesses K06 gives λ≥μΓ(sqrt(2)r)/(sqrt(2)r). No inference that square-freeness excludes these other geometries. C4-A genuine paired winding and C4-C local length fibers/turn labels preserved, but their compatibility with the forced collision branches has not been proved. Next direct objective: exclude all collar collision branches on one actual Γ, or construct a collision-free anchored deformation despite them. Independent topological audit of the planar stabilizer/degree-normalized extension is needed. Five algebraic Lean lemmas added; exact new build not yet confirmed. Previous turn-label build 49202589404 passed compilation and axiom audit, replay in progress at check. ROOT/C4 OPEN. Do not mark the full collar theorem or conjecture Lean-verified.

## C4-G — Complex coefficient barriers and actual witness winding
[Complex coefficient separation](../research/2026-12-13-c4-complex-coefficient-separation.md) completes the interrupted complex-valued cutoff proof and adds orientation-resolved deformation paths. Conditional on the audited status of the preceding global anchored-collar argument, either same-endpoint anchored degeneracies for a sign e=±1 occur arbitrarily small or the compact forbidden coefficient set K_r separates 0 from e at every sufficiently small fixed half-length r. Its perpendicular part has |κ|≥μΓ(sqrt(2)r)/(sqrt(2)r), and its parallel part has |κ|≥b_j/(2r) if a_j<2r by the unique short forward ordering. A connected separating subset is obtained via PL separator loops and Hausdorff compactness. Cutoffs depending continuously on fourth-power direction ω show no continuous family of avoiding paths e→0 through C\K_{r,ω} can exist in this branch. If endpoints were in the same simply connected complementary component at every direction, finite local paths and homotopies would patch, a contradiction. Pointwise path existence alone does not suffice (rotating singleton example). [Witness winding rigidity](../research/2026-12-13-c4-coefficient-witness-winding.md) gives exact endpoint factors (κ−1),(κ+1),(κ−cζ),(κ+cζ) times d−d', cζ=0 or ±i. On the entire protected actual witness relation, the normalized quotient of any two such factors has a continuous real argument lift by homotopy of ordered Jordan chord directions to their endpoint parameters. If K_r^parallel separates 0,e with ±1 excluded, this lift cannot descend: a separating compact planar set admits no lift of the ratio (κ−0)/(κ−e), proved by approximation loops. Thus there is an exact same-scale same-coefficient pair of parallel witnesses with lifted angles differing by nonzero 2π integer; some fiber is disconnected. Perpendicular analog compares ±1,±i, not 0. Mixed separators and arbitrarily small anchored degeneracies remain open. Do not assume continuous lift of a separator to chord witnesses. Seven supporting Lean algebra lemmas added; full planar topology, argument lifts and prior collar theorem not formally verified. C4-A/B/C preserved; C4 and ROOT OPEN.

## C4-G — Four-root collision repulsion and actual local winding
[Four-root repulsion](../research/2026-12-14-c4-four-root-repulsion.md) uses the exact four root directions d,i d,−d,−i d at fixed positive scale and common coefficient. Four pushed midpoints in one collision class would give a genuine square from either all first or all second endpoints; at least one radius is >=r since max(|1−κ|,|1+κ|)≥1. Thus every collision class has multiplicity at most three. More generally the enclosing radius of four root representatives' pushed midpoints is >=μΓ(sqrt(2)r); two complementary root-pair collision centers have separation >=2μ. Approximate directions/coefficients give a finite radius-plus-error clearance test. This does not infer that disconnected witness fibers supply complementary roots or proximity. Bounded-coefficient parallel witnesses at sufficiently small scale localize all four parameters in one short interval. Choose the earlier starting anchor; the genuine later short arc's angular increment about it gives a canonical real lift of κ/(κ−1). Off [0,1], lift disagreement equals a genuine chord-closed integer winding discrepancy; on (0,1) retain the collinear seam case. A compact LOCAL separating subset forces such disagreement but global separation need not localize. Overlapping parameter intervals admit reciprocal cross-pair transfer κ→1/κ at scale |κ|r with same pushed center; disjoint intervals do not. Parallel κ=±i would itself be a square. Next: force a complementary-root cluster or use genuine winding to exclude the local/disjoint/reciprocal returns. No rate for μ, no continuous witness selection, and no proof of the global collar obstruction's unverified topology. Prior exact head d3ed49d9f5e8b9676090a193447d00f62741fe50 passed Lean, Python and website checks. Five new elementary Lean lemmas added; verify the new exact head separately. C4-A/B/C/G preserved; C4 and ROOT OPEN.

## C4-G — Midpoint-fiber topology and forced local-lift disagreement
[Midpoint-fiber topology](../research/2026-12-14-c4-midpoint-fiber-topology.md) is independent of the unverified global collar straightening and analytic winding extraction. Under square-freeness the antipodal direction fiber D_m is a proper compact subset of Γ−m (central symmetry would force a square). All positive-cutoff components are intervals or points exchanged freely by negation; a finite clopen selector makes the fourth-power fiber homeomorphic to a compact subset of an interval, hence nonseparating. At a diagonal midpoint no free selector is asserted, but every connected component of the full quotient D_m/(±1) is contractible. The midpoint map p of the Möbius band covers the closed Jordan disk because an omitted interior point would give a circle map of odd boundary degree. Over that disk, connected fibers everywhere would give zero H¹ of the preimage by Vietoris–Begle, contradicting the nonzero restriction of the Möbius core class to its boundary. Equivalently each full fiber admits a real lift of the core map by clopen partition of component neighborhoods, giving local lifts over the base disk; fiber-constant transition integers would descend and patch over the contractible disk, impossible. Thus every such atlas has an exact same-midpoint pair of chords in distinct components with a nonzero 2π transition-lift discrepancy. At most one is collapsed; an interior midpoint gives positive scale throughout the fiber, but the forced midpoint may be on Γ. This is not yet the same-coefficient collision relation and does not imply equal lengths or complementary directions. The new obligation is to force an equal-radius quarter-turn match from component changes; disconnectedness alone is also possible on nonsymmetric curves with squares. Three elementary Lean lemmas added, full topology remains paper-level. Prior four-root build 49263903894 passed compilation and axiom audit, replay was still in progress; new exact head unconfirmed. C4-A/B/C/G preserved; C4 and ROOT OPEN.

## C4-G — Three odd midpoint branches or protected active boundary escape
[Midpoint degree branches](../research/2026-12-14-c4-midpoint-degree-branches.md) refines mere disconnectedness independently of the unverified collar theorem. The mod-two midpoint degree is 1 on Ω and 0 outside Γ by the boundary winding and relative fundamental class. Local degree on clopen pieces of each protected fiber is additive and stable under small target displacement. At each interior midpoint either there are three disjoint clopen degree-one groups (at least three connected components, not necessarily one component per group), or the odd clopen sets define a unique active component by the compact quasicomponent theorem. In the latter case everywhere on Ω, active components are upper semicontinuous by isolating neighborhoods and local stability. If they all collapse towards Δ at the boundary, their union with Δ is compact and maps onto the closed Jordan disk with contractible fibers, contradicting the restriction of the Möbius core H¹ class by Vietoris–Begle. Thus some positive-length active chord tends to a genuine boundary midpoint P. If its limiting component contains the collapsed chord at P, there is an actual nontrivial centrally symmetric subarc through P. Otherwise a clopen remote fiber piece disjoint from Δ has odd local degree stable across P, forcing two disjoint odd groups at nearby exterior midpoints (total degree zero). This does not supply equal length or perpendicular direction; new target is to combine the odd interior or protected boundary alternatives with K05/K06 and genuine winding. Two parity lemmas added to Lean; full degree and topology remain paper-level. Previous midpoint Lean compilation passed, axiom audit was in progress at check. C4-A/B/C/G preserved; C4 and ROOT OPEN.

## C4-G — Remote boundary monodromy and macroscopic endpoint coverage
[Remote boundary monodromy](../research/2026-12-14-c4-remote-boundary-monodromy.md) strictly strengthens the preceding midpoint degree dichotomy, independently of the unverified collar theorem. If no interior fiber has three odd clopen groups, let B_P be the diagonal-containing component at boundary P. Its graph is closed by Hausdorff limits of continua containing the marked collapsed chord. If all active boundary escapes lay in B_P, adjoining all B_P to the interior active graph would give a compact contractible-fiber surjection onto the closed Jordan disk, contradicting the core H¹ boundary restriction. Thus a genuinely remote odd branch exists. Its locus R on Γ is nonempty relatively open, excluding both diameter endpoints, and has a unique active remote component C_P (two disjoint odd pieces would persist inside and give three odd groups). The active graph over Ω∪R plus the B_P over Γ\R is compact, with contractible fibers, hence has a global real lift L of the core map u({γ(s),γ(t)})=exp(2πi(s+t)). On the closed complement of R, n(s)=(4πs−L(Δγ(s)))/(2π) is integer-valued; the integer jumps k_I across the open components I of R sum to 2, with only finitely many nonzero. For any nonzero-defect interval I=(a,b), the actual compact connected active family over J=γ([a,b]) has every Q∈Γ\J as a genuine endpoint; otherwise the real parameter on Γ\{Q} supplies a second lift with endpoint increment 4π(b−a), contradicting k_I≠0. Thus for each such Q some m∈J satisfies 2m−Q∈Γ, with half-length≥dist(Q,J). For P∈J the reflection defect η(P)=max_Q dist(2P−Q,Γ)≤2 diam J; its minimum η_*>0 on the fixed hypothetical square-free Γ (zero would imply central symmetry). Hence diam J≥η_*/2. This excludes symmetry-only escape and shrinking essential remote arcs, not all remote geometry. Remaining alternatives: three interior odd groups OR a macroscopic remote arc with global endpoint coverage and nonzero integer defect. No inference that its witness chords share midpoint/length/direction. Four elementary Lean supporting identities added; full local degree, lifts and Vietoris–Begle remain paper-level. C4-A/B/C/G preserved; C4 and ROOT OPEN.

## C4-G — Exact endpoint-order defect and protected antipodal-parameter chord
[Endpoint-order defect](../research/2026-12-14-c4-boundary-defect-endpoint-order.md) refines the remote-boundary branch on the actual active family. Order genuine endpoint parameters relative to boundary midpoint gamma(s) by s<t1<t2<s+1. The continuous integer c_I=t1+t2−L/(2π) is constant on the connected active graph over each remote interval. At either end s=a,b the integer h_s=c_I−n(s) is in {0,1,2}: for collapse it counts forward offsets approaching 1; a noncollapsed limit in the diagonal-connected centrally symmetric subarc always gives h_s=1 by a real parameter lift across that arc. Therefore k_I=h_a−h_b∈[−2,2]. Positive defect forces h_a=2 or h_b=0, i.e. actual same-side collapsing midpoint triples relative to the moving midpoint. Sum k_I=2 forces at least two such ends counted with multiplicity, not necessarily distinct boundary points. These ends cannot have locally strictly monotone linear projection, but differentiability at the fixed end is not excluded. On a compact connected interval family retaining only the collapsed end at h=0/2 and the entire diagonal component at h=1, the ordered offsets extend continuously with end values (0,0),(0,1),(1,1). For every nonzero defect a specified endpoint label realizes every prescribed offset θ∈(0,1); θ=1/2 gives a genuine boundary-midpoint chord of half-length≥min_s|gamma(s+1/2)−gamma(s)|>0. For k=2 both labels independently cover every offset and the complementary parameter arc. This is an exact parameter antipode, NOT a physical quarter-turn match. Neither three odd interior groups nor same-side remote returns have been excluded. Four integer/real supporting Lean lemmas added; full topology remains paper-level. Prior remote-boundary Lean compilation passed, axiom audit still in progress at check; latest head not yet verified. All earlier branches preserved. C4 and ROOT OPEN.

## C4-G — Integer cut degree and exact geometric remote locus
[Reflected-domain cut degree](../research/2026-12-14-c4-reflected-domain-cut-degree.md) obtains an exact integer degree from the oriented cut chord triangle at Q: deg(P_q,z)=1_Ω(z)−2·1_Ω(2z−Q), since its three boundary edges trace Γ positively and the two cut midpoint loops negatively. For cuts Q,Q' missing the fiber, the two orientation charts differ precisely on chords with one endpoint in the intervening parameter interval. Their local degree is the difference of the reflected-domain indicators, and its mod-two value detects opposite strict signs. Four cyclically alternating reflection signs at any z in the closed Jordan disk force three odd interior groups (partition the fiber by unordered pairs of consecutive cut intervals; each interval has an odd incident cell, so at least two distinct odd cells, and odd total gives a third). In the surviving unique-active branch, any chord in C_z determines whether the signs at two cuts agree, by whether its endpoints separate the cuts. Taking interior limits to boundary P yields the exact equality R=Γ∩((Ω+Ω)/2): for a remote C_P, the two exchanged endpoint components of the reflection intersection have noncontact cuts in both complementary gaps and opposite signs, giving overlapping reflected interiors; for P outside R, all noncontact cuts lie outside the same centrally symmetric diagonal arc and have equal signs, necessarily exterior by equal-area Jordan-domain nesting and absence of global central symmetry. Consequently both ends of each defect interval are actual centers of disjoint original and reflected interiors; its open part has overlapping interiors. This adds an exact geometric constraint on the previously forced same-side collapsing returns, not a universal exclusion or equal-radius quarter-turn match. No first-variation formula for a rough Jordan curve assumed. Four supporting arithmetic/algebraic Lean lemmas added; local degree and geometric arguments remain paper-level. Previous build 49268761873 passed compilation, axiom audit was still running at check; latest head not yet verified. All earlier branches preserved. C4 and ROOT OPEN.

## C4-G — Exclusion of the unique-active remote branch; three odd groups become the target

[Remote branch exclusion](../research/2026-12-14-c4-remote-branch-exclusion.md) gives a paper-level reduction using the preceding midpoint-degree/component/lift arguments. At a remote boundary midpoint, the strict reflection signs in the ordered endpoint gap and its complement have two types: A (interior in gap) and B (exterior in gap). The type is constant on each remote interval by strict sign stability, connectedness and upper semicontinuity of the active fiber. A same-side collapsed end (h=0 or 2) forces A, and h=1 forces B, using a fixed strict exterior cut at the endpoint. Therefore k_I is -2, 0 or 2, and every nonzero defect requires A. At any Type A midpoint P, each of the two portions of the exterior-sign region from P to a genuine chord endpoint contains a strict exterior cut; otherwise the whole portion consists of reflection contacts, producing a connected chord family from Δ(P) to the remote active chord, impossible. A strict interior cut lies between the endpoints. Type A persists in an open boundary neighborhood. Choose an interior X close to it and a closest boundary point P therein; the inward open straight segment (P,X] lies in Ω. Moving the reflection center slightly along this segment makes 2z−P interior while preserving the other three strict signs. The four cyclic cuts now alternate interior/exterior at z∈Ω, forcing three odd groups by the cut-degree theorem. This contradicts the unique-active hypothesis. Thus all remote intervals would be Type B and have zero defect, contradicting Σ k_I=2. Branch B is excluded conditional on the inherited paper-level results. The local-convexity shortcut is unnecessary and not certified. Three elementary supporting Lean lemmas in ConstraintSpace.lean have been added; compilation and full topological formalization are not verified here.

**Current next obligation:** exclude the three-odd-interior-groups alternative under K05/K06, or construct a nonzero equal-radius quarter-turn match at one actual midpoint using continuation of those groups. No selection of a single chord from a group is assumed. Preserve all earlier routes and audit the inherited local degree/topology independently. C4 and ROOT OPEN.

## C4-G — Exact sign multiplicity and conservation under active-component mergers

[Odd-group/sign multiplicity](../research/2026-12-14-c4-odd-groups-sign-multiplicity.md) proves (conditional on the inherited paper-level topology/degree) that the supremum M(z) of disjoint odd clopen groups equals half the supremum of the number of cyclically alternating strict reflection signs. Split each odd piece into its two free clopen endpoint banks; endpoint parity is finitely additive via symmetric difference, so a finite cyclic cut partition separating the banks gives one strict sign change per bank. The reverse bound is the earlier alternating-cut theorem. Finite M is odd; four alternating signs force six, and in general 4j force 4j+2. Both multiplicities are lower semicontinuous. An explicit smooth radial example r(θ)=1+ε cos(3θ) has exactly three unordered midpoint directions at its origin, spaced by π/3 modulo π, and six alternating signs but no square centered there. Compactness and sign stability give a whole open three-odd patch with no square centers. This is not a square-free curve; it rules out a purely local implication from odd multiplicity to a centered square.

[Odd-group continuation](../research/2026-12-14-c4-odd-groups-continuation.md) shows that finite multiplicity m is represented by exactly m intrinsic active connected components; the degree of any clopen set equals the parity of the number of active components it contains. Over the constant finite stratum their abstract labels form a local m-sheeted covering with upper semicontinuous compact continua; no individual chord selection. Either the three-or-more patch has a constant finite open subpatch or infinite multiplicity holds on a residual subset (Baire). If z_n→z∈Ω with M(z_n)=m finite constant, pass to Hausdorff limits of the m labeled active continua, each lying in a limiting fiber component B. Writing n_B for the number entering B, the exact conservation law is M(z)=#{B:n_B odd}, m−M(z)=Σ_B 2 floor(n_B/2), by clopen isolation and degree stability. Any interior multiplicity drop thus requires a merger in a connected midpoint-fiber component, at positive chord length; limiting continua need not coincide. Three-to-one requires a pair or triple merger. Three elementary arithmetic/algebraic Lean support lemmas added; compilation not checked at this head; the topology and example analysis are paper-level.

**Next obligation:** use global square-freeness/quarter-turn exclusion to obstruct active-component continuation and merger, or the unbounded multiplicity alternative; also handle possible continuation to boundary centers. No local parity-only shortcut. Earlier branches preserved; conditional remote-branch exclusion retained. ROOT/C4 OPEN.

## C4-G — Cyclic endpoint-bank mergers and a conditional global stratum

[Cyclic bank mergers](../research/2026-12-14-c4-cyclic-bank-merger.md) supplies a smooth local fold countermodel r(θ)=1+ε sinθ sin²(θ−π/3): near the origin along the double direction, the active multiplicity changes from three to one at positive chord length, with no square centered in an open neighborhood of the merger. The simple branch is transverse, the double branch has a strict positive second derivative of its midpoint coordinate in local endpoint graphs. This rules out a purely local positive-length merger exclusion, not the conjecture.

For any finite active multiplicity m, label the two compact connected endpoint banks of each intrinsic active component by its label; the cyclic double-occurrence word is locally constant on S_m. At an interior limit, each cluster of k groups entering one limiting fiber component has its banks in two disjoint proper endpoint neighborhoods, forcing two consecutive cyclic blocks of k distinct labels with the same label set. A loss of exactly two requires one cluster of size two or three. The example word (0,2,1,3,2,4,3,0,4,1) has no such blocks for any k≥2, as checked by exact enumeration; it also has no proper consecutive block of whole label pairs. This is not a claim of realizability. A merger-resistant word has a relatively closed stratum in Ω. If attained at the global finite maximum m, the stratum is also open, hence all Ω has constant m and word. With the additional no-proper-whole-pairs-block hypothesis, each boundary limiting collection is either entirely in the diagonal component or consists of m distinct remote components (partial collapse would form a proper consecutive whole-pairs block). Some remote limit is forced by Vietoris–Begle applied to one globally labeled family plus the diagonal components if all limits were diagonal. The all-remote locus is relatively open by degree stability. At any all-remote point the 2m banks alternate strict signs across their gaps; the gap containing the boundary midpoint must have interior sign, since an exterior gap has strict exterior cuts on both sides of the midpoint and the nearest-boundary inward displacement then adds two alternations, exceeding the global maximum. These global restrictions are conditional on the word and finite-maximum premises, which have not been proved for a hypothetical square-free curve. Three Lean arithmetic/finite-certificate declarations added; latest compilation is unverified, and topology remains paper-level.

**Next obligation:** constrain actual cyclic words and their permitted merger/diagonal-escape histories using global quarter-turn exclusion and prior winding constraints, including the interior-sign remote case; handle unbounded multiplicity separately. Preserve all previous routes. C4/ROOT OPEN.

## C4-G — Planar reflected-bank matchings rule out merger-resistant words

[Planar bank matchings](../research/2026-12-14-c4-planar-bank-matchings.md) refines the preceding abstract word criterion using the actual Jordan geometry. At any interior finite odd multiplicity m, all strict cuts in a gap between active endpoint banks have the same reflection sign by the active degree rule, and consecutive gaps have opposite signs. Reflect the actual closed gaps: each sign class consists of disjoint arcs in the closed interior or exterior Jordan disk. Hence the partner involution τ sends the two alternating adjacency matchings of 2m cyclic banks to two noncrossing matchings. Each matching edge joins opposite index parities; τ therefore preserves or swaps parity globally, and the odd class sizes and absence of fixed banks exclude preservation. Construct an auxiliary cellular sphere graph with the original equatorial cycle and the reflected cycle formed by those two matchings in opposite disks. The partner involution exchanges directed cycles and preserves the rotation system because it swaps parity. It extends over disk faces, fixes no vertices or edges, and its orientable surface quotient has Euler characteristic 1+f/2≤2 for f fixed faces. Thus f≤2. For m>1 each matching has at least two adjacent edges, giving at least four bigon faces; at least two are nonfixed. A nonfixed bigon supplies two disjoint adjacent pairs exchanged by τ, i.e. a paired consecutive block of size two. Therefore EVERY actual finite word with m>1 admits a combinatorially permitted pair merger. This rules out the previous merger-resistant global stratum as a realizable finite option for m>1; the five-label example fails the noncrossing test explicitly. Exact enumeration of labeled parity-swapping involutions gives passing necessary planarity tests 4/6, 36/120, 330/5040 at m=3,5,7. No actual realization or dynamic merger is asserted by these counts or the bigon proof. Three elementary Lean arithmetic lemmas added; compilation unverified, topological proof paper-level.

**Current next obligation:** use the forced paired adjacency to constrain actual global continuation, distinguishing a combinatorially permitted merger from a realized one, and link the resulting global histories to equal-radius quarter-turn clearance or boundary obstruction. Local folds remain possible without a centered square. Infinite multiplicity remains open. Preserve earlier research and conditional remote-branch reduction. ROOT/C4 OPEN.

## C4-G — Signed degree and bounded-multiplicity global cycle transport

[Signed degree and cycle transport](../research/2026-12-14-c4-signed-degree-cycle-transport.md) refines the finite active representation from mod-two to integer degree in any fixed cut chart. The earlier endpoint map identifies the chord fiber with a compact clopen subset of the boundary endpoint set. Partition by strict cuts into cells distinguishing earlier endpoints of a clopen chord piece from all other endpoints, also separating finite active banks. On each earlier-endpoint cell (a,b) the cut chart at a preserves the original orientation and its integer local degree is s(b)−s(a), where s is the strict reflected-domain indicator. Thus at finite multiplicity every clopen piece has integer degree equal to the sum of its active component charges ±1, with no hidden even charge on inactive pieces. At an interior limit each cluster conserves signed charge in a common cut chart, giving zero for inactive and ±1 for active limit components. An annihilating pair must have opposite signs; local folds remain possible. Orientation depends on the cut, so a global signed sum is not automatic.

The full chord Möbius band admits a compact metrizable component quotient X by connected components of actual midpoint fibers (closed equivalence relation by Hausdorff compactness). Its induced midpoint map is light and its quotient projection is acyclic under square-freeness. Vietoris–Begle preserves integral H¹ and the degree-two diagonal restriction. Under the additional hypothesis of a uniform finite bound N on interior odd multiplicity, form the compact metrizable space Z_N(X) of odd mod-two zero-cycles of size ≤N, by quotienting finite tuples by permutation and pair cancellation. The intrinsic active-component cycle defines a continuous map T:Ω→Z_N(X) through every interior merger by the conservation law. It extends uniquely to Ωbar: any sequence of interior centers approaching P has subsequential limiting cycles; their coefficients on remote components are determined by clopen local degrees stable across the boundary, and the coefficient on the diagonal-containing component is determined by odd total parity. Therefore T|Γ is null-homotopic. This gives a global transport constraint without individual chord selection. It is NOT a contradiction: the original integral degree-two diagonal class vanishes after mod-two reduction, and an integral transport lift has not been established. The finite-bound premise is also open.

Three elementary arithmetic lemmas added. The previous Lean run 49277645347 failed at doc-comment placement before set_option in the finite word certificate; corrected the syntax and await verification of the new head. Python and site runs at the previous head passed. All topology remains paper-level.

**Current next obligation:** find a quarter-turn-sensitive invariant of the actual cycle transport, or a suitable integral orientation lift that detects boundary monodromy despite pair cancellation; handle unbounded multiplicity separately. C4/ROOT OPEN.

## C4-G — Four-sheeted direction monodromy detects doubled loops without a multiplicity bound

[Four-sheeted direction monodromy](../research/2026-12-14-c4-four-sheet-direction-monodromy.md) audits the preceding cycle-space approach: the triangular map H(s,t)=[a(s)]+[a(t)]+[p] explicitly contracts the doubled singleton loop in Z_3(X), so unrestricted odd-cycle homotopy cannot recover the degree-two diagonal class. Retain actual folded geometry instead. Over the complement E of the genuine folded chord graph W in (z,u), z∈Ω and u=v^4≠0, normalize the two signed-distance residual phases by exp(−iπ/4), giving G(z,−v)=conj G(z,v). Take independent square roots a²=G(z,v), b²=G(z,iv), and quotient by the order-four identification (v,a,b)↦(iv,b,conj a). Local fourth-root and square-root branches prove a four-sheeted covering. At small radius all vertices are interior, so one turn swaps the two signs; at large radius all vertices are exterior, so one turn is a signed swap of order four. Doubled inner/outer loops thus have identity versus simultaneous sign-flip monodromy, even under free homotopies with varying centers in E. This is a geometric obstruction criterion, not a proof that the requisite homotopy exists.

For any closed Jordan disk in u avoiding 0 with boundary missing W_z, choose a fourth-root chart. Under square-freeness the two opposite-pair residual zero sets are disjoint and give two clopen pieces of the midpoint fiber. Their residual local degrees mod two equal their actual midpoint local degrees: use Schoenflies collar normal coordinates and the four-dimensional map (m,v)↦(g(m+v),g(m−v),m−z), reducing by the product degree formula first with m frozen and then with the two normal coordinates frozen. The two bit flips of the boundary monodromy are exactly these two parities. This test needs NO finite multiplicity bound. It retains root-pair information, including across varying centers, provided the root chart is tracked.

For a genuine protected endpoint-exchange chord loop with interior midpoints, u has winding 2 mod 4. Its nonvanishing completion bit has monodromy equal to the global K22 sign σ by the real phase lift h and its swap relation. A sufficiently close closed push-off into E, IF it exists, preserves this bit; homotopy to a doubled inner loop forces σ=+1, while homotopy to a doubled outer loop forces σ=−1. Two such incompatible constructions on the same curve would give a contradiction. No push-off, locally flat normal bundle or such homotopies are established for an arbitrary Jordan curve. Four elementary finite-permutation theorems and a folded-direction identity added to Lean; full topology and degree comparison remain paper-level.

**Next obligation:** use actual winding/cap constraints and boundary/merger geometry to force the incompatible protected push-offs/homotopies, or simultaneous zero sets of the perpendicular residual pairs at nonzero scale. The local charge test works at unbounded multiplicity, but the full cycle-transport theorem's finite-bound assumption remains. Earlier routes preserved. C4/ROOT OPEN.

## C4-G — Canonical collar push-offs and proper opposite-side completion-midpoint degree

[Collar sweep and opposite-domain degree](../research/2026-12-14-c4-collar-sweep-opposite-domain-degree.md) supplies actual protected push-offs of any given noncollapsed genuine exchange loop. Jordan–Schoenflies radial collar deformation pushes both endpoints to the same strict side, preserving exchange, and compact square-free completion clearance protects the perpendicular residuals. This works in the full center complement and, if the original midpoint loop is compact in Ω, in the interior-center complement. No existence of an interior-midpoint exchange loop or arbitrary avoiding contraction is assumed.

For either complementary domain D with sign δ, use a disk chart centered at any finite p∈D and sweep opposite pairs r exp(iθ), −r exp(iθ) in that chart. The two perpendicular residuals form a rank-two bundle section on the annulus θ modulo π, with mean invariant and difference changing sign at the seam. Its normalized boundary phase is homotopic to δ at small r and to the single K22 sign σ at r=1. An explicit interpolating real coordinate and a bump times cos θ give relative mod-two index (1−δσ)/2. For the exterior chart singularity with one endpoint at infinity, truncate signed distance; both residuals are constantly exterior near the singularity, so extend with no zeros. No finite multiplicity assumption.

Fix a disk model of each domain (exterior includes infinity) and map the open genuine chord region V_D, with both perpendicular completions strictly in D, to D by their hyperbolic midpoint in that model. This map is proper under square-freeness: at a limit outside V_D either the chord collapses and both completions tend to the same boundary point or exactly one completion tends to Γ while the other remains in D. The weighted Klein midpoint formula shows convergence to the corresponding boundary point. The sweep index equals the proper map degree mod two by the quarter-rotation change of ambient endpoint coordinates and product degree in midpoint/radius-direction coordinates versus the genuine-pair Schoenflies normal collars. This comparison is paper-level; the swapped normal variables use mod-two indices. Degree is constant throughout D, including infinity in the exterior target. Consequently for δ=−σ the map has odd degree, and a SINGLE connected open component U of V_D has odd proper degree and covers all of D. Its orientation double cover is trivialized by h>0 since it avoids the central selected-sign gate. For every P∈Γ, compactness and the proper midpoint boundary limit imply either Δ(P) lies in closure U or an exact triple with genuine completion P and fourth vertex strictly in D lies in closure U. Local Lipschitz graphs of constant <1 exclude the collapse case by the earlier straddling lemma. Thus both the earlier selected-sign universal gate and the new opposite-sign proper degree family impose simultaneous global coverage on the same hypothetical curve; their covering maps differ and no positive-scale intersection is proved.

Three supporting arithmetic/algebraic Lean lemmas added. The full sweep, product-degree comparison and proper-map argument are paper-level and require audit. Latest compilation not yet verified.

**Next obligation:** use the two simultaneous global families and their boundary coverage to force a noncollapsed intersection or contradictory diagonal escape, with the original paired-winding/cap constraints. The opposite-side contraction is forced to meet the perpendicular genuine-pair graph, not necessarily a square. Do not assume incompatible avoiding homotopies or a uniform length cutoff. C4/ROOT OPEN.

## C4-G — Essential opposite-side boundary phase forces collapse and a connected triple ladder

[Opposite boundary phase obstruction](../research/2026-12-14-c4-opposite-boundary-phase-obstruction.md) strengthens the preceding conditional proper odd-degree map H:U→D. The ordering h>0 extends the endpoint maps A,B continuously over cl U (at collapse both coincide), and the hyperbolic boundary estimate extends H to cl U, mapping L=cl U minus U into Γ. At a noncollapsed point of L, H is exactly the genuine perpendicular completion of A,B, with fourth point strictly opposite-side. Write α for the original circle parameter and F_A=α(H)/α(A) on L, similarly F_B; either equals 1 exactly on collapsed chords. Using disk radial projection to define the relative phases near L, exhaust U by compact oriented subsurfaces containing the full central fiber. The sum of the boundary winding degrees of each relative phase is ±deg(H), an odd nonzero integer, because the endpoint phase extends across the subsurface and contributes zero. If a relative phase had a real lift on L, Tietze extension and principal-argument correction would give a lift near L, contradicting the winding sum on a sufficiently large subsurface. If every connected component of L had a lift, finite clopen refinement of their lifting neighborhoods would give a lift on L. Thus for each phase some compact connected component L_* has no real lift and maps onto the entire circle. It contains a collapsed chord and triples for every exact forward parameter offset θ∈(0,1), with diagonal length≥sqrt(2) min_s |γ(s+θ)−γ(s)|>0. Connectedness gives all positive lengths up to the fixed-curve parameter-antipodal bound in the SAME opposite-side triple continuum. Therefore uniform noncollapse of U is impossible. No common component for both phases claimed.

For the chosen L_* let Z=F^{-1}(1) and Z_0,Z_1 be collapse limits of noncollapsed relative offsets approaching 0 and 1 respectively. Both sets are compact nonempty. If they were disjoint and no component of Z met both, a clopen separation of Z would extend the canonical offset θ∈(0,1) on L_* minus Z to a continuous real lift, assigning 0 and 1 on the two clopen pieces. This contradicts nonliftability. Hence either a single diagonal point has both opposite parameter approach types, or a genuine connected diagonal arc of collapse joins the two types. If the collapse set has empty relative interior on the diagonal (e.g. locally <1-Lipschitz graph points are dense), only the common-point branch remains. These constraints concern parameter order and a connected length ladder, not a matched geometric scale or fourth contact. Two elementary Lean length lemmas added; the full boundary-phase proof and its inherited proper-degree premises remain paper-level.

**Current next obligation:** combine the selected-sign universal gate and the essential opposite-sign boundary triple continuum to exclude the common-point or diagonal-arc collapse alternatives using the actual paired winding/return geometry and positive-scale square clearance. No intersection of the two families proved. C4/ROOT OPEN.

## C4-G — Fixed triple type and ordered-cylinder collapse alternatives

[Fixed-type ordered collapse](../research/2026-12-14-c4-fixed-triple-type-ordered-collapse.md) retains the two diagonal copies in the compact ordered cylinder of the h>0 lift of the opposite-side proper odd-degree region U. The boundary phase F=α(H)/α(A) has no real lift on this compactification by the same independent subsurface degree argument. On the noncollapsed boundary, the four clopen triple types distinguish H=C or D and u<t or u>t, where u is the forward A→H parameter offset and t the A→B offset. Since the positive h-values on connected U belong to one opposite-quadrant interval (3π/4+2πn,5π/4+2πn), a fixed completion label fixes the actual real boundary phase level. Split F into the product of four circle-valued factors, each equal to F on one triple type and 1 elsewhere (including collapse). At least one factor has no real lift. For that type let E be its closure. If every component of E admitted a real lift vanishing on its collapse subset, Tietze correction, finite clopen refinement and closed pasting by zero off that type would lift the factor, impossible. Hence some single compact connected K⊂E has a RELATIVE lifting obstruction and F(K)=S¹, so it contains the complete offset and positive length ladder of exact triples with the SAME completion label, cyclic order and real phase level.

K either meets both ordered diagonal circles (then t(K)=[0,1], with genuine fixed-type triples for every endpoint parameter separation), or meets just the long-arc diagonal side: t=1 for u<t, t=0 for u>t. In the latter case surjectivity supplies sequences with u→0 and u→1 on that same diagonal side; in local parameter lifts the genuine third contact follows both diagonal endpoints in one sequence and precedes both in the other, with fixed geometric handedness and fixed local endpoint order. These are exact outer-extreme collapse types, not middle contacts on the shrinking parameter arc. Limiting points may differ. Important: this is a relative obstruction (no lift vanishing on the collapse subset), not necessarily an absolute nonliftable phase on K; the previous common-point-or-collapse-arc conclusion applies to its own possibly different continuum, not automatically to K. No continuous selection, comparable scale or fourth contact established. Three elementary scalar Lean lemmas added; full topology remains paper-level.

**Current next obligation:** use the fixed-type full cylinder crossing or the two outer-extreme collapse orders at a single ordered diagonal side to test the earlier genuine winding/nested-cap constraints, and force a positive-length fourth contact or contradict the global selected-sign gate. Preserve previous absolute boundary phase alternative independently. C4/ROOT OPEN.

## C4-G — Fixed three-arc winding vector and shrinking genuine winding witness

[Fixed triple winding labels](../research/2026-12-14-c4-fixed-triple-winding-labels.md) reconnects the fixed-type opposite-side continuum to C4-A. For any noncollinear cyclic triple on the positively parametrized Jordan curve, the direction map of ordered chords has degree one (contract the second endpoint into the interior using Schoenflies). Its real angle lift satisfies Θ(s+t,1−t)=Θ(s,t)+π because two swaps translate s by one. Hence the genuine angle increments along the three arcs opposite their respective anchor vertices sum to π. Closing each arc by its straight chord contributes minus the signed interior triangle angle, giving integer indices n_A+n_B+n_H=(1−η)/2, with η the geometric triangle orientation relative to its cyclic parameter order. No individual sign or bound is asserted. A reversed triangle has a nonzero index.

The four-type phase factor G_j is further split by the locally constant integer triple-index vector n. Although infinitely many labels may occur near collapse, only finitely many occur on the compact region where the relative phase avoids an open arc about 1. The quotient by these finitely many factors lies in that open arc and has a real lift. Therefore one fixed type and fixed winding vector still has a nonliftable phase factor; applying the preceding relative-component lemma yields a compact connected continuum K with all exact offsets and its protected length ladder, fixed completion label, cyclic order, real phase and all three integer winding indices. Both ordered-collapse alternatives yield two genuine collapse sequences with distinct local middle vertex labels (for a full cylinder crossing choose exact interior t values tending to each end by connectedness). At collapse the index at the local middle vertex refers to the long parameter arc; both others refer to shrinking genuine arcs. Hence if n≠0, at least one of these sequences has a genuine shrinking arc with the same nonzero winding about the corresponding nearby genuine third vertex. In the one-sided outer-extreme case n_H≠0 forces short-arc winding in both sequences. Reversed orientation guarantees n≠0; a zero-index essential stratum with positive orientation remains possible. Three elementary arithmetic Lean lemmas added. The exact topological identity, phase factor extraction and collapse order argument remain paper-level. Do not infer C4-A paired-return premises or a comparable-scale fourth contact merely from this index.

**Current next obligation:** apply genuine winding/return constraints to the fixed nonzero-vector branch using its exact three anchors and fourth-completion sign, and separately exclude the zero-index essential branch or force an essential stratum of nonzero index. No C4 closure claimed. Preserve earlier routes. C4/ROOT OPEN.

## C4-G — Missing-vertex winding vector and forced square-segment contact

[Missing-vertex winding and crossing](../research/2026-12-14-c4-missing-vertex-winding-crossing.md) adds the integers w_i=ind(J_i,Q) for the three original chord-closed arcs J_i and missing square vertex Q=A+B−H. Their sum is (1+δ)/2, where δ is the side of Q, by additivity and the fact Q lies outside the genuine triangle. The prior genuine-anchor indices sum to (1−η)/2. The finite phase-factor extraction fixes the combined six-integer label (n,w) in a single essential fixed-type continuum K, retaining its scale ladder and distinct local middle collapse labels. Comparing indices along the segments from genuine anchors to Q gives exact crossing tests: for either leg anchor i=A,B, w_i≠n_i forces its opposite genuine arc to meet the open square edge (i,Q); for H, w_H≠n_H+η forces its opposite genuine arc to meet the open perpendicular diagonal (H,Q), because in the absence of an arc contact the only crossing of J_H is its oriented closing segment with index jump η. Thus δ≠η forces an additional genuine contact. For the zero-original-index branch η=+1: exterior Q and w≠0 force an edge contact and at least one short arc winding about Q at every collapse; exterior Q and w=0 force an additional genuine perpendicular chord H–X with X∈(H,Q) on the arc opposite H, which is a shrinking genuine arc in at least one of the two collapse sequences. Interior Q forces w≠0 and some shrinking arc winding about Q; unless w=e_H there is also a forced square-segment contact. Winding about Q is not winding about a genuine anchor. At any protected length cutoff the additional contact is uniformly separated from Q by the earlier square clearance, and from its genuine anchor by uniform continuity and inverse continuity on the original parameter circle. No uniform relative rate near collapse or equal-length perpendicular matching is inferred. Three elementary integer arithmetic Lean lemmas added; topology remains paper-level.

**Current next obligation:** exploit the additional protected perpendicular chord on the exterior all-zero branch and its exact shrinking-arc order to force a matched return or fourth vertex; separately transfer the interior missing-vertex winding to genuine-anchor geometry. Keep the prior nonzero original-index branch and all earlier routes. No full C4 closure claimed. C4/ROOT OPEN.

## C4-G — Odd intersection transport and homothetic nested-square descent

[Odd crossing and nested-square transport](../research/2026-12-14-c4-odd-crossing-nested-square-transport.md) sharpens the completely zero winding branch n=w=0. Parameterize the positive genuine arc opposite H by a(s), and its straight closure segment (same start/end order) by l(s). The actual extra-contact map a(s)−[H+t(Q−H)] on the parameter square avoids zero on its boundary. Its degree is η+n_H−w_H: the straight-segment model has degree η and the boundary winding differences at t=0 and t=1 are n_H and −w_H. Hence degree +1 in this branch. On any compact connected protected base B, local mod-two degree of each clopen piece of the compact zero relation is constant over B. Nested finite clopen chain partitions then give one compact connected component projecting onto all B, without selecting individual contacts. For every 0<ε<1/2, the essential relative phase continuum K has a connected component B_ε in the protected phase band u∈[ε,1−ε] meeting both level sets; otherwise a clopen separation would paste u and u−1 to a relative lift. Apply the odd crossing lift to B_ε and take a Hausdorff limit C⊂K×Γ as ε→0. This single connected four-contact continuum retains every relative offset and the original nonliftability relative to collapse: a putative lift vanishing at collapse would extend to a neighborhood of C and differ from u by a constant integer on each approximating connected contact relation, contradicting the difference 1−2ε of its endpoint levels tending to one rather than zero.

At every noncollapsed point write X=H+r(Q−H), 0<r<1. The smaller square with genuine diagonal HX is the homothetic image about H with factor r, so its other vertices are exactly H+r(A−H), H+r(B−H), on the two genuine triangle legs. At protected scales r is uniformly separated from 0 and 1 by the previous clearance results. Both AX and BX also have lengths ≤|AB|/sqrt(2). The original relative phase factors as α(X)/α(A) times α(H)/α(X), so at least one strictly shorter genuine chord AX or XH retains a relative lifting obstruction on the same C, and attains all parameter offsets. It need not inherit a genuine third contact or the all-zero label; no iterated descent asserted. An explicit convex hexagon with A=(-1,0), X=(0,-1/2), B=(1,0), E=(1/2,4/5), H=(0,1), F=(-1/2,4/5) has n=w=0 and exterior Q but both nested completion points strictly interior. It disproves automatic local homothetic completion, not global square-freeness. Three elementary Lean algebra lemmas added; the degree and continuum arguments remain paper-level. Lean workflow 49283235175 on the earlier fixed-type head fe40f4e passed; newer builds still need verification.

**Current next obligation:** force both homothetic leg points to be genuine using global completion phase/return geometry, or prove a legitimate descent staying in the original exact triple class. The all-zero branch retains actual connected perpendicular contacts and phase inheritance at smaller length, but those facts alone do not give a square. Other winding branches and previous routes preserved. C4/ROOT OPEN.

## C4-G — Essential short-leg coverage and roundness obstruction

[Short-leg global incidence](../research/2026-12-14-c4-short-leg-global-incidence.md) shows that a nonliftable relative phase of two genuine endpoint maps retains that obstruction when the positive boundary coordinate is replaced by ANY continuous degree-one circle map: the quotient of the two boundary coordinates has a real lift, whose endpoint difference vanishes at collapse. Taking the angular map about any p∈Ω gives an antipodal phase value, hence an actual open genuine chord segment containing p. Applied to the essential fixed-type triple continuum with phase α(H)/α(A), the SAME exact right-isosceles triangle LEG family covers ALL Ω, with its fixed signs and six winding indices. This applies to every winding branch. At p write r=dist(p,Γ), x=|A−p|≥r, y=|H−p|≥r. Then |B−p|²=y²+(x+y)²≥5r² by the right-isosceles geometry. Thus max_{Y∈Γ}|Y−p|≥sqrt(5)r, and diam Γ≥(1+sqrt(5))r because the closed disk of radius r about p lies in cl Ω, which has the same diameter as Γ. In particular inradius≤diam Γ/(1+sqrt(5)) is necessary under the inherited square-free premises. Profiles violating these inequalities are conditionally excluded; thin domains survive. No new unconditional priority claim.

For the all-zero four-contact continuum A,X,B,H, the product of the four cyclic side phases is 1. Since HA carries the original inverse relative obstruction, at least one of AX,XB,BH is also essential. BOTH essential side families separately cover Ω; no same-configuration simultaneous coverage claimed. Every cyclic side length is ≤L/sqrt(2), where L=|AB|, giving uniform contraction, strict for crossing edges AX,XB. If AX or XB is essential, the stronger pointwise strict eccentricity bound follows from normalized A=(-1,0), B=(1,0), X=(0,z), |z|<1 and p=A+q(X−A): |B−p|²/r²≥(9+z²)/(1+z²)>5. At a genuine center contact X=O the shorter diagonals AH,BH each have the genuine completion O and are exact smaller triple candidates. But an essential center-contact subrelation is not proved and their signs/indices need recomputation. For X between H and O the cyclic triangle A,X,B is reversed and its index sum is one, but it is not right-isosceles. No automatic local nesting, repeatable descent or unconditional closure. Three scalar Lean lemmas added; topological transfer and inherited degree results remain paper-level.

**Current next obligation:** use the fixed triple-leg cover of Ω and the two uniformly shorter side covers in the all-zero branch to force a protected center-contact essential family or an incompatible sign/winding configuration. The quantitative roundness test excludes only certain profiles; no general thin-domain obstruction yet. Preserve prior C4 branches. C4/ROOT OPEN.

## C4-G — Attained critical essential triple scale and obstruction to exact descent

[Minimum essential triple scale](../research/2026-12-14-c4-minimal-essential-triple-scale.md) introduces the compact space T of all ordered actual square triples (A,B,H), including collapse, with L=|A−B| and F=α(H)/α(A). No restriction on winding labels or missing-side sign is imposed here because exact descent could change them. Essential compact connected sets have no real lift of F vanishing at collapse, and their maximal L is at least 2√2 times the inradius by the prior short-leg cover. Essentiality is Hausdorff closed: a putative lift on a limit extends and corrects by a principal argument on a neighborhood, and the values on nearby collapsed points are integer multiples of 2π converging uniformly to zero. Therefore the infimum M_* of maximal L is attained by a minimizing essential continuum K_*. Every compact sublevel T_λ with λ<M_* admits a single relative lift (component lifts glue using finite clopen refinement); this is stronger than mere pointwise noncollapse. Fixed-type extraction can refine a minimizer, but its label need not be the all-zero branch.

On K_* the shorter genuine leg AH has perpendicular completions O=(A+B)/2 and T_A=A+H−O. The closed locus E where either is genuine admits a continuous unique third contact Y off collapse under square exclusion, extending at collapse. Both (A,H,Y) and (H,A,Y) belong to the shorter triple space of maximal length M_*/√2. Subtract their leg phase lifts to lift α(H)/α(A) on E, vanishing at collapse. Hence E cannot carry essentiality. Conversely an essential contact locus in any larger family really permits exact triple descent by 1/√2 (at least one of the two smaller leg phases is essential), possibly changing labels. In particular some minimizer configurations have BOTH shorter completions off Γ. More strongly, for some ε>0 no connected subset of E crosses the protected phase band ε≤u≤1−ε; otherwise Hausdorff limits of such crossings would retain the relative obstruction. Compactness then gives a fixed c>0 such that EVERY connected crossing of this band in K_* includes a configuration with min(dist(O,Γ),dist(T_A,Γ))≥c. This positive-scale gap is the exact remaining obstruction, not a square contradiction.

In the all-zero four-contact case over a minimizer, the X=O locus has a relative lift. Subtract an extension of that lift before splitting the corrected phase into factors on either strict side of the center. One side retains a relative obstruction with prescribed zero values on the center locus. This does NOT imply that the uncorrected phase is essential on that side, since gluing may have differing integer branches. No descent is inferred unless the actual shorter contact locus carries essentiality. Full topology remains paper-level; existing shorter-length algebra support applies.

**Current next obligation:** force an essential crossing inside E, or contradict the protected gap c by genuine winding/return geometry, without assuming a minimizer has the all-zero label. C4/ROOT OPEN. Preserve all earlier routes.

## C4-G — Connected exact leg incidence and robust moving-target gap

[Connected leg incidence sweep](../research/2026-12-14-c4-connected-leg-incidence-sweep.md) strengthens essential triple-leg coverage. For compact K with relative nonliftable phase F, any continuous family Φ(x,b) of the same relative phase class over a compact connected base B, and any moving target exp(2πiθ(b))≠1, the compact exact incidence relation has a single connected component projecting onto all B. Proof: pinch the circle to a degree-one map supported on a small protected phase neighborhood of θ(b), and localize that map to clopen pieces of the incidence relation. Its relative class is locally constant on B by principal-argument correction, independent of neighborhoods/support width by shrinking the pinch, and additive over finite clopen partitions. A nonzero class forces the piece to meet every fiber. Nested finite clopen chain partitions produce a connected component meeting all fibers. No continuous selection or finite fiber bound required. For β_p(Y)=(Y−p)/|Y−p| the quotient β_p/α has a jointly continuous real lift on Ω×Γ (Ω contracts to an interior point and the boundary degree is zero), so antipodal angular incidence supplies a connected exact leg family over every compact connected P⊂Ω, protected by L≥2√2 dist(P,Γ). Exhaustion gives a connected compact family over cl Ω with strict leg incidence at interior targets; the interior restriction need not be connected.

For fixed handedness κ the actual incidence coordinates are A=p−xe, H=p+ye, B=p+ye+κ i(x+y)e, Q=p−xe+κ i(x+y)e, with x,y≥dist(p,Γ) and x+y≤M_*/√2 in a minimizing family. Thus an admissible direction sector separation along a compact interior path, with endpoint fibers forced into different sectors, would contradict connected incidence. No universal direction separation has been proved.

Interpolate the original phase F to β_p(H)/β_p(A) by multiplying F by exp(2πiλ(t)[l(p,H)−l(p,A)]), where λ=0 near t=0,1 and λ=1 at t=1/2. Exact target exp(2πit) has a connected sweep over all P×[ε,1−ε], with real leg incidence at the middle stage and original parameter phase at both ends. The latter is necessary because angular phase 1 alone does not imply collapse. A Hausdorff limit as ε→0 projects to another essential continuum by the integer branch difference 1−2ε across each connected sweep. At the critical minimum the shorter-contact locus E has the prior relative lift; extend and correct it on a low-gap neighborhood. Its small values at the ORIGINAL endpoint phases contradict the same constant-integer difference for any sweep crossing that remains in this neighborhood. Hence fixed c>0 and ε_0>0, depending only on K_* and its lift, give max g≥c on EVERY connected interpolated sweep crossing t=ε to 1−ε for ε≤ε_0, independent of P or a prescribed moving center. The gap need not occur at the actual antipodal middle stage. Three supporting scalar Lean lemmas added; topological arguments remain paper-level.

**Current next obligation:** force a genuine geometric direction-sector separation for the connected incidence, or build an interpolated sweep with arbitrarily small shorter-completion gap using the accumulated winding/return constraints. The previous gap is strengthened, not eliminated. No simultaneous coverage by two legs of one triple, guaranteed center contact or repeated descent asserted. C4/ROOT OPEN. Preserve all prior branches.
