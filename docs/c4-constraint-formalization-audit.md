# C4 constraint formalization audit
## 2026-12-27 • Passes 70–74

[The proof guide](../research/c4-trapezoid-width.md) separates three
Lean arguments. The integral construction discharges the abstract cost
condition. The graph saddle sign requires nonvanishing on an interval.
The [local width theorem](../SquarePeg/WidthSquare.lean) uses neither
graph assumptions nor negative action samples. It follows from the
moving midpoint equation, the choice of a field that excludes every
exit except perpendicular diagonals and a strict estimate on the six
distances. The strip width is relative to the four vertices. Replacing
that diameter by the size of a containing neighborhood is unjustified.
No result here excludes stationary collapse for every Jordan curve.

## 2026-12-27 • Passes 66–69

[Height peaks and drops](../research/c4-height-peaks.md) links the
Lean steps from a connected family with a prescribed shift to the
[peak square theorem](../SquarePeg/PeakSquare.lean). The signs of two
different members determine the inner arm assignments throughout.
The peak bound uses both arms at the same horizontal cutoff. The cost
bound needs the opposite arm through X plus the first peak. The
integral examples are paper applications. The separate negative action
implication assumes negative samples at all smaller endpoints. That
hypothesis has yet to be derived for a general counterexample.

## 2026-12-27 • Passes 62–65

[The new guide](../research/c4-nested-sweeps.md) traces the
localization and radial-height square theorem. Under square exclusion,
one site carries compact connected families in positive size bands.
The components can be chosen nested around a common upper rectangle.
Two continuous requests for size and direction can be met together.
The two variables describe the first side and the direction of the
shape vector, whose origin is still missing.

At separated graph tips this forces a shifted chord at every
prescribed sufficiently close outer vertex, separately on either arm.
[SectorSquare](../SquarePeg/SectorSquare.lean) excludes a site with
the stated height bounds, including arbitrary repetitions of heights.
Neither the bounds nor the trapping hypotheses at a graph tip have
been established for arbitrary curves. The [spiral arc](../research/c4-double-spiral.md)
is a paper test of the weaker condition from pass 61.

## 2026-12-27 • Passes 55–61

The [proof guide](../research/c4-lean-continuation.md) traces the
Lean statements and scope. Jordan separation, the calibrated chart on
the exact image, both split-lobe lifts and the real exterior pinch
are now proved. Minimal cuts give interior hits, with a square under
additional endpoint access and regularity. The two polygon
certificates rule out inferring access from just the stated local
parent data.

The discrete index proof works directly for continuous curves.
The endpoint theorem in [PrincipalSweep](../SquarePeg/PrincipalSweep.lean)
keeps a common physical side and one connected family, with three
different witnesses. [RoughTipSquare](../SquarePeg/RoughTipSquare.lean)
concludes a nondegenerate square under its stated local alternatives.
[RectangleLocation](../SquarePeg/RectangleLocation.lean) forces
one site of rectangle concentration under square exclusion. The
joint zero and exclusion of stationary collapse remain open.
The paper degree-transfer arguments elsewhere in this audit retain
their recorded hypotheses.

## Original audit

2026-12-13. Goal: formalize the constraint chain, with no sorry, admit, or added axioms. Preserve C4-A and K01–K96. ROOT/C4 OPEN. This is a backlog and scope audit, not a certification that every listed theorem has compiled. Existing main branch supporting lemmas remain in the default build. New module SquarePeg/ConstraintSpace.lean is imported in SquarePeg.lean; check the exact PR head Lean workflow before assigning verified status.

## December 15 · Critical returns (K113–K115)

[matched_level](../SquarePeg/AngularTransfer.lean) takes a compact connected
metric space and continuous functions with both binary labels on a sublevel.
It locates the two labels together at exact equality on one superlevel component.
The [triangle application and polygon example](../research/2026-12-15-c4-critical-returns.md) are on paper.
[Tests](../tests/test_critical_returns.py) check the affine pieces and radial bound
using exact fractions. They do not certify degree transfer or the global conjecture.

## December 15 · Paired angular transfer (K105–K112)

[AngularTransfer.lean](../SquarePeg/AngularTransfer.lean) and the
[paper application](../research/2026-12-15-c4-paired-angular-transfer.md) separate the following steps.

| Lean statements | Inputs and remaining work |
|---|---|
| transfer_on_overlap, transfer_on_level, on_level | A relative obstruction on one slice, fixed rows, continuity and separation of two slices. |
| localize_support, supported_rays | Fixed lift values on the support boundary and the angular formula. The inward parity calculation is on paper. |
| spanning_or_switch, level_crossing, paired_crossing | Closed test set containing both ends, continuous paired projections with the specified values on two slices. |
| Jordan interpretation | The compact triangle family, shorter completion formulas, choice of sector, and the pentagon example are paper arguments. The sector's relative turn still needs to yield a shorter essential family. |

K111–K112 additionally apply on_level with empty fixed set and the
existing [essential_component](../SquarePeg/ContactPasting.lean).
The enlarged same-side contact test, full-circle phase correction and
return bound are paper arguments. The [symbolic tests](../tests/test_paired_angular_transfer.py)
check the pentagon path and algebra only.

The paired cutting function and the exact exchange carrier give
different conclusions. No argument identifies their witnesses.
C4 and ROOT remain open.

## December 15 · Marked kite continuation (K97–K104)

See [constraint ledger](c4-marked-kite-constraints.md) and
[research derivations](../research/2026-12-15-c4-marked-kite-constraints.md).
[MarkedKite.lean](../SquarePeg/MarkedKite.lean) adds projected exact
exchange crossing for a connected set, subcritical exclusion, kite
deficit and protected gap, midpoint face injectivity, and scale excess
at a short-side carrier crossing. The original PR 225 revision 92a7a13 passed the Lean build,
axiom audit and replay. The geometric input (marked fiber degree, no partial
collision and uniform clearance, compactified chord projections,
midpoint recuts and inball incidence) is paper-level. Transfer from
an isolated midpoint, compatibility of distinct fiber witnesses and
unrestricted essential descent are explicitly open.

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

## C4-G — Exact circumcircle incidence and a concrete far-direction separator

[Angular circumcircle direction](../research/2026-12-14-c4-angular-circumcircle-direction.md) uses the essential fixed-handedness triple phase at angular target exp(−3κπi/4) around any p∈Ω. Writing A=p+xe with unit e, H=p−(1+κ i)ye/√2 gives B=p−κ i(x+√2y)e and Q=p+(1−κ i)(√2x+y)e/√2. Thus p lies on the open minor AH arc of the actual square circumcircle, both far vertices have exact distances x+√2y and √2x+y, and their directions are separated by precisely κπ/4. Connected incidence covers any compact connected interior region with those constraints. The genuine B gives R_p≥(1+√2)r_p and D≥(2+√2)r_* (improved inradius ratio ≤0.292893). For interior Q, its ray must extend to a boundary point at least the protected square clearance further out; thus a pair of far rays separated by 45 degrees is necessary, and the diameter bound strengthens by the fixed-curve clearance at side cutoff √(2+√2)r_p. Exterior Q need not have that second radial reach.

Concrete direction separation: on a connected compact interior P with continuous unit field n, forbid far boundary points at (Y−p)·n=0, and require far points at two endpoints to have opposite strict signs, where far means distance≥(1+√2)dist(p,Γ). The connected minor-arc incidence forces continuous nonzero (B−p)·n with opposite signs, impossible. In particular Γ contained in an expanded box [-a−ε,a+ε]×[-b−ε,b+ε], a≥b>0, with protected central segment P=[−a+b,a−b]×{0} in Ω and dist(P,Γ)≥b−ε, satisfies this criterion if (1+2√2)ε<b. The endpoint outward halfspaces have reach≤√2(b+ε)<(1+√2)(b−ε); transverse directions likewise excluded. This handles arbitrarily thin protected box-corridor profiles where the roundness inequality alone fails. Mere Hausdorff closeness to a rectangle without interior clearance is insufficient. The other angular target exp(κπi/4) gives the complementary major arc. If Q exterior, connected incidence over compact interiors cannot switch between the three quarter-arcs H–B, B–Q, Q–A (B,Q never interior targets); exhaustion gives one fixed additional quarter-arc covering Ω. These are separate witnesses. Interior Q may allow switching through Q itself. Three elementary algebra lemmas added; all topological dependencies remain paper-level.

**Current next obligation:** force an unavoidable far-direction separation for an arbitrary hypothetical Γ (handling remote returns and deep concavities), or exploit the two circumcircle arc covers to obtain a protected fourth contact. The earlier minimum-scale gap route remains open. Explicit robust profile exclusion is not a full Jordan-curve proof. PR #215 merged with all final checks green; current work begins from merged main. C4/ROOT OPEN.

## C4-G — Exterior square-edge phase transport and genuine shorter subedge incidence

[Exterior edge phase transport](../research/2026-12-14-c4-exterior-edge-phase-transport.md) extends α continuously over the finite closed exterior via Schoenflies radial projection. For p∈Ω, the quotient of the angular map β_p and this extension has a joint real lift on Ω×exterior (contract Ω and retract exterior to Γ, where the quotient has degree zero). Thus all four cyclic square edge relative classes a,b,c,d, for AH, HB, BQ, QA respectively, are defined when Q is exterior, and sum to zero; a≠0. The signed circumcircle power S=|p−O|²−R² equals uv(cos θ−κ sin θ) in radii and angle of any adjacent pair. Its four locally pinched arc charges are precisely κ times a,b,c,d by the sign derivative at the minor-arc angle −3κπ/4, and sum to zero. These arc charges are constant over the connected interior. This realizes the previous minor/major arc alternative as conserved relative classes.

If c or d is nonzero, the corresponding missing edge VQ has a connected antipodal incidence over every compact connected P⊂Ω, so p∈(V,Q). Signed distance on the segment p→Q has opposite endpoint signs, giving odd one-dimensional zero degree. The compact clopen-degree transport lemma produces one connected genuine contact family X∈(p,Q) projecting onto the chosen incidence component, with p∈(V,X). With r=dist(P,Γ), side s=|VQ| and clearance μ(2r)>0, the exact collinear relation gives 2r≤|VX|≤s−μ(2r), s≥2r+μ(2r). Thus actual shorter genuine subedges cover the interior in a connected relation. The same nonzero edge class gives a connected minor circumcircle arc incidence and odd signed-distance crossing between interior p and exterior Q along that quarter arc, producing four distinct genuine concyclic contacts A,H,B,X. These are separate straight-edge and arc witnesses, not matched at one configuration. Neither extra contact is the missing vertex Q; no shorter essential exact triple is inferred.

If both missing-edge classes vanish, b=−a≠0 and the genuine diagonal AB phase has a lift zero on collapse. In each protected essential A→H phase crossing the difference of the canonical forward A→B offset t and this lift is a constant integer. Passing to a Hausdorff limit of crossings in the compact ordered cylinder gives an essential continuum with ALL its collapse points on ONE diagonal side (t=0 or 1); the two outer-extreme orders must occur for the fixed type. The full-cylinder-crossing alternative can therefore be avoided in this branch. Three supporting Lean algebra lemmas added. The interior-Q branch is not addressed by the exterior retraction; full topology remains paper-level.

**Current next obligation:** for exterior Q with a nonzero missing-edge class, force an exact smaller third contact and essentiality using the new connected subedge and concyclic covers, or contradict their genuine winding/return geometry. With zero missing-edge classes, attack the forced outer-extreme collapse orders. Continue separately with interior Q and the unrestricted direction separation. No general square proof or repeated descent claimed. C4/ROOT OPEN.

## C4-G — Essential subedge phase by contact pasting

[Essential subedge contact pasting](../research/2026-12-14-c4-essential-subedge-contact-pasting.md) closes the *phase inheritance* gap for the exterior nonzero missing-edge class. For any continuous path family P(k,t) from genuine V to exterior Q, constant at original collapse, consider the full compact genuine-contact relation. If its phase α(X)/α(V) admitted a real lift zero on original collapse, extend that lift by Tietze to K×[0,1]. Paste the exterior phase α_e(P)/α(V) on the closed exterior preimage to the exponential of the extended lift on the closed interior preimage. The maps agree on genuine contacts, giving a continuous homotopy from 1 to the essential missing-edge phase, fixed at collapse. Homotopy lifting contradicts essentiality. Thus contact phase itself is essential. Compact clopen component extraction and projection to genuine ordered chord space give one compact connected essential shorter chord family, with relative obstruction at its own coincident endpoints. A subchord collapse need not collapse the original triple.

Apply separately to straight VQ and its minor quarter-circle arc. Every noncollapsed contact has |VX|<s=|VQ|, including X=V; by compactness the maximum subchord length is strictly smaller than s_max=max_K s. At side cutoff λ, straight contacts obey |VX|≤s−μ(λ). Circular contacts obey |VX|≤s−μ(λ)/√2, using s²=a²+b²+√2 ab for a=|VX|, b=|XQ| on the minor quarter arc and b≥μ(λ). One supporting Lean scalar estimate added. Both families now separately have essential phase, hence the previously established connected interior incidence property, not merely pointwise coverage. They need not share witnesses. The attained minimum essential ordered chord scale m_* satisfies 2r_*≤m_*≤M_*/√2. If a minimizing essential triple family has exterior Q and nonzero missing-edge phase, this strengthens to m_*<M_*/√2. The strict inequality is not asserted for a different minimizing label.

At that minimum, in the compact space W of genuine VX with |VX|≤M_*/√2, the locus with either perpendicular completion genuine carries a relative phase lift via the two smaller exact triple lifts. By Tietze and principal correction this lifts the phase in a uniform low-gap neighborhood of that locus. Hence every continuous path family V→Q, constant at collapse and with genuine contacts in W, must contain a genuine contact whose two perpendicular completions are both separated from Γ by a fixed c_0>0, independent of the path family. A continuous admissible path family avoiding all such high-gap contacts would contradict minimality by contact pasting. This is the precise remaining geometric construction, not an automatic descent or a square. Topology remains paper-level; preserve other missing-sign and zero-class branches. C4/ROOT OPEN.

## C4-G — Minimum essential chord exterior-lens obstruction

[Minimum chord exterior lens](../research/2026-12-14-c4-minimal-chord-exterior-lens-obstruction.md) uses the attained genuine ordered chord minimum m_*, which exists for EVERY Jordan curve (the anchored full-circle chord family is essential, and Hausdorff compactness plus angular incidence gives m_*≥2r_*>0). It does not require the inherited proper opposite-side degree for this existence. For m_*/√2<d<m_* the compact genuine chord sublevel of length≤d has a real relative lift l_d. Extend it by Tietze to the pointed disk bundle W_d={(A,Y):A∈Γ, |Y−A|≤d}. Paste the exterior phase α_e(Y)/α(A) to the exponential of that extension on the closed interior preimage. The resulting continuous circle map is 1 at Y=A; radial contraction of each disk and homotopy lifting give a single continuous real lift L(A,Y) on W_d, zero at Y=A, with the exact exterior exponential. This is simultaneous over all anchors and short intermediate points.

For a minimum essential chord family K, the common lens Lens_d(A,B) is the intersection of the two radius-d disks. Both perpendicular completions C,D lie in it. On its bundle J=L(A,Y)−L(B,Y), H=F exp(−2πiJ), with F=α(B)/α(A), satisfy H=1 on the closed exterior and at diagonal. On K_C={C exterior or genuine}, J_C is a relative lift of F; similarly J_D on K_D. If their union covers K and the lifts agree on the overlap, closed pasting contradicts essentiality. Thus at some protected noncollapsed chord either BOTH completions are strictly interior, or BOTH belong to the closed exterior and J_C−J_D is a nonzero integer. In the latter case C,D lie in different connected components of the exterior lens; if square-free, at least one is strictly exterior. Every connected subset of the lens joining them contains a point with H=−1 by the integer branch difference. Compactness gives a uniform c_d>0 distance of all H=−1 points from Γ on the interior side, so this is a protected interior barrier to every such joining path. For any connected compact normalized parameter set S⊂{|z|,|1−z|≤d/m_*}, the phase H(A,B,A+z(B−A)) has the same relative class as F; the earlier localization theorem gives a connected incidence component over S with H=−1, hence protected interior intermediate points for all z, including the two perpendicular positions. These may be distinct chord witnesses. The simultaneous two-interior/separated-exterior alternative is stronger than mere pointwise existence of interior completion witnesses.

A circle of radius a has m_*=2a and disconnected exterior lens for its diameter chord and √2 a<d<2a: every horizontal lens point satisfies |x|<a. This rules out automatic exterior connectivity from the Jordan property alone; the example has genuine squares and is not a counterexample to C4. One supporting Lean midline estimate added. The previous strict m_*<M_*/√2 conclusion is still restricted to an exterior nonzero missing-edge class on a minimizing triple family.

**Current next obligation:** use actual square-freeness and the existing genuine winding/return constraints to exclude the simultaneous interior pair or the protected separated-exterior lens branch, or transfer that barrier into an essential exact triple below M_*. Neither is proved. Preserve the prior exterior zero-class, interior-Q, and direction-sector routes. Topology remains paper-level. C4/ROOT OPEN.

## C4-G — Charged genuine perpendicular crosscuts

[Charged lens crosscuts](../research/2026-12-14-c4-lens-genuine-crosscut-jump.md) converts the separated-exterior lens branch into actual genuine return geometry. For the perpendicular segment CD parameterized on [0,1], j(t)=J(Y(t))−J(C) is integer-valued on the closed exterior preimage T and j(1)−j(0)=N≠0. Each complementary interval (a,b) is a genuine interior straight crosscut UV, with endpoints on Γ and integer charge j(b)−j(a). Only finitely many gaps have nonzero charge by uniform continuity; linearly interpolate j|T on its gaps, then telescope over the finitely many charged gaps (integer-valued continuous function is constant between them). Their signed sum is N. Thus a genuine perpendicular crosscut with nonzero charge exists, with no finite total contact hypothesis.

On the compact mismatch locus the original chord length has positive minimum λ. A charged crosscut contains a half-integer lift witness at distance ≥c_d from Γ, so |UV|≥2c_d. Under square-freeness the original completion clearance max(dist(C,Γ),dist(D,Γ))≥μ(λ/√2)=μ_0>0 gives |CU|+|VD|≥μ_0 and |UV|≤|AB|−μ_0≤m_*−μ_0. Every side distance AU,AV,BU,BV is ≤d<m_*. Hence actual perpendicular genuine chords and four strictly short side chords occur, but their lengths/midpoints are not matched. Both genuine boundary arcs joining U,V must exit the common lens, since J is constant on connected exterior lens sets; the two Jordan subdomains separated by the crosscut each have inradius ≥c_d/2 from the half-disks on either side of the half-integer witness. These are protected genuine return regions, not necessarily on distinct anchor sides.

Choose d' strictly between max(d,m_*−μ_0) and m_*. On actual short triangles (P,U,V) with anchor edges ≤d and UV≤d', the defect τ(P,U,V)=L(P,U)+l_{d'}(U,V)−L(P,V) is continuous integer-valued and zero on U=V. The difference τ(A,U,V)−τ(B,U,V)=J(U)−J(V) is the negative charged jump, independent of the third-edge lift. At least one triangle lies in a noncollapsing component of this short-triangle space. This is a lift cocycle, not automatically the winding index of an arc-plus-chord. Connecting both triangles to U=V while keeping genuine contacts and the cutoffs would contradict the jump, but has not been proved. On any connected compact mismatch base N is constant; the scalar function sign(N)(J(Y(t))−J(C))−1/2 has opposite endpoint signs and odd zero degree, giving a connected protected interior-core relation over that base. Its containing interval need not be charged; connected transport of the charged crosscut endpoint pair remains open. Two scalar Lean lemmas added; topology remains paper-level.

**Current next obligation:** apply the earlier actual paired-cap/winding return constraints to the charged genuine crosscut and its two lens-exiting arcs, to force equality of the short-triangle defects or an essential exact smaller triple. Also retain the simultaneous-interior completion branch; it has not been excluded. No fourth contact, universal geometric contradiction, or repeated descent claimed. C4/ROOT OPEN.

## C4-G — Reciprocal charged crosscuts and subcritical symmetry defects

[Reciprocal crosscut symmetry defects](../research/2026-12-14-c4-reciprocal-crosscut-symmetry-defect.md) uses the ACTUAL pointed disk lift L, with l(P,R)=L(P,R) on genuine short chords and s(P,R)=l(P,R)+l(R,P) integer, symmetric and zero at diagonal. On an exchange-invariant connected short-chord component disjoint from diagonal, the forward offset t has l−t constant integer n and s=1+2n odd. Such a component covers all chord directions, has a parameter-antipodal pair, and under square-freeness meets the selected-sign gate h=0. Separately, an antisymmetric lift on the genuine sublevel exists iff no such exchange-invariant component exists: even defects can be halved and odd components paired by a finite equivariant clopen partition. This does NOT automatically extend to the actual exterior-disk lift; the extension gap is explicitly retained.

For the original charged perpendicular crosscut UV with anchor AB, all cross-distances ≤d imply AB lies in the reciprocal lens of U,V. Define J_rev=L(U,Y)−L(V,Y) on AB. The exact jumps n=J(V)−J(U)≠0 and N_rev=J_rev(B)−J_rev(A) satisfy n+N_rev=s(A,V)−s(A,U)+s(B,U)−s(B,V). Thus if those actual symmetry defects cancel (in particular if all four side chords lie in the diagonal-containing short sublevel component), N_rev=−n≠0. The finite integer gap sum then gives a second genuine interior crosscut A'B'⊂AB, with nonzero reciprocal charge, perpendicular to UV and all cross-distances ≤d. Its length need not strictly decrease from AB. Both true arcs of A'B' leave the lens of U,V; both true UV arcs leave the ORIGINAL lens of A,B. They leave the new reciprocal lens only if its new forward jump is also nonzero, e.g. by cancellation of the four new side symmetry defects. If the two crosscuts intersect internally the actual boundary endpoints alternate; disjoint crosscuts do not alternate. No intersection or matched diagonal length/midpoint assumed.

If N_rev=0, at least one genuine side chord P,R has s≠0. Any such strictly subcritical short chord has its own lens J_PR with endpoint difference s(P,R), forcing a charged genuine interior subcrosscut UV⊂PR of length≤d<m_*. All six distances among P,R,U,V are ≤d because they are collinear. Its two boundary arcs leave the lens of P,R. On the compact lens bundle over the entire chord sublevel length≤m_*, H=−1 is separated positively from Γ; hence all these charged gaps have uniformly positive length. With the SAME short lift in all slots τ(P,U,V)=l(P,U)+l(U,V)−l(P,V), the two collinear triangle defects differ by the negative charge. Therefore either three DISTINCT genuine collinear contacts of diameter≤d have nonzero integer cocycle, or a repeated-anchor case yields s(U,V)≠0 on an actual genuine interior crosscut of length≤d. These are concrete alternatives below the minimum essential chord scale, not contradictions by themselves. Three supporting Lean algebra lemmas added.

**Current next obligation:** apply the earlier genuine winding/return constraints to the reciprocal crosscuts or the strictly subcritical collinear/interior-crosscut defect, to derive an essential exact triple or a matched square. Antisymmetry of an exterior lift, equality of the paired diagonals, and elimination of the simultaneous-interior completion branch are all unproved. Preserve every previous branch. C4/ROOT OPEN. Topology remains paper-level.

## C4-G — Two-anchor exterior lifts and the odd-exchange obstruction

[Two-anchor exterior lift](../research/2026-12-14-c4-two-anchor-exterior-lift.md) addresses the previous genuine-only antisymmetry extension gap. For any d<m_* and P in the finite closed exterior E, extend the real function −L(Y,P) from the compact genuine-contact subset Y∈Γ, |Y−P|≤d to the whole exterior-anchored disk bundle. Paste its exponential on the closed interior preimage to α_e(Y)/α_e(P) on the closed exterior preimage. Contract Y to P within the disk and lift this homotopy from zero. This produces a single real lift l_e(P,R) for BOTH exterior endpoints at distance≤d, zero at equality. Thus the critical exterior relative essential scale equals the genuine chord minimum m_* exactly.

The actual exterior symmetry defect S=l_e(P,R)+l_e(R,P) is integer, symmetric, zero on equality and zero if the whole segment PR is exterior (linear contraction to equality). Its nonzero locus is bounded, since the segment must meet Ω, so its odd locus is compact clopen. An antisymmetric exterior relative lift exists iff no connected component of the odd-S locus is invariant under swap: on an invariant component an integer lift adjustment changes S by an even number; otherwise even defects are halved and odd components paired via finite equivariant clopen partitions. A normalized exterior lift REALLY DOES extend as a real function to the genuine pointed disk bundle by Tietze; hence the lens theorem can be applied with all genuine short-edge symmetry defects zero. Any resulting separated lens mismatch has a reciprocal jump. Changing lifts can change the mismatch locus; no claim that genuine-only normalization extends automatically.

If an invariant odd exterior exchange component K_e exists, its S=s_0 is constant odd. For every interior p the angular relative lift l_p=l_e+a(p,R)−a(p,P) has the same symmetry sum, so g=l_p−s_0/2 is a continuous odd real function on K_e and must vanish. Thus every p lies strictly on a short exterior-pair segment. Over a compact connected interior region P0, equivariant pinch localization of −exp(2πi clamp(g/(2δ),−1/2,1/2)) carries the nonzero equivariant class of −1 modulo exponentials of odd real lifts. Localize to invariant clopen pieces of the exact zero relation; their classes are constant in p and additive, so nested chain partitions give a connected quotient component covering P0. The finite ordered double cover has a connected component surjecting onto it. No invariant ordered component or continuous selection inferred.

For d<d'<m_* push both endpoints slightly into strict exterior by Schoenflies, preserving odd parity and length≤d' (parity invariant on the original exchange component across lift changes). For each exact interior antipodal incidence, apply product zero degree to signed distances on the two half-segments p→P,p→R, retaining only genuine contact pairs with ODD S for the same d' lift. A scalar label lemma replaces negative values outside the chosen locally constant exterior label by their absolute values: the localized mod-two zero degree of that label equals the terminal label's parity. Apply twice and use finite clopen product partitions of the two compact zero sets to obtain odd product degree. Connected degree transport gives one connected genuine short-chord family over P0 with odd S, p strictly between its endpoints, length≤d'<m_* and protected scale on P0. Exhaustion covers cl Ω; smaller push-offs can recover length≤d in a limit for fixed d' lift. These pairs need not be whole interior crosscuts, essential relative to coincidence, or swap-invariant. Three supporting Lean parity/centering identities added. The new topological proofs remain paper-level.

**Current next obligation:** exploit the actual global odd-defect genuine short-chord cover in the exchange-obstruction branch, or the reciprocal perpendicular genuine crosscuts with a legitimately antisymmetric exterior lift in the other branch. Must still force an essential exact triple or a matched square; both-interior lens branch remains open. Preserve earlier exterior zero-class, interior-Q and direction-separation routes. C4/ROOT OPEN.

## C4-G — Equivariant odd genuine-contact transfer

[Equivariant odd-contact transfer](../research/2026-12-14-c4-equivariant-odd-contact-transfer.md) closes the exchange-invariance transfer left open by the two-anchor exterior lift. Fix an invariant connected exterior odd family at length≤d<m_* and a fixed lift at d<d'<m_*. Push both endpoints arbitrarily slightly into strict exterior, preserving the odd defect and length≤d'. On each WHOLE straight exterior segment parameterized by t∈[0,1], signed distance f is negative at both endpoints. On its closed exterior parameter set T, b(t,u)=S(Y(t),Y(u)) mod 2 is continuous, symmetric, zero on diagonal, b(0,1)=1. The localized mod-two degree of (f(t),f(u)) on the selected genuine odd contact pairs 0<t<u<1 is one. Proof: finite ordered clopen chain blocks of the zero set plus the two endpoints give constant parity on block products and zero on each same-block product; no zero-dimensional assumption is needed, so zero intervals are allowed. Each zero block has local degree q_i equal to the XOR of adjacent gap signs. The triangular pair degree is Σ_{i<j} b_ij q_i q_j. Merge adjacent blocks across negative gaps, preserving parity by exterior continuity; degree sums telescope to one on first and last merged blocks and zero on all intermediate blocks. The pair sum reduces to b(0,1)=1. This handles infinite intersections without halving a product count.

The selected compact total relation is invariant under (P,R,t,u)↦(R,P,1−u,1−t). Localized degree of clopen pieces is constant over the connected exterior base and unchanged by the involution. In finite invariant clopen chain partitions, exchanged pairs contribute even degree, so an invariant odd block exists at every nested refinement. Its intersection is connected, invariant and projects onto the entire exterior base. Its genuine ordered pair projection is a compact connected swap-invariant odd family. Taking arbitrarily small push-offs and a Hausdorff limit with the SAME d' lift gives the ORIGINAL length cutoff ≤d, and odd defect excludes genuine coincidence. No continuous contact selection or path connectedness assumed.

Consequently at every d<m_* an antisymmetric relative lift exists on the genuine short chord space iff one exists on the entire exterior short-pair space. This is an existence-level normalization theorem, not extension of every prescribed genuine lift. In the affirmative case the normalized exterior lift really extends to the pointed disk bundle by Tietze, so the separated-exterior lens argument gives reciprocal crosscuts. Otherwise a genuine invariant odd continuum at length≤d exists. On it the earlier square-free completion phase h is odd under swap, so h=0 occurs and both perpendicular completions have the globally selected strict sign. The direction map is onto S¹, parameter offset attains 1/2, and the centered angular lift gives full genuine short-segment interior coverage; these need not occur simultaneously at one configuration. Two elementary Lean parity lemmas added. Ordinary relative phase still has a lift on this family, so odd exchange is not an essentiality contradiction.

**Current next obligation:** combine the genuine invariant short continuum and its selected-sign gate with the opposite-sign proper-degree construction and actual winding/return geometry to force a smaller essential exact triple or a square, or match the reciprocal crosscuts in the normalized branch. Both-interior lens alternative remains open. C4/ROOT OPEN; topology remains paper-level. Preserve earlier routes.

## C4-G — Minimal exchange scale and strict exterior completion descent

[Minimal exchange completion descent](../research/2026-12-14-c4-minimal-exchange-completion-descent.md) fixes a subcritical cutoff d<m_* carrying a genuine invariant odd family and one exterior lift at d<d_1<m_*. Its compact genuine odd locus avoids coincidence by a uniform positive chord cutoff λ_1. Hausdorff compactness and closedness of connectedness, swap invariance and odd parity give an attained minimum e_* of the maximum length of invariant genuine odd continua, 2r_*≤e_*≤d<m_*. Fix a minimizer K. On ANY compact connected swap-invariant subcontinuum K_0⊂K with both perpendicular completions C,D in the closed exterior, n=l(C,D)−l(A,B)−l(B,D)+l(A,C) is a continuous integer, hence constant. Adding its exchanged expression gives 2n=S(C,D)−S(A,B); the completion pair inherits odd symmetry. Its image is an invariant exterior odd continuum of length≤e_*. Under square-freeness max(dist(C,Γ),dist(D,Γ))≥μ(λ_1/√2)=μ>0. Push both completions slightly into strict exterior, moving each by <ε<min((d_1−e_*)/4,μ/8), retaining odd parity for the same lift. The whole-segment equivariant contact transfer produces an invariant genuine odd continuum whose lengths satisfy |XY|≤e_*+2ε−(μ−ε)<e_*, since at least one discarded endpoint portion has the protected exterior clearance. This contradicts minimality. Only one completion needs uniform clearance. No contact selection assumed.

Therefore the closed invariant both-exterior completion locus E_2⊂K contains NO connected invariant subcontinuum; its components are exchanged in distinct pairs and admit a clopen odd selector. In particular E_2≠K, so K contains an actual chord with at least one strictly interior completion. If the earlier selected gate sign σ is exterior, the odd global completion phase h gives h=0 in K with both strict exterior completions. The continuous max(f(C),f(D)) then crosses zero within the same connected K, giving a protected EXACT genuine triple with missing fourth strictly exterior and diagonal between λ_1 and e_*. In fact both ordered real phase levels ±π/4 occur. If σ is interior, the gate has both strict interior completions and this argument does not force a third contact. The new exterior triple is not shown essential relative to collapse, so its smaller diagonal does not contradict M_*. Three elementary Lean parity/strict-length lemmas added; topology remains paper-level.

**Current next obligation:** exploit the clopen ordering of E_2 and the two protected exterior triple levels to force essentiality in a smaller actual triple family (or use another diagonal labeling); handle selected-interior and normalized reciprocal-crosscut branches separately. All-exterior completion exchange at the minimum is eliminated, but general square-free contradiction is not established. C4/ROOT OPEN. Preserve prior routes.

## C4-G — Critical exchange odd reciprocal lens and cylinder separator

[Critical exchange odd lens barrier](../research/2026-12-14-c4-critical-exchange-odd-lens-barrier.md) uses the attained subcritical exchange minimum e_* and chooses e_*/√2<d<e_*. By minimality and the genuine/exterior normalization equivalence, a genuinely antisymmetric exterior lift l_0 exists at cutoff d and extends to the pointed disk bundle L_0. Keep the distinct full exterior lift l_1 at d_1>e_* with fixed odd symmetry sum s_0 on the minimizing K. At each exterior common-lens point Y, n=l_1(A,B)−[L_0(A,Y)−L_0(B,Y)] is an integer, and swapping anchors at the same physical Y sends n to s_0−n, flipping parity. For perpendicular completions C,D, if their two exterior loci cover K and these parity labels agree on the overlap, closed pasting gives a continuous odd {±1}-valued map on the connected invariant K, impossible. Hence either both completions are strictly interior at some chord, or both are closed-exterior with ODD lens jump J(D)−J(C). This strengthens the earlier nonzero mismatch. The invariant odd mismatch locus need not have an invariant component.

The finite signed-gap decomposition on CD gives an actual perpendicular interior crosscut UV carrying odd charge. With all cross-distances≤d, the reciprocal identity for the truly antisymmetric short lift yields an odd jump on AB, hence a charged interior crosscut A'B'⊂AB of odd reciprocal jump. Applying the identity AGAIN to the new anchors A',B',U,V gives exactly opposite odd charges on these two actual crosscuts in their OWN reciprocal lenses. Both pairs' genuine boundary arcs exit the other pair's common lens; every joining path therein meets a uniformly protected half-integer interior core. UV is strictly shorter than e_* by the fixed square clearance; A'B'≤e_* may attain equality. Neither intersection nor matched lengths/midpoints is asserted. The genuine four-side lift cycle is odd and splits into two triangle defects using a lift on UV; changing the short-lift normalization can change individual cycle defects, so no assumption of consistency across arbitrary cutoffs. The odd cycle alone does not contradict minimality.

Independently, K separates the two ordered diagonal ends of the genuine chord cylinder: the map w=exp(2πi(s+t/2)) changes sign under exchange and cannot lift on connected invariant K (a lift difference would be a constant half-integer, negated by a second swap). Thus the homotopic s-coordinate cannot lift. A path avoiding K joining annular ends would supply a simple crosscut whose complement admits a real s-lift, contradiction. Any connected exact triple continuum crossing BOTH ordered diagonal circles therefore intersects K at a genuine noncollapsed triple of length≤e_*. If no exact triple occurs on K, connectedness, the global phase gate and the prior all-exterior strict descent imply the selected sign σ is interior and both completions are strictly interior THROUGHOUT K. The ordered opposite-exterior proper-degree region U^+ from the earlier sweep construction has closure disjoint from K, so its closure cannot meet both ordered diagonal circles. The canonical forward diagonal offset t or t−1 lifts the diagonal phase relative to collapse on that closure. Hence its essential exterior triple boundary family has one-sided ordered collapse and diagonal class zero: the two genuine leg classes satisfy b=−a and the two missing-edge classes d=−c. If one missing-edge class is nonzero both are nonzero; otherwise retain the outer-extreme collapse branch. No claim that full-cylinder crossing is forced.

**Current next obligation:** exploit the mutually odd actual reciprocal crosscuts to force matching, or exclude the one-sided outer-extreme collapse geometry on the opposite-exterior degree boundary. The latter is now the necessary no-short-triple alternative for a subcritical exchange obstruction. Earlier no-subcritical-exchange and both-interior lens branches remain open. Three supporting Lean algebra/parity lemmas added; topological statements paper-level. C4/ROOT OPEN.

## C4-G — Interior-completion winding conservation and forbidden alternating returns

[Interior completion winding parity](../research/2026-12-14-c4-interior-completion-winding-parity.md) addresses the previously surviving no-short-triple branch in which both completions C,D are strictly interior on the minimum genuine exchange continuum K. The actual positively oriented A→B arc closed by B→A defines winding indices n_C,n_D about the two completions. They are constant on connected K, and swap replaces the arc with its complement and exchanges C,D. Additivity to the Jordan winding one gives n_C+n_D=1, so n_D−n_C=1−2n_C is odd. This is a genuine arc winding, independent of real lift normalizations. Polygonal paths C→D in Ω avoiding Γ and transverse to AB show that this difference is the signed sum of actual interior crosscuts of AB separating C from D (a nonseparating crosscut contributes zero and a separating one ±1). There are an ODD number of separating crosscuts at every chord in K. A continuous Schoenflies disk-coordinate path from C to D has compact interior image over K at clearance r_0>0, hence every separating crosscut has length≥2r_0 and their count≤floor(e_*/(2r_0)). Both Jordan subdomains of each such crosscut have protected inradii from the two interior completions' clearances and distances |AB|/2 to the line.

On the actual perpendicular segment C→D, signed distance starts and ends positive. Its compact genuine contact relation splits into clopen true boundary arc labels + (A→B), − (B→A); endpoints A,B cannot occur there. Localized INTEGER scalar degrees satisfy I_++I_-=0 and n_D−n_C=1+I_+, the +1 coming from the oriented straight closing segment B→A. This remains valid with infinite or tangent contacts by finite isolation of the two compact labels and center: away from the center use additivity to the complementary closed loop; at the center the isolated chord contributes +1, or use the complementary chord's −1 if the arc contact coincides with the center. Thus I_+=−2n_C and I_-=2n_C. Each arc has at least 2|n_C| genuine contacts if n_C≠0. Compactness gives uniform interior completion clearance δ>0, so all perpendicular contact pairs have lengths≤e_*−2δ<e_*.

The two ordered MIXED-label contact relations t<u on CD (earlier + later −, or earlier − later +) are compact away from the triangle boundary and invariant under (k,t,u)↦(swap k,1−u,1−t). Both localized product MOD-TWO degrees must vanish: an odd degree permits the existing invariant clopen component extraction to give a connected swap-invariant genuine noncollapsed family of strictly smaller length, contradicting e_*. For finite contacts this says both mixed order pair counts among sign-changing contacts are even, excluding the alternating four-contact pattern +−+− or its reverse. When n_C is odd, the minimal 4|n_C| sign-changing contacts would have alternating labels (each label all exits or all entries), with odd mixed pair count |n_C|(2|n_C|±1). Thus finite sign-changing count≥4|n_C|+2; at least that many distinct contacts even without finiteness. This is a concrete forbidden return pattern on the whole minimum family. Three supporting Lean arithmetic lemmas added; topology remains paper-level.

**Current next obligation:** force an odd equivariant clopen perpendicular contact-pair degree from the true return geometry, or extract a strictly shorter invariant family of the genuine separating crosscuts of AB. The zero winding label n_C=0, nonzero even labels and complex even mixed-order patterns survive. Separating crosscuts can split/merge at tangencies, so their odd pointwise count alone is not a localized degree on a compact endpoint relation; do not assume invariant connected selection. Earlier reciprocal-exterior, one-sided-collapse and no-subcritical-exchange branches remain preserved. C4/ROOT OPEN.

## C4-G — Essential leg crossings of the exchange separator and signed contact-phase localization

[Leg separator contact phase localization](../research/2026-12-14-c4-leg-separator-contact-phase-localization.md) uses the surviving no-short-triple minimum exchange continuum K, whose perpendicular completions are strictly interior throughout. The genuine ordered cylinder complement has distinct lower/upper collar components, so its canonical offset t (or t−1 in the upper component) gives a real relative lift extending by zero at coincidence for ANY compact genuine pair family avoiding K off collapse. Thus every essential leg phase crosses K, and every connected protected phase-band crossing between sufficiently small opposite offsets intersects K. On the opposite-exterior proper-degree essential triple continuum T, the original diagonal phase lifts by one-sided collapse, so the two genuine leg classes are opposite and both essential. Each leg AH or HB separately hits K. At such a witness the original center O and the outer completion T_A=A+H−O or T_B=B+H−O are strictly interior with uniform clearance δ. Original missing Q is exterior with protected clearance μ at side s∈[λ,e_*]. Thus the actual open half-diagonal OQ has a genuine contact X distinct from A,B,H; δ+μ≤s/√2, and |AX|=|BX|<s≤e_* with squared gap ≥μλ/√2. Also |HX|≤original diagonal−μ. This forces extra actual contacts even for zero winding; the two leg crossings need not occur at the same triple. The side bound holds only at the leg-crossing configurations. With fixed cyclic triple order/handedness and six winding labels, the index of the opposite-leg arc loop J_i about O at each corresponding leg crossing is the same fixed r (one of K's completion indices). Differences r−w_i or r−n_i force actual labeled arc crossings on OQ or Oi respectively. No inference that all crossings have these labels.

On the compact center-exterior locus T_0⊂T the first leg avoids K off collapse, so its essential relative phase F has a real lift h_0 there, zero at collapse. Extend h_0 to h by Tietze and set F'=F exp(−2πih), equal to one on T_0 with nonzero relative class. The class localizes to O interior; it can also be localized where both O,T_A are interior, and both opposite leg classes can be corrected simultaneously to inverse phases on the common center-exterior locus. On the compact full genuine contact relation R of X on the closed segment OQ for O∈cl Ω, the corrected phase F' pulled back retains a nonzero class RELATIVE TO R_0=pi^{-1}(T_0). Proof: a hypothetical lift r zero on R_0 gives, locally in the interior-center base, integer labels j=r−a where a is a local argument of F'. The scalar signed-distance zero degrees d_j of the clopen labeled fiber pieces are locally constant and sum to −1 (inside-to-outside). Then g=a−Σj d_j is a continuous real lift on the base independent of the argument choice. Near T_0, compactness and the prescribed zero lift on R_0 make all contact lift values small, hence j=0 with the small principal argument; g extends by zero, contradicting relative essentiality. This does not assume finite zeros or bounded sum of absolute degrees. Compact component extraction retains the prescribed relative obstruction on an actual genuine contact continuum. The relative set R_0 can contain NONCOLLAPSED configurations; no essentiality relative only to original collapse or to coincident endpoints of a projected shorter chord is inferred. Three elementary Lean length/degree-branch algebra lemmas added.

**Current next obligation:** use actual winding and return order to reconcile the prescribed boundary lift on R_0 with smaller genuine chord lifts, or extract an invariant strictly shorter contact family. Neither the odd separating-crosscut count nor the new localized obstruction alone produces a square. Preserve the earlier reciprocal exterior crosscuts, no-subcritical-exchange and nonzero winding branches. C4/ROOT OPEN; topology remains paper-level.

## C4-G — Equivariant separating-winding return transport

[Equivariant separating-winding returns](../research/2026-12-14-c4-equivariant-separating-winding-returns.md) strengthens the surviving both-interior minimum exchange continuum K. The Schoenflies disk-coordinate path from its strict interior completions C to D varies continuously over K, reverses under swap, and has a compact interior image at clearance r>0. The scalar oriented-line residual has a compact clopen zero relation restricted to segment AB (the path cannot meet either genuine endpoint). Its localized mod-two degree is one by the true winding difference n_D−n_C=1−2n_C; polygonal path approximation inside Ω justifies the winding/degree comparison without regularity assumptions. Invariant clopen chain partitions extract one connected invariant interior-witness relation B projecting onto all K, with P∈(A,B)∩Ω and |PA|,|PB|≥r. The selected witness need not itself lie on a separating crosscut.

For exterior endpoints P0,R0 whose straight segment avoids C,D, the intrinsic integer W(C,D;P0,R0) is the real angular difference of β_C/β_D along any exterior path P0→R0 minus its angular difference along the straight segment. The jointly continuous real lift of β_C/β_D on Ω²×E exists by contractibility and degree zero. W is independent of the exterior path and lift, continuous, and preserved by simultaneous reversal of endpoints and winding centers. For genuine pairs W is the difference of actual arc-plus-chord winding indices; W(C,D;A,B)=n_C−n_D is odd. Push A,B slightly exterior equivariantly on B, and use the two rays from the protected interior P to the pushed endpoints. All pair segments lie in a small convex neighborhood of AB avoiding C,D. Selecting the genuine product zeros with odd W has localized mod-two degree one by the two successive scalar exterior-label reductions and finite clopen product partition argument. Invariant clopen extraction and a Hausdorff limit as push tends to zero yield a connected invariant genuine return relation over ALL B with X∈[A,P], Y∈[P,B], 2r≤|XY|≤|AB|≤e_*, and W(C,D;X,Y) odd. Every returned segment thus contains an odd number of genuine separating crosscuts, without assuming it is itself a whole interior crosscut or that P lies in a separating component.

The returned genuine pair projection is a valid invariant exchange continuum, so minimality forces its maximum length exactly e_*. There must be a saturated configuration X=A,Y=B with |AB|=e_*. The exact remaining strictness gap is to exclude saturation at every maximal chord of an invariant returned relation; any such pointwise strictness would give a uniform reduction by compactness. The degree argument alone can return the original endpoints (e.g. a single full interior crosscut), and does not prove shortening. Two supporting Lean arithmetic lemmas added. This includes n_C=0 without assuming perpendicular boundary contacts.

**Current next obligation:** use the exterior-triple leg crossings and genuine half-diagonal extra contacts to eliminate saturation, or construct another invariant odd contact relation excluding the original endpoint pair. The prescribed noncollapse normalization gap of the preceding localized phase transfer is still open. Preserve the exterior reciprocal-crosscut and other earlier branches. C4/ROOT OPEN; topology remains paper-level.

## C4-G — Equivariant outward perpendicular transfer and finite clearance budget

[Outward perpendicular transfer](../research/2026-12-14-c4-equivariant-outward-perpendicular-transfer.md) complements the preceding inward separating-winding return that can saturate. For any compact connected swap-invariant genuine noncollapsed family K with both perpendicular completions C,D strictly interior throughout, extend their two opposite rays from the square midpoint out to a fixed radius R>diam Γ. Both scalar signed-distance residuals start strictly positive and end strictly negative, so the compact genuine product zero relation has localized mod-two degree one per fiber. It is invariant under endpoint exchange combined with exchanging the two ray parameters. Invariant clopen chain extraction gives one compact connected invariant relation projecting onto all K, with genuine perpendicular output pair X,Y on the same supporting line CD, strictly beyond C,D respectively. Thus |XY|=|AB|+|XC|+|YD|, with positive uniform increase for fixed compact K. The output midpoint need not equal the original. No first/last crossing selection and no short-distance lift are required; the output may exceed m_*.

Under square-freeness, fix λ=min initial |AB|>0. On the compact genuine chord space at length≥λ, the maximum of the two completion clearances has a positive minimum μ, since both genuine completions would be a square. Every outward step increases EVERY chord length by ≥μ, and surjection onto the input increases both the minimum and maximum lengths of the output family by ≥μ. The SAME μ applies through repeated transfers since lengths only increase. Therefore at most floor((diam Γ−M)/μ) steps can occur from an initial family with maximum M. Starting with the surviving both-interior minimum exchange family M=e_* gives e_*+μ≤diam Γ. Since the global selected gate sign must be interior, the first output family not entirely both-interior still has an interior gate h=0; connectedness forces min(f(C),f(D))=0, hence an actual protected exact triple with its missing fourth vertex STRICTLY INTERIOR. Its diagonal is at least λ+jμ after j transfers. It has a pointwise finite ancestral chain of actual perpendicular extended genuine pairs from K, not a continuous selection or a connected fiber product of all chains. Thus the all-interior branch cannot continue indefinitely. This is an upward length budget, NOT a strict reduction of the minimum e_* or a square proof.

Independently, maximize the minimum length over genuine noncollapsed invariant continua with a fixed positive cutoff small enough to include the parameter-antipodal family. Hausdorff compactness attains this dual maximum E^up. Outward transfer excludes an entirely both-interior maximizing continuum, even without square-freeness. In the square-free selected-interior case the global gate forces an exact interior-missing triple at length≥E^up. No subcritical exchange assumption is required for this dual observation; the dual maximum of minimum lengths is distinct from the prior minimum of maximum lengths. Two supporting Lean scalar lemmas added.

**Current next obligation:** exploit the actual finite perpendicular chain linking the short exchange family to the protected selected-interior triple, together with the earlier opposite-exterior leg crossings, to transfer the winding obstruction or eliminate inward saturation. Both missing signs now have actual triple witnesses in the surviving branch, but their positions, scales and phase classes are not matched. Neither a smaller essential exact triple nor a square follows. Preserve all earlier branches. C4/ROOT OPEN; topology remains paper-level.

## C4-G — Proper exterior boundary charge (return to the original exact-triple obligation)

[Opposite-exterior boundary charge](../research/2026-12-14-c4-opposite-exterior-boundary-charge.md) returns to the original odd proper-degree component U when its opposite domain is exterior. On S=cl U both finite perpendicular completions C,D belong to the closed exterior, even where the hyperbolic midpoint reaches infinity. On its entire boundary L the genuine H and missing Q are the unordered pair {C,D}. For V=A or B, F_H,V=α(H)/α(V) and F_Q,V=α_e(Q)/α(V) satisfy the exact product identity F_H,V F_Q,V=G_V|L, where G_V=α_e(C)α_e(D)/α(V)^2 extends continuously over ALL S. Extend F_H,V near L via the proper midpoint collar phase, and extend F_Q,V there by division of G_V by that extension. On every sufficiently large compact oriented subsurface W of U containing the proper central fiber, the total boundary winding of F_H,V is the same nonzero odd signed proper degree I, whereas G_V extends over W and has total boundary winding zero. Thus the total boundary winding of F_Q,V is −I for BOTH choices of V. A real lift on L would extend and principal-correct near L, forcing zero total boundary winding on sufficiently large W, contradiction. Both missing-adjacent phases therefore have ABSOLUTELY nonliftable classes on the entire proper exterior boundary, without an additional missing-edge hypothesis. This excludes the globally zero missing-edge alternative for that boundary, not for arbitrary selected or minimizing essential leg subcontinua.

Absolute contact pasting along either straight missing edge transfers this to an actual compact connected genuine chord family with no real lift at all, and maximum length strictly below max_L |AB|/√2 by compactness and the missing-vertex clearance. The minor quarter-circle route also applies separately. In the surviving no-short-triple exchange-separator branch, the original diagonal phase lifts on L, so a single component can be selected where both missing-edge phases are absolutely nonliftable. The H leg phase on that same component need not be essential. Finite protected type/label factorization retains a fixed-stratum relative missing-edge obstruction, but not necessarily the original essential leg class. These distinctions prevent a false elimination of the zero-missing-edge minimum-scale branch.

**Closing criterion, unchanged:** force an actual fourth square vertex at positive length, or obtain a strictly smaller essential family of EXACT three-contact configurations, or contradict the proper-degree component itself. A shorter genuine chord does not meet this criterion. The new result is paper-level topology, not Lean verification; no redundant scalar lemma or new extremal scale added. All previous branches remain preserved. C4/ROOT OPEN.

## C4-G — All square interpretations of a shortened chord and the overlap-cycle test

[All square interpretations contact cycle](../research/2026-12-14-c4-all-square-interpretations-contact-cycle.md) directly addresses the exact third-contact obligation. For an exterior missing-edge family at original diagonal cap M with nonliftable missing phase, choose r covering its straight genuine contacts with r<M/√2 (the strict bound is proved earlier). On the compact genuine short-contact space W of VX at length≤r, test ALL THREE squares containing the genuine chord: the diagonal square with completions P+(1±i)(R−P)/2, and the two side squares with respective completions P±i(R−P),R±i(R−P). All six candidates are distinct off collapse. If the exact-triple sublevel of diagonal≤√2r<M fails to lift, component extraction gives an actual strictly smaller essential exact triple. Otherwise its genuine relative leg lift supplies a lift on EACH of the three closed good-contact loci E_d,E_+,E_−: subtract two triple-leg lifts for the diagonal square; for a side square use −ell(R,P±iv,P) or ell(P,R±iv,R) according to which third vertex is genuine. Uniqueness within each square under square-freeness and coalescence at collapse justify continuity. This covers possible inheritance missed by the diagonal-only test; either other genuine vertex of the inward homothetic side square suffices.

On their union E the three lifts may differ by integers on actual overlaps. For every finite relatively clopen block partition of each good locus, form a finite multigraph with edge weights equal to the attained lift differences on actual block overlaps; in the relative case add a root with zero edges to collapse blocks. Integer corrections on blocks paste the lifts iff all cycle weights vanish (telescoping/path independence). Conversely any continuous lift on E yields such a finite partition by the integer correction values on each compact good locus. Thus nonliftability of E is equivalent to persistent nonzero cycle sums for EVERY finite partition, not a mismatch of arbitrary lift choices. Every nonzero cycle contains an actual protected chord where two different square interpretations have genuine completions (four distinct genuine points, two actual smaller triples); nonzero integer edge differences are bounded away from collapse uniformly because all three lifts vanish there. Four overlap shapes up to similarity/swap/reflection are diagonal+side on same or opposite half-plane, or opposite side-square completions at same or opposite anchor. No square follows from these shapes alone, and the integer weights are not yet actual arc winding indices. Graph walks are not physical paths of genuine triples.

If the combined good locus lifts, extend/principal-correct near it and use contact pasting. There is then a uniform c>0 such that EVERY admissible short path family encounters an actual genuine chord for which ALL SIX possible third square vertices have distance≥c from Γ. Otherwise its contacts lie in the lifting neighborhood. If the good locus fails to lift, the persistent overlap-cycle alternative applies (without a root for the full proper-exterior absolute obstruction). Thus either genuine smaller essential triple, uniform six-vertex gap, or persistent actual overlap cycles. At M_* the first is excluded by definition, but a strict descent from the full proper boundary's larger cap need not contradict M_*. No new extremal scale or scalar-only Lean lemma added.

**Closing criterion unchanged:** eliminate the six-candidate gap or use the true boundary winding and paired-return geometry to turn the persistent actual contact overlap cycles into a smaller essential ACTUAL triple continuum, a square, or a rigorous contradiction. A finite graph cycle alone is not C4b's protected geometric index witness. Earlier branches preserved; C4/ROOT OPEN. The new topological argument is paper-level.

## C4-G — Clamped genuine rotation and physical fixed-radius triple bridges

[Clamped rotation triple bridge](../research/2026-12-14-c4-clamped-rotation-triple-bridge.md) directly attacks third-contact inheritance on a fixed-handedness compact connected original exterior triple family K, with V,H genuine and Q=V+κi(H−V) missing. Let b be its maximal genuine straight missing-edge contact length, and choose b<r<M/√2 where M is its original diagonal cap. Sweep Y over the actual boundary relative to V using the full circle parameter, rotate by κi about V, and radially clamp the result X_r at r. At the parameter of H the output Q_r lies on VQ, and the tail Q_r→Q is exterior (no genuine contacts at distance≥r>b), constant at collapse. Thus its phase differs from the missing phase by a relative real lift. No continuous real argument of the genuine leg is needed.

The compact genuine contact relation splits into the closed unclamped part R_in (|Y−V|≤r), where V,Y,X_r are ACTUAL exact triples with diagonal≤√2r<M, and the closed clamped part R_cap (|Y−V|≥r), where the genuine chord VX_r has EXACT length r. If the smaller exact-triple sublevel fails its relative leg lift, this is a genuine smaller essential triple descent. Otherwise the lift −ell(X_r,Y,V) supplies l_in on R_in; the canonical positive boundary offset supplies u_cap on R_cap. Their overlap difference q=l_in−u_cap is integer with finite image. If every connected component of R_cap meets at most one q label, finite clopen separation extends q as a continuous integer on R_cap and pastes the two lifts. Hence if the full relation cannot lift, a SINGLE compact connected physical fixed-radius bridge meets two distinct q labels on the overlap: it contains two actual smaller exact triples as attachments, with differing branch values. Unlike the previous finite overlap graph, this bridge is an actual connected relation. It need not be path connected, or itself consist of triples.

If a lift of the full contact relation exists, Tietze extension and exterior/interior pasting give a circle map Ψ on K×S¹, equal to one at the relative sweep parameter zero. Its fiber degree n is constant on connected K. Homotopy lifting gives Ψ=exp(2πia)exp(2πint) with a continuous real a zero at t=0. Evaluate at the genuine leg phase and append the exterior tail to obtain [F_Q]=n[F_H], absolutely and relative to original collapse. Therefore if the missing phase is NOT an integer multiple of the genuine adjacent leg phase, EVERY cutoff b<r<M/√2 gives either a smaller essential actual triple or the physical fixed-radius bridge, for every allowed choice of smaller triple lift. In particular this holds when F_H lifts but F_Q does not. The phase groups are torsion-free, so [F_Q]=−[F_H]≠0 permits only n=−1. The earlier proper exterior boundary charge supplies opposite TOTAL winding, not integer independence on a fixed-handedness continuum; degree −1 remains possible. No bridge or smaller triple is claimed unconditionally.

**Closing criterion unchanged:** force actual third contact across the clamp, or contradict the permitted degree relation using the proper-degree boundary. Third-contact inheritance is automatic away from the clamp in this particular sweep, but the clamp need not consist of triples. No smaller essential triple, contradiction or square has yet been established. No new extremal scale or scalar-only Lean lemma added. Topology remains paper-level. C4/ROOT OPEN.

## C4-G — Variable-radius rotation removes reliance on the fixed-loop degree

[Variable-radius rotation obstruction](../research/2026-12-14-c4-variable-radius-rotation-obstruction.md) replaces the single clamp radius by the entire continuous sweep 0≤ρ≤r, with b<r<M/√2 as before. Evaluating the genuine rotating boundary parameter at H and varying ρ traces the straight missing edge up to the exterior tail. Thus contact pasting implies that the full compact genuine contact relation has no relative lift zero at output coincidence (or no absolute lift in the absolute case). This is independent of the earlier possible relation [F_Q]=n[F_H], including n=−1. It does NOT imply a single radius slice fails to lift.

If the smaller actual triple sublevel of diagonal≤√2r fails its relative lift, there is genuine exact-triple descent. Otherwise use that lift on unclamped contacts, which are actual exact triples, and paste it to the small principal chord lift on a sufficiently small closed radius collar ρ≤a (they agree on the overlap by uniform smallness at collapse). On the remaining cap a≤ρ≤r the genuine chord length is exactly ρ, hence its canonical forward phase lifts. Its integer difference from the prescribed lift on the overlap has finite image. If every connected cap component met at most one label, finite clopen separation would extend the integer labels and give a forbidden global lift. Hence a single connected physical cap bridge meets two different prescribed branches, without any integer-independence premise. Throughout the bridge V,X,Y are actual distinct genuine right-angle contacts with 0<a≤|VX|=ρ≤r and |VX|≤|VY|, retaining fixed true cyclic order and three actual winding labels. Attachments may be two smaller exact triples, one triple and one collar point, or two collar points with opposite canonical branches 0,−1. In the first case both exact-triple attachments share the actual winding labels, but need not be connected within the equal-leg space. The other cases do not establish two triple attachments. Longer leg VY need not be short. If collar-only bridges occur for arbitrarily small a, Hausdorff limits give an essential genuine SHORT CHORD family by opposite offset approaches at collapse, not an essential exact triple.

A simple rotating-circle model with a genuine contact at relative parameter 1/4 and a real contact argument −1/4+j shows that pasted loop degree can equal any integer j; it is not automatically the positive planar winding of the rotation. The model has squares and is not a counterexample to the square-free hypothesis or a realization of the original size cutoff. It rules out relying on planar rotation orientation alone to exclude n=−1.

**Closing criterion unchanged:** force essentiality on the equal-leg exact-triple attachments, exclude the mixed/collar escapes by actual winding geometry, or obtain a genuine fourth vertex. The radius sweep removes reliance on the fixed-loop integer relation but does not remove unequal-leg bridges or prove descent. No redundant scalar lemma or auxiliary scale added. Topology remains paper-level; C4/ROOT OPEN.

## C4-G — Two genuine boundary cuts force actual collapse excursions

[Two-cut collapse excursion](../research/2026-12-14-c4-two-cut-collapse-excursion.md) retains both other genuine original vertices H,B on the physical straight missing-edge contact relation R of X on VQ. The original missing phase implies G=α(X)/α(V) has no relative lift zero on ORIGINAL collapse (absolute version also applies). Away from original collapse H,B are distinct from V,X, including noncollapsed X=V contacts. Both cut lifts l_H=τ(H,X)−τ(H,V), l_B=τ(B,X)−τ(B,V) are continuous real arguments of G in (−1,1), zero at X=V. A remote genuine cut point thus cannot by itself cause a relative lifting obstruction. With fixed original cyclic type let U,W be H,B in their forward order from V. Split R off original collapse into the relatively clopen middle sector X on the positive arc U→W avoiding V, and outside sector including X=V. The corresponding phase factors equal G on their own sectors and 1 elsewhere; at least one remains relatively nonliftable.

If the middle factor is essential, compact component extraction yields one connected component of its closure carrying the obstruction. On that same component the canonical forward offset u of X from V must approach BOTH 0 and 1 at original collapse (otherwise u or u−1 extends by zero). The fixed cyclic order V,U,X,W then forces U onto the shrinking arc V→X in the first sequence and W onto the shrinking arc X→V in the second. Thus opposite original cut vertices are actual overshoots on the shrinking arcs, each farther from V than the shorter contact X. If the outside factor is essential, the two cut lifts agree there. Their common value must fail to tend to zero along a sequence at original collapse; after a subsequence it tends to +1 or −1. The canonical cut formula then places BOTH H and B on one shrinking parameter arc between V,X. Its diameter is at least √2|VQ|>√2|VX|. These are actual prescribed arc orders and genuine excursions, not abstract integer lift mismatches; no conclusion of unbounded diameter ratio, comparable collapse scales or winding contradiction.

On the full variable-radius right-angle relation, cutting at the longer genuine leg point Y similarly gives a continuous real argument even at X=V whenever Y≠V. If the full relative lift is impossible, a sequence with both legs collapsing and Y on the shrinking parameter arc between V,X is necessary (otherwise the cut lift extends by zero at full collapse). This excludes attributing the obstruction solely to a remote third point, but does not remove every mixed/collar bridge label of the previously prescribed smaller exact-triple lift. No equal-leg inheritance follows yet.

**Closing criterion unchanged:** apply the actual paired-cap/winding constraints to these prescribed shrinking excursions and prove smaller essential exact-triple descent or fourth genuine square contact. The finite diameter ratio and explicit order alone are not a contradiction. Earlier branches preserved; no new auxiliary scale or scalar-only Lean lemma added. Topology remains paper-level; C4/ROOT OPEN.

## C4-G — Middle-sector actual shrinking winding and crossed-return parity

[Middle-sector forced genuine winding](../research/2026-12-14-c4-middle-sector-forced-genuine-winding.md) checks the actual winding hypotheses of the preceding two-cut overshoot result. Normalize V=(0,0), H=(1,0), B=(1,κ), Q=(0,κ), X=(0,κt) with 0<t<1. In the essential middle sector the actual cyclic order is V,U,X,W with {U,W}={H,B}. The oriented determinants of the genuine subtriangles (V,U,X) and (V,X,W) have opposite signs κt and −κt. One is therefore geometrically reversed relative to its positive boundary order, and its true three arc-plus-chord indices sum to one. Finite phase-factor refinement by its winding vector preserves essentiality on one compact connected contact continuum, with the same reversed triangle and fixed nonzero index label. The canonical offset u of X from V approaches both 0 and 1 at original collapse. In these two sequences the selected retained vertex U or W is the local parameter middle vertex in one and is not the middle in the other. Thus any fixed nonzero index of the selected subtriangle must occur on a genuinely shrinking opposite arc on at least one sequence, about an actual nearby genuine anchor. This gives the genuine winding premise even when the ORIGINAL square triple and missing-vertex index vectors vanish. It does not prove a paired winding at common comparable scales or the final C4-A matching implication.

For J_0=(V,U,W), J_1=(V,U,X), J_2=(V,X,W), the genuine indices at V obey n_V^0=n_V^1+n_V^2, because splitting the original arc U→W at X changes the closing 1-cycle by a triangle whose convex hull avoids V. If n_V^0=0 and one new index at V is nonzero, the two genuine arcs U→X and X→W have opposite nonzero winding about the SAME genuine anchor V. Slight trimming at their common X gives disjoint compact actual supports preserving the indices. Both shrink on a collapse sequence if its long complementary gap is neither of these two arcs, which is not automatic. A nonzero new index at V is also not automatic (the reversed triangle's index may occur at another anchor).

Independently, for disjoint compact genuine return arcs I=A→B and J=C→D whose straight closing chords cross transversely, the actual index differences satisfy (ind(I+[B,A],D)−ind(I+[B,A],C))+(ind(J+[D,C],B)−ind(J+[D,C],A))≡1 mod 2. Approximate the two arcs in disjoint neighborhoods by transverse polygonal paths preserving the four indices. Their closed-loop mod-two intersection is zero, so if their two arc/other-chord intersection parities are x,y, then x+y+1=0. The two winding differences are x+1 and y+1, giving the identity. This forces an odd winding difference about actual opposite endpoints whenever crossed returns occur, and a shrinking genuine winding witness if both return arcs shrink. It does not guarantee both wound arcs or crossed short returns in every collapse order.

**Closing criterion unchanged:** use these certified actual winding labels in the earlier paired-cap geometry, or eliminate the outside-sector pure overshoot (which can follow the geometric convex order). Neither the new reversed triangle nor the paired winding is an essential smaller exact square triple; the equal-leg and fourth-contact implications remain open. No new extremal scale or scalar-only Lean lemma added. Topology remains paper-level. C4/ROOT OPEN.

## C4-G — Exact ellipse countermodel blocks the local outside-sector shortcut

[Outside-sector ellipse countermodel](../research/2026-12-14-c4-outside-sector-ellipse-countermodel.md) rules out a local implication rather than claiming a new global proof. The ellipse x²−xy/2+y²−x−y/2=0, restricted to its connected arc x≥0, contains V=(0,0), H=(1,0), B=(1,1), Z=(1/2,1), Y=(1/5,4/5), X=(0,1/2) in that positive order. The missing square vertex Q=(0,1) is exterior to the full ellipse. Both strict missing-edge returns X,Z and the perpendicular-diagonal return Y are present. All six original genuine-anchor and missing-vertex winding indices are zero for the full ellipse, by convexity. The retained excursion contains both H,B between V,X, with diameter/chord ratio≥2√2. Nevertheless the entire retained ARC is square-free: in centered coordinates the quadratic matrix is positive definite; the opposite-square-vertex equations force the square center to coincide with the ellipse center (3/5,2/5), and the quarter-turn equations force the half-diagonal coordinates a,b to satisfy ab=0 and a²+b²=2/5. The unique full-ellipse square has a vertex at x=3/5−√(2/5)<0, which is excluded. Submitted the exact algebraic exclusion as c4g_ellipse_excursion_no_square in ConstraintSpace.lean; CI status not yet verified.

**Failed local shortcut:** outside-sector convex order + finite overshoot + zero winding + actual returns on BOTH missing edges and the missing diagonal do NOT force a square within the excursion. The full ellipse has a square, and the example does not realize the global essential phase or a fixed globally square-free Jordan curve. Therefore it is not a counterexample to the conjecture or to the full inherited C4 premises. The actual global essential phase and complementary boundary must be used to go beyond the local constraints. Middle-sector forced genuine winding remains intact. Do not repeatedly try this false local implication. Next target: transfer the obstruction through the actual complementary arc or the globally connected phase family, rather than local finite contact matching alone. C4/ROOT OPEN.

## R4 — User's moving-center / moving-curve four-pin route

[Moving-center four-pin degree](../research/2026-12-14-moving-center-four-pin-degree.md) is a separate route, preserving the C4 branches. Fix the square vertices at ±(1,0), ±(0,1) and normalize Γ'=R_{−θ}(Γ−O)/r, or equivalently move/rotate/expand the four equal pins O±ru,O±rJu with r>0. The center O is free in the plane; no fixed intrinsic center or interior-center restriction. Choose a continuous defining f equal to −|z|² far outside, positive in Ω, negative outside, zero exactly on Γ. For a_j=f(P_j) use A=a1−a3, B=a2−a4, physical vector D=Au+BJu, C=a1+a3−a2−a4, common mean m. Balance D=C=0 means all four values equal. The square requires additionally m=0.

Under the quarter-turn D is invariant and C reverses sign. Thus (D,C) is a section of the rank-three bundle over the center disk times orientation circle modulo π/2, with two trivial coordinates and one sign-twisted line. At sufficiently large center radius D=−4rO on the boundary. Homotope f to −|z|² and then perturb the reference third coordinate to cos(2θ), a section with one simple orientation zero. The reference has exactly one transverse zero; standard relative mod-two section index gives total balance index ONE for every positive r. A direct alternative existence proof splits the odd plane D-zero degree by sign C and uses the quarter-turn exchange. On any finite positive radius interval, localized indices of clopen pieces of the compact balance relation are constant; nested odd clopen chain blocks extract a single compact connected balance family projecting onto the entire interval. At r>diam Γ/2 all balanced common values m are negative. A positive value on the same connected family would force an actual square by continuity, but positivity on that component is not established.

For the interior defining function f=1−|φ|² with a Riemann map φ:Ω→unit disk, p=φ^{-1}(0) is the sole critical point and its Hessian is negative scalar. On a small fixed interior center disk around p, D/(2r)→∇f uniformly and D is strictly inward on its boundary for small r. Homotope locally to (−4r|φ'(p)|²(O−p),cos(2θ)); the local positive balance index is ONE. If Γ is square-free, positive/negative balance subsets are clopen on every positive radius interval, their indices constant. Since sufficiently large r has no positive balance, the TOTAL positive index is ZERO for every r. The local odd positive index at small r must be canceled by another odd positive subset outside the center disk. As r→0 its centers necessarily approach Γ (otherwise D/(2r)→∇f≠0 at an interior limiting center), with common positive level tending zero. This is the exact remaining near-boundary compensation/noncollapse obstacle. Balance existence and finite-interval continuation are unconditional paper-level results; no square or Lean verification of the topology asserted.

**R4 next target:** exclude the compensating positive index near Γ, or force a connected balance component to cross m=0 at positive r. The existing C4 winding/clearance work may help control that degeneration; no bridge yet proved. Preserve C4 and all earlier branches. ROOT OPEN.

## R4 — Quarter-turn group algebra and actual adjacent contacts

[Quarter-turn group algebra](../research/2026-12-14-r4-quarter-turn-group-algebra.md) formalizes the user's abstract-algebra suggestion. Every nondegenerate unordered square is the C4 orbit O+{v,iv,−v,−iv}, equivalently the four roots of (z−O)^4=w with w=v^4≠0. The invariant w removes equivalent quarter-turn orientations; its zero is precisely collapse. A distinguished fourth root cannot be selected globally around w=0. The four defining-function values decompose into the trivial mean m, two-dimensional opposite imbalance (A,B), and alternating imbalance C. A quarter-turn sends (A,B)→(B,−A), C→−C, leaving m and v(A+iB) invariant. This recovers the twisted bundle underlying the earlier odd balance index; the mean m=0 remains the missing equation.

For EVERY prescribed O∈Ω, the actual boundaries Γ and O+i(Γ−O) intersect. Their interiors both contain O and have equal area. Disjoint boundaries would imply strict nesting and a positive-area open difference, contradiction (no assumption of boundary area zero). Thus an adjacent pair O+v,O+iv of genuine pins exists at radius≥dist(O,Γ)>0. If Γ has half-turn symmetry about O, the other two pins are genuine as well, proving square existence for all centrally symmetric Jordan curves without star-shapedness. Its symmetry center is interior by Brouwer on the closed Jordan disk and the fact that an orientation-preserving circle involution with a fixed point is identity. This is a special case, not a general proof or novelty claim. For quadratic ellipse f=1−(z−c)^T T(z−c), T=[[a,b],[b,d]] positive definite, balance forces O=c, rotation solves (a−d)cos2θ+2b sin2θ=0, and radius squared is 2/tr(T). No such quadratic assumption on Γ in general.

**R4 next target:** on the actual adjacent-contact relation force simultaneous vanishing of the two opposite contact defects, or exclude the compensating positive near-boundary index from the earlier R4 theorem. Symmetry averaging changes the boundary and cannot establish exact contacts on Γ. All results paper-level, earlier C4 branches preserved. ROOT OPEN.

## R4 — Contradiction forces a connected central-to-boundary collapse bridge

[Central-to-boundary bridge](../research/2026-12-14-r4-contradiction-central-boundary-bridge.md) develops the user's existential contradiction formulation. Assume no nondegenerate square. Compactify the positive balanced zero relation of the R4 defining function f=1−|φ|² in Ω by taking its closure at r=0, retaining the orientation circle. Any zero-radius limiting center is either the unique interior critical point p=φ⁻¹(0) or a point of Γ, by uniform D/(2r)→∇f on compact interior subsets. The two compact collapse types are disjoint. If no connected component met both, compact clopen separation would isolate the central collapse subset from the boundary collapse subset. The localized index of that clopen piece is ONE at small positive r (by the previous isolated central positive index) and ZERO at r>diam Γ/2, where no positive balanced square exists. Index constancy at all positive radii contradicts this. Hence one compact connected positive balance continuum joins central collapse to boundary collapse. For any 0<a<b<dist(p,Γ) it contains a connected crossing of the center-distance band a≤|O−p|≤b, protected from r=0 and m=0 by compactness. This is an actual positive-radius interior portion, not merely separate odd index contributions at unrelated centers. The entire bridge can nevertheless return to r=0; it need not be a path or graph over radius.

A conformal estimate restricts the boundary end. For interior center O with |φ(O)|≥1/2, d=dist(O,Γ), normalize h(ζ)=[φ(O+dζ)−φ(O)]/[dφ'(O)]. Koebe growth and Cauchy estimates give |h(ζ)−ζ|≤9|ζ|² for |ζ|≤1/128, and Schwarz-Pick gives |dφ'(O)|≤1. If 0<r≤d/128, one of the two opposite pin pairs has squared-modulus difference with leading magnitude ≥√2|dφ'(O)|(r/d), while the total error is ≤40|dφ'(O)|(r/d)². Thus balance is impossible. Properness gives |φ(O)|≥1/2 near Γ; an exterior center with interior pins already has distance≤r. Consequently the boundary-collapse end satisfies dist(O,Γ)≤128r and all four pin distances≤129r. This is scale comparability in one direction, not o(r) clearance or a positive lower bound for r at the boundary.

**Exact R4 contradiction target:** rule out the connected positive central-to-boundary bridge or its scale-controlled collapse on the actual Γ. No enumeration of centers/angles, no new extremal scale, and no auxiliary scalar-only Lean result. The connected bridge is forced by square-freeness, but its impossibility has not been established. Topology and conformal argument paper-level. All C4 work preserved; ROOT OPEN.

## R4 — Interface to the existing nested-cap theorem

[Nested-cap bridge interface](../research/2026-12-14-r4-nested-cap-bridge-interface.md) reopens the actual nested-caps, relative-caps, paired-winding and cap-depth sources in response to the user's nesting suggestion. The old theorem requires nonvanishing signed-action concentration and high common winding on paired genuine flanks; it has angular and nested-cap alternatives. The cap disks have genuine boundary arcs outside a common seam and trap an actual flank endpoint. They are not known to surround the R4 boundary end. NestedCap.lean checks finite estimates, not global noncollapse.

In the R4 compact connected central-to-boundary bridge K under square-freeness, take a component K0 of K minus the boundary-collapse set containing a central collapsed point. Boundary bumping gives an actual limit in the boundary-collapse set, with center P and positive-radius configurations of K0 whose four pins converge to P. This avoids following a zero-radius boundary component to an unrelated point. K0 is connected and its pins lie strictly in Ω, also at central collapse. For any sufficiently small conformal crosscut J cutting off a cap U attached to P and excluding p, signed distance to J (positive on the cap side) has four continuous permutation-invariant ordered pin values. All are negative at central collapse, positive near P, hence each crosses zero at positive radius. At a zero of the mean of the two middle ordered values, either two distinct pins hit J simultaneously, giving r≤diam(J)/√2≤length(J)/√2 for finite length, or exactly two pins are strictly inside and two strictly outside, giving r≤diam(U)/√2. Orthogonal circular crosscuts in the disk chart meet each concentric level in at most two points; the two inside pins are consecutive on the actual level arc. If they are opposite square vertices, the level cyclic order is nonconvex and a reversed subtriangle has nonzero genuine level winding. Transfer of this witness to the original Γ is not automatic.

Conditionally align an actual old nested-cap stack U_1⊃...⊃U_N with p outside U_1 and P strictly inside U_N. The same ordered-value argument applies to signed distances to each full cap boundary. Positive pins cannot touch its genuine Γ part, so every occupancy threshold is attained through the common seam E=B(q,δ) at positive radius. Each disk has either a two-pin seam contact with r≤√2δ, or a strict 2/2 split. At a cutoff r0>√2δ, each threshold has exactly one seam pin; the four distinct occupancy types occur, without asserting a chronological path. Multiplicity cannot be converted into variation by simply counting caps, since one pin in the seam can meet several bases. No application of the old genuine chord cap-depth theorem to interior pins.

**Remaining nesting obligation:** localize an actual high-winding nested stack at a boundary end of K0 and exclude sequential entry / simultaneous small-radius seam occupation using the common-level square constraint. Alternatively derive a protected lower radius at a forced double seam crossing. The unconditional conformal-cap crossing theorem and conditional old-cap interface sharpen the test, but the old nesting theorem does not yet contradict the bridge. No extra extremal scale or scalar-only Lean lemma; topology paper-level. C4 and ROOT OPEN.

## R4 — Audit of previous constraints on the actual collapse family

[Existing constraint compatibility](../research/2026-12-14-r4-existing-constraint-compatibility.md) identifies K05 as exactly the fourth-power square invariant in R4, with collision of two different original unordered chords equivalent to a square. K06 and uniform conformal approximation give μΓ(√2r0)≤ε(s)=max|F(se^{it})−F(e^{it})| for any balanced level square of radius r≥r0; hence sufficiently high levels exclude all protected radii under square-freeness. Existing MovingCurveExtraction.lean is conditional on noncollapse. K03 null area does not exclude a thin balance relation.

The previous good-scale-window bounded-turning proof applies directly to the SAME actual R4 boundary-collapse sequence, since all four conformal arguments lie in a shrinking interval. In any linear order of four square vertices a contiguous block has geometrically adjacent endpoints and contains a diagonal pair. Its genuine level arc has diameter/chord ratio≥√2. Consequently every R4 boundary end has arbitrarily small genuine interior-level arcs violating every local uniform turning bound K<√2. A uniform bound K<√2 on actual conformal levels near an endpoint excludes collapse there; if available locally at every boundary point it proves existence by the bridge contradiction. This is a conditional criterion, not a general property. For the corresponding original boundary arc with turning bound K<√2 the estimate (2−√2K)r≤2(K+1)ε(s) shows the relative approximation error cannot be o(r) on that sequence. Finite overshoot is not high winding.

K08–K11 use the right conformal framework and allow concentration along prescribed depths but not necessarily at the R4 collapse point. K12/K16 and K13 require actual high-winding and common-scale hypotheses; K07/K14/K15 supply constraints at protected cutoffs, not an uncontrolled shrinking radius. **Priority:** use K05/K06, the forced connected bridge and this actual level-turning obstruction, seeking exclusion of every possible boundary end or a protected chord-map collision. The old nesting witnesses must be matched spatially and at compatible scales; sequential entry remains open. No full contradiction, no new scalar-only Lean result. Paper-level, C4 and ROOT OPEN.

## C4-G — Main route resumed: physical opposite degree and signed midpoint half-incidence

[Physical opposite degree and half-diagonal alternative](../research/2026-12-14-c4-physical-opposite-degree-and-half-diagonal.md) returns to C4-G, with R4 preserved as an aside at the user's request. In the selected-interior/opposite-exterior proper odd-degree component U, choose the exterior disk chart ψ sending infinity to zero. For the two finite exterior completions C,D on S=closure U, ψ(C)+ψ(D) has the same nonzero odd INTEGER index I as the hyperbolic midpoint at infinity (interpolate its strictly increasing radial Klein weights; compact zero fiber). It never vanishes on L=S\U: one term has unit modulus, the other strictly smaller, or both coincide at collapse. For any p∈Ω, homotope its unit directions to β_p^ε, β_p(Z)=(Z−p)/|Z−p|, with ε the degree sign of ψ on Γ, using the jointly continuous lift of their quotient. Simultaneously replace the weights |ψ(Z)| by w(Z)=1/(1+dist(Z,Γ)). The genuine H term on L always has weight one versus the strictly smaller Q term, so no boundary zero. Thus the physical sum G_p=w(C)β_p(C)^ε+w(D)β_p(D)^ε has the SAME integer index I. Its zeros are precisely p∈(C,D) and dist(C,Γ)=dist(D,Γ)>0, at one fixed odd-π real completion-phase level of U. Compact clopen degree transport yields a connected component over every compact connected interior target region; exhaustion yields a compact connected relation over the closed Jordan disk, with actual protected interior witnesses. The earlier selected gate and opposite gate now both have physical segment incidence, although the opposite segment endpoints are not genuine.

For p outside M(L), M=(C+D)/2, let J_p be the ordinary integer midpoint index of M-p on U. Homotope the physical weights separately to |Z−p| and 1/|Z−p|, keeping the same unit directions. The two final zero fibers are M=p and their integer indices are εJ_p and −εJ_p, respectively (the inverse weight sum is the conjugate of (C+D−2p)/((C−p)(D−p)) for ε=+1). Nonzero complex multiplication preserves degree; conjugation reverses. As I≠0, at least one homotopy must acquire a boundary zero. If J_p is even, BOTH must. On L a boundary zero is a genuine exact triple, and opposite directions place p in (H,Q). The plus weight equality forces |H−p|<|Q−p|, hence p∈(H,M); inverse forces p∈(M,Q). At p∈M(L) an exact triple is already centered there. Consequently every interior p is on the missing diagonal of an actual triple in the SAME proper boundary, with two distinct open half witnesses if J_p is even and no boundary triple is centered there. If J_p is odd there is a centered opposite-exterior two-contact configuration in U as well as at least one boundary half witness. At the Q-side witness |AB|>2(dist(p,Γ)+dist(Q,Γ)), a protected positive scale. These witnesses need not coincide in center, scale or winding labels.

**Main C4 priority:** exploit these physical gate and signed midpoint alternatives to force a fourth genuine contact or an essential smaller exact triple, or contradict the original proper degree. Do not infer J_p=0 without proof, or count an odd midpoint index as an actual square. The opposite-interior branch remains separate. This is paper-level topology, no redundant scalar Lean lemma, no C4/ROOT closure. R4 remains separate and all earlier branches are preserved.

## C4-G — Global fourth-contact charge and connected crossed-diagonal transport

[Global fourth-contact degree](../research/2026-12-14-c4-global-fourth-contact-degree.md) resumes the user's principal objective using actual extra contacts. On the SAME full opposite-exterior proper boundary L, the genuine H phase relative to A has total boundary winding I, and missing Q phase relative to A has −I. Their quotient α_e(Q)/α(H) has charge −2I≠0 and no absolute lift. Contact pasting along the full missing diagonal H→Q transfers this to the genuine contact phase α(X)/α(H) on the full compact relation. Take the closure R* of actual X≠H contacts; a relative lift zero at X=H there would paste with zero on the trivial H section to give a forbidden full lift. Component extraction therefore yields ONE compact connected essential K4 of actual four-distinct-genuine-contact configurations off its coincidence subset, with HX perpendicular to AB and max|HX|<max_L|AB| by compact strict clearance. Unlike the earlier four-contact result this uses no all-zero winding premise. The cut at A supplies a lift off original triple collapse, so K4 must contain original collapse, though its own trivial-contact subset can also include noncollapsed original triples. The HX phase is essential relative to its own coincidence, not merely an obstruction on a prescribed noncollapsed bad set.

Apply existing relative phase localization to H,X on K4. For EVERY compact connected interior region P, one compact connected actual four-contact incidence component covers P with p∈(H,X), X∈(H,Q), 2dist(P,Γ)≤|HX|<|AB|, and |AB|−|HX|=|XQ|≥μΓ(√2dist(P,Γ))>0. This is genuine perpendicular shorter-diagonal coverage on the original curve, not coverage by a missing segment. It does not force X beyond the original center.

Upgrade the physical signed midpoint half-incidence theorem: on compact connected P disjoint from M(L), J_p is constant. For either of the two weight homotopies whose integer endpoint indices differ, its boundary zero relation on L×P×[0,1] has a single connected component projecting onto all P. To prove this without assuming L a manifold, localize signed two-dimensional zero degree on the cylinders ∂W×[0,1] for large compact oriented exhaustion subsurfaces W of U. Clopen pieces of the boundary zero relation isolate all sufficiently near-boundary zeros by compactness. The localized degrees are independent of sufficiently large W by the oriented zero-set cobordism in (W_b\int W_a)×[0,1] (generic transverse approximation, selected compact one-dimensional zero set, no end-time zeros). They are locally constant in p, additive on clopen partitions, and vanish for a piece missing a fiber. Total equals the nonzero difference of the endpoint indices; nested clopen refinement gives a connected universal component. For even J_p both homotopies have nonzero mismatch. Whenever the inverse-weight mismatch is nonzero, its component lies on the actual Q-side half p∈(M,Q). Apply the existing odd scalar contact degree on p→Q over that SAME connected component; get one connected genuine four-contact relation covering P, with M∈(H,X), p∈(M,X), AB and HX genuinely crossing perpendicularly, |HX|<|AB|, |AX|=|BX|<|AH|. This is protected at positive scale. It is not asserted essential relative to collapse or identical with K4. The H-side component and Q-side component may differ; no continuation through M(L) claimed.

**Main closing target:** on the actual K4 the shorter square has diagonal HX and homothetic completions A'=H+t(A−H), B'=H+t(B−H), t=|HX|/|AB|∈(0,1). If both become genuine at a nontrivial configuration, this is an actual square. If the locus where either is genuine retains the HX relative obstruction, the previous smaller-triple lift subtraction gives an essential actual triple of smaller cap than max_L|AB|. This is not automatically descent below the global M_* (which need not equal the full L cap). Need force completion inheritance using the nonzero global charge and connected crossed-contact relation, or contradict the original proper degree. The local ellipse/polygon countermodels remain valid; no conclusion from mere local fourth contact. Opposite-interior branch separate. Topology paper-level; no redundant scalar Lean lemma or C4/ROOT closure. R4 kept as aside.

## C4-G — Homothetic completion branch bridge and separator exclusion

[Homothetic completion branch bridge](../research/2026-12-14-c4-homothetic-completion-branch-bridge.md) tackles the actual missing completions P=A', R=B' of HX on the essential K4. Put b=max|HX|<M=max_L|AB|. Failure of the relative leg lift on the whole exact-triple sublevel <=b is already strict essential triple descent below M. Otherwise its lift ell gives a SINGLE normalized phase lift ell_E=ell(H,X,Y)−ell(X,H,Y) on E={P or R genuine}, with unique genuine Y off X=H and continuous coalescence there. Extend/principal-correct to ell_N on a neighborhood of E; let g=min(dist(P,Γ),dist(R,Γ)). For every sufficiently small c>0 the set g<=c carries ell_N. Each of the four fixed sign sectors with g>=c is compact and |HX|>=√2c. On its overlap g=c, q=ell_N−u(H,X) is a bounded integer label. If every component met at most one label, finite clopen extension would paste u+j to ell_N and lift all K4, contradiction. Hence a SINGLE compact connected four-contact bridge B_c with both homothetic completions at clearance>=c in one fixed sign sector meets two different prescribed labels. Taking c→0, fixed signs and fixed two labels, gives a compact connected limit with two attachments on E. Either both are actual noncollapsed smaller exact triples, one is such a triple and the other HX coincidence, or both are HX coincidences with opposite forward-offset approaches and labels 0,−1. Only the last case directly gives an essential limiting CHORD continuum (via principal-corrected lift and endpoint difference); the other cases do not yet give essential exact triples. HX coincidence need not be original triple collapse.

In the earlier no-exact-triple minimum-exchange branch, the actual compact ordered separator K_ex has both perpendicular completions strictly interior. Any B_c with at least one strictly exterior homothetic completion avoids K_ex under the genuine projection (H,X). In the two-coincidence limit its connected images would meet both end collars, impossible by separation. Thus the two-collapse escape is excluded in (+,−),(−,+),(−,−) **conditional on that separator**. The both-interior case and mixed/exact attachment bridges remain. This narrows the actual completion-inheritance obstruction, not a proof of it. No fourth square vertex or essential smaller exact triple obtained; no inference that b<M_*. R4 independent, no new scalar-only Lean, topology paper-level. C4/ROOT OPEN.

## C4-G — Connected interior-missing exact triple ladder from the both-interior bridge

[Interior triple ladder](../research/2026-12-14-c4-interior-triple-ladder-from-homothetic-bridge.md) attacks the remaining both-interior two-coincidence sector of the homothetic completion bridge. Under the earlier no-exact-triple exchange-separator premise, the connected projected bridges must meet K_ex, so their global completion phase is in the CENTRAL both-interior interval |h|<π/4; the noncentral both-interior intervals are excluded too. At least one of the two marked HX-collapse approaches is original-triple collapse: the constant indicator of A on the open forward H→X arc places A on the shrinking arc at one mark, hence |AH|=|AB|/√2→0.

At that mark choose the order (A0,B0) of the original diagonal with offset v approaching the same cylinder end as u=τ(H,X), and δ=τ(H,A0)+n→0 for a fixed n∈{0,−1}. On each connected protected bridge B_j interpolate genuine chord parameters by first endpoint phase α(H)exp(2πisδ) and forward displacement (1−s)u+sv. These are actual noncoincident genuine pairs on Γ, from HX (both completions inside) to A0B0 (one genuine and one exterior completion). The scalar min of the two signed completion distances has endpoint signs +,−, so a connected odd zero-degree transport gives one compact connected genuine exact interior-missing triple family T_j covering B_j. In the central sector one can instead use π/4−|h| for the first central phase boundary. At the selected original-collapse mark the entire interpolation collapses uniformly; at a middle fiber u=1/2 the original diagonal length is bounded below, so both endpoint offsets u,v and every interpolated offset stay in a fixed compact subinterval of (0,1). Hence T_j also has a protected positive diagonal ≥λ0. Hausdorff extraction yields one compact connected actual interior-missing triple ladder from the SAME original collapse point to protected scale, containing every intervening length. Every interior-missing triple has global diagonal cap D_int=max(D/2,D−μΓ(D/(2√2)))<D=diam Γ: for length ≥D/2 extend the genuine-completion→interior-missing-completion ray past the latter to a genuine boundary exit. This is below D, NOT necessarily below the original M or M_*; intermediate genuine boundary pairs may exceed b.

If both marked endpoints are original collapse, do the interpolation twice to shrink at the two respective offset ends. This gives two ordered actual interior-missing triple banks with respective collapse offsets 0 and 1. If their Hausdorff limits share a noncollapsed ORDERED triple, their union has no relative diagonal lift: a hypothetical lift extends/principal-corrects near the union, differs from the canonical offset by constants 0 and −1 on the two connected approximating banks, impossible at a common protected limit. The standard two-leg lift subtraction then gives a genuinely essential exact-triple family at cap ≤D_int. Matching and a cap below M or M_* have NOT been proved. If only one mark is original collapse the second bank is not assured. The new connected ladder is not itself claimed essential. **Priority:** match actual ordered triples across the two banks or compare the single available bank with the exterior proper-boundary family, retaining a strict physical length cap. Mixed/exact attachment branches remain. C4/ROOT OPEN, topology paper-level; R4 separate.

## C4-G — Opposed contracting rotations and protected triples at every anchor

[Anchored opposed-contraction obstruction](../research/2026-12-14-c4-anchored-opposed-contraction-obstruction.md) gives a new unconditional Jordan-domain lemma. At any P∈Γ the square completion similarities S_±(z)=P+(1±i)(z−P)/2 cannot BOTH send all Γ into the closed Jordan interior. Otherwise Jordan separation implies S_±(Ω)⊂Ω. A continuous real argument a of z−P on simply connected Ω then has constant increments 1/8+m and −1/8+n under the two similarities (turns, m,n∈ℤ). But S_+^4=S_-^4, forcing 4(n−m)=1, impossible. Hence every P admits an actual anchored chord with a STRICTLY exterior completion; compactness gives one uniform positive exterior clearance ε on this fixed Γ. The finite function-iterate/cocycle contradiction is now in Lean as c4g_opposed_contractions_no_lift, pending CI. Jordan-domain inclusion and argument lift remain paper-level.

In the existing no-exact-triple exchange-separator branch, K_ex meets every anchor fiber and has both completions at uniform interior clearance δ>0. Interpolate the other genuine endpoint at fixed P between its interior witness and the new exterior witness. Both offsets are uniformly separated from 0,1, so the entire interpolation has length≥λ>0, uniform on Γ. The signed minimum completion residual crosses zero, forcing an actual interior-missing exact triple incident to EVERY P with diagonal in [λ,D_int] and missing clearance ≥μΓ(λ/√2), where D_int<D as previously established. Local odd-degree transport on small boundary arcs gives connected protected ordered triple banks covering each such arc; a finite cover of Γ follows, not one globally connected bank or matching on overlaps. Using π/4−|h| localizes to actual central exit levels.

For the previous two-original-collapse bridge with same original diagonal offset end at both marks, use a two-stage genuine interpolation: first keep H fixed and interpolate the other endpoint's offset u→v, then move H→A0 keeping v fixed. At the matching mark all chords shrink uniformly in length. At the mismatched mark the first stage sweeps the whole anchored fiber at its collapse point P. The contraction lemma plus K_ex now forces a protected actual interior-missing triple in a fixed interior subinterval of that sweep, persisting on nearby anchor/offset-range configurations. The globally extracted odd exit component may still select another near-collapse zero, so matching the two banks is not automatic. **Priority:** transfer this protected local exit degree to the same global branch with opposite attachments, and retain a cap below M or M_*. No strict essential triple descent or square claimed. R4 separate; ROOT/C4 OPEN.

## C4-G — Essential interior-missing exact triples by full phase-band charge transfer

[Signed phase-band transfer](../research/2026-12-14-c4-signed-phase-band-essential-interior-transfer.md) bypasses individual bank matching. In the selected-interior/opposite-exterior branch, the full h>0 ordered exterior region is the disjoint union of bands a<h<b, with a=(2k+1)π−π/4, b=(2k+1)π+π/4. The inherited proper midpoint map has odd total mod-two degree; the compact infinity fiber meets only finitely many bands, so one COMPLETE band has odd integer degree. Retaining the entire band is important; selecting just one component could introduce uncontrolled cancellation terms. Set c=a−π/2,d=b+π/2. At c the completion C is genuine and D interior, at a D genuine and C exterior, at b C genuine and D exterior, at d D genuine and C interior. On c≤h≤b the phase F_C=α_e(C)/α(A) exists, and on a≤h≤d F_D=α_e(D)/α(A) exists. They uniformly approach 1 at both diagonal ends. Extend them over small phase margins using the exterior phase's physical boundary collar extension, and flatten to 1 on sufficiently small diagonal collars.

Truncate to a compact ordered cylinder N containing the full infinity fiber, approximate h smoothly there, and choose regular cuts c',a',b',d' close to the indicated thresholds (a',b' strictly inside the true exterior band). Let W_q(F) denote total signed winding on the oriented regular cut, with cut arcs having phase 1 at cylinder-edge endpoints. The continuous phases on the compact strips give W_b'(Fbar_C)=W_c'(Fbar_C) and W_a'(Fbar_D)=W_d'(Fbar_D) by the boundary winding formula. On the exterior strip the proper midpoint radial boundary phase relative to α(A) approaches F_D at a, F_C at b, and 1 near collapse, uniformly by compactness of the ordered closure and the existing midpoint boundary extension. Compare to the continuous piecewise flattened boundary phase; the two are homotopic by principal correction. The exact index relation is I=W_b'(Fbar_C)−W_a'(Fbar_D)=W_c'(Fbar_C)−W_d'(Fbar_D)≠0 odd. No smoothness of Γ or h-level sets assumed, and cylinder-edge contributions vanish by flattening.

If both actual interior-missing triple level closures h=c and h=d admitted real leg lifts zero on collapse, pull back to the compact cylinder (zero on both diagonal circles), extend by Tietze, and principal-correct to lifts on sufficiently accurate approximating cuts. At arc endpoints the corrected real lifts are zero because the phase is 1 and the extensions uniformly small. Therefore both W_c' and W_d' vanish, contradiction. Thus one actual interior-missing triple level has nonliftable leg phase relative to collapse, and compact component extraction gives a SINGLE genuinely essential exact-triple continuum K_int. It has all the previous essential-leg incidence properties, not just a scale ladder or a projected anchor cover. Every interior-missing triple satisfies L≤D_int=max(D_G/2,D_G−μΓ(D_G/(2√2)))<D_G=diam Γ, by extending the genuine-to-interior-missing diagonal beyond the missing point to a genuine exit. Consequently M_*≤D_int<D_G. This establishes essential actual triple continua of BOTH missing signs within the selected-interior branch, without the exchange separator, two-collapse matching assumption or zero-winding restriction.

**Remaining priority:** force the charge transport below the critical minimum or exploit the coexistence of essential interior/exterior triple phases to force a fourth genuine square contact. The cap D_int need not be below the source exterior family's cap or M_*. Restricting by chord length creates an additional length-boundary winding term which needs control; do not discard it. No claim of strict descent below M_*, or of proof of C4/ROOT. Selected-exterior case separate; topology paper-level; R4 remains aside.

## C4-G — Two-ended support-corridor exclusion

[Support-corridor exclusion](../research/2026-12-14-c4-corridor-obstruction.md) gives a concrete sufficient separator for the connected genuine leg incidence, independent of handedness. The third genuine vertex B satisfies sqrt(5) r(p) <= |B-p| <= M, where r(p)=dist(p,Gamma) and M is the maximum diagonal of the essential family. If the relevant boundary shell in a continuous frame has transverse extent h(p) with h(p)^2<5r(p)^2, the longitudinal displacement of B has fixed nonzero sign on the connected incidence. Opposite strict endpoint support bounds force opposite signs, contradiction. In particular a thick centerline in a horizontal strip, terminating sufficiently near its two ends, excludes the essential family even at arbitrarily large aspect ratio (stadiums illustrate the sufficient criterion). The local shell version uses M=M_* at critical scale. This is conditional paper-level geometry, not a proof that such a corridor exists on every hypothetical square-free Jordan domain. C4/ROOT OPEN.

**Current next obligation:** use actual winding/nested-cap geometry to force a shell separator on a connected interior region in the general case, or force essential shorter completion contact descent. Keep all prior branches. No new Lean declaration or check claimed.

## C4-G — Tree-valued incidence coincidence and class conservation

[Tree incidence charge](../research/2026-12-14-c4-tree-incidence-charge.md) applies the earlier pinch localization class in the relative phase group G, with a=[F] nonzero, to any finite interior tree P and any continuous assignment q:I->P on the genuine antipodal incidence itself (allowed to depend on p). For any clopen piece V disjoint from the coincidence locus q=p, partition its vertex fibers by tree branches. At every vertex the branch classes sum to c(V); along every edge the two endpoint classes toward one another sum to c(V) by localization constancy and the complementary branch partition. Summation and |V_graph|-|E_graph|=1 imply c(V)=0. Thus every clopen neighborhood of the coincidence locus carries the entire original class a; nested nonzero clopen refinements produce a connected component projecting onto P and containing a coincidence. No continuous triple selection or coefficient torsion restriction. For assignments independent of p, mere coincidence follows already from moving-center phase transfer; the new result concerns general assignments and localized classes. A 45-degree triangular wedge has a fixed genuine B at the tip and actual right-isosceles legs covering every interior point while |B-p|>sqrt(5)r(p) throughout; the associated one-parameter family itself has a relative lift. This explicitly rules out a universal radial assignment based on all triples alone, not the essential-family theorem. The tree argument remains conditional paper-level, not Lean verified.

**Current next obligation:** use fixed winding and minimum-scale constraints to prove the localized class of an unavoidable coincidence locus vanishes (e.g. in a clopen neighborhood), rather than trying to exclude every unrestricted incidence. Keep the shorter-contact descent and prior geometric alternatives. C4/ROOT OPEN.

## C4-G — Small-scale collar incidence and genuine nested short-leg caps

[Small-leg nested crosscuts](../research/2026-12-14-c4-small-leg-nested-crosscuts.md) uses the moving-center phase on K with an arbitrary continuous assignment q:K->Omega. In particular a Schoenflies inward collar within delta of B forces an antipodal incidence on AH with L<sqrt(2)delta, because |B-q|^2=s^2+|H-q|^2 for leg length s. This does not transfer essentiality to the small sublevel (explicit abstract relative-phase countermodel). The connected phase-band crossing and boundary bumping supply both local orders (B inside/outside the short A-H parameter arc) at every sufficiently small prescribed positive L. At such a scale the short arc closed by HA has index zero at a fixed interior point p0, and index n_B at a sufficiently close interior collar of B in the outside order, 1-n_B in the inside order. A transverse polygonal path inside Omega converts this difference into at least |n_B| or |1-n_B| separating genuine straight crosscuts in the original leg AH, respectively. Each crosscut bounds a small cap whose short boundary arc contains B; the arcs are nested by crosscut nonalternation. In the outside order n_B!=0 forces an extra genuine contact X in open AH on the opposite local parameter side of B from both A,H. In the inside order n_B=0 forces a cap but not an additional contact. This is conditional paper-level geometry, no Lean check. No essential shorter triple or matched perpendicular contact yet.

**Current next obligation:** use these actual nested caps and extra leg contacts to obtain a matched perpendicular boundary return or an essential exact shorter-completion locus. Small-scale localization alone is insufficient; keep the corridor, tree and other previous branches. C4/ROOT OPEN.

## C4 dependency audit — Essential triple existence from the original contradiction hypothesis

[Essential triple degree audit](../research/2026-12-14-c4-essential-triple-degree-audit.md) expands the existing global completion-phase, proper midpoint degree and essential boundary-phase argument into one paper proof. On the ambient unordered finite pair manifold use the rank-four section (swapped two residuals, two midpoint coordinates), localize its mod-two Thom-class index at the compact fiber, and compute in two explicit product charts. In midpoint coordinates freeze the residual at the target midpoint (zeros cannot move); in the Schoenflies genuine-pair collar use the two signed normal coordinates and freeze the midpoint map at zero normals (again zeros cannot move). Excision and the product rule identify the odd annular sweep index with the proper map degree without finite multiplicity or smoothness. The h-ordering gives an orientable odd-degree component; boundary winding on compact subsurface exhaustions contradicts a real phase lift on its actual boundary. Clopen component extraction yields an absolute nonliftable phase on a compact connected actual triple family. This is a paper proof from square exclusion and standard topology, not an added geometric hypothesis or machine verification. Earlier notes and branches retained.

**Current indispensable obligation:** contradict essential triple existence on the original hypothetical square-free curve, rather than adding another conditional sufficient geometric premise. Minimum-scale/relative-lift descent remains the existing priority. C4/ROOT OPEN. No new Lean declarations or verified test runs.

## C4 priority audit — Both essential legs and a countermodel to automatic descent

[Exact essential-descent countermodel](../research/2026-12-14-c4-essential-descent-countermodel.md) records two facts. On the same ordered compactified continuum from the proper-degree proof, F_A/F_B=exp(2 pi i t) with continuous real t, so both genuine leg phases are absolutely nonliftable (not a claim for arbitrary relative minimizers). An exact rational simple polygon and explicit piecewise linear connected triple family, closed by a collapsed diagonal arc, has both essential leg phases, fixed winding labels and strictly exterior fourth vertex at every noncollapsed configuration. Nevertheless the union of the two shorter completion-contact loci has a relative lift, because an interior configuration misses all three shorter completions. The polygon has an explicit actual square elsewhere, so this refutes only the shortcut from local family data, not an inference using global square exclusion. Exact coordinate arithmetic checked; no new Lean theorem or test-suite claim.

**Current indispensable obligation:** use the global completion-phase lift on the entire ordered genuine chord cylinder to transfer the essential obstruction to actual shorter triple contacts or obtain a square directly. Do not infer descent from local triple-family data even when both legs are essential. Preserve existing branches. C4/ROOT OPEN.

## 2026-12-14 — Anchored charge formalization checkpoint

See [research sections 8–19](../research/2026-12-14-c4-essential-descent-countermodel.md) and the current final section of [the living roadmap](proof-roadmap.md).

| Dependency | Formalization status |
|---|---|
| Odd side / zero diagonal generator winding | Literature and paper-level; not derived by new module |
| Localized degree transfer and signed middle-label charges | Integer implications in AnchoredChargeTransfer; actual geometric degree, orientations, compact isolation remain paper-level |
| First-exit crosscut, canonical contact-free signs, collapse-set localization | Paper-level; angular-width contradiction algebra in Lean |
| Subscale escape and dyadic turning / arclength estimates | Paper-level; scalar covering-deficit inequality in Lean; no formal covering or length argument |
| Anchored shear, crossing-index transfer, four straddling types | Integer implication and consistent example in Lean; geometry and topology remain paper-level, with isolated distinct first-order rays as inherited hypotheses |
| Protected noncollapse for arbitrary Jordan curves | OPEN; no new proof |

The module imports Mathlib and is included in the default SquarePeg build. Its 13 declarations are registered as supporting algebra, with conditional research status until the full geometric chain is independently proved. Exact-head CI must be inspected; no test success is asserted by this entry. No added assumptions to ROOT. C4/ROOT OPEN.
