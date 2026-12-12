# Ordered genuine contacts from winding on the same Jordan curve

This addresses the first candidate in [the audit, §2](2026-12-12-annular-corrugated-audit.md).
It uses no pitch, radial graph, square-free clearance, or inner access hypothesis.
The planar argument is paper-level. [LiftedBank.lean](../SquarePeg/LiftedBank.lean)
checks the finite sign count.

## Extraction

Let q be off a Jordan curve Γ. Trim a genuine arc between extrema of its
lifted angle, orient Γ to run from the minimum to the maximum on this
trimmed arc A, and normalize its lift to [0,H]. Write [a,b] for its
radial range. Fix integer k≥1 and η>0 with L=H−2πk−2η>0.
Work in the polar cover (angle,radius), on the window [η,η+L].

There are k pairs of proper left-to-right crossings in that window.
In each pair one is on A and the other is on the complementary arc,
traversed **against** Γ's orientation. Both stay in [a,b]. The k closed
quadrilaterals formed with the two end segments have disjoint interiors
in the cover. Each passage has net angular advance L in the indicated
left-to-right direction. For k=1 one can thus retain all but just over
one turn in a complementary return.

For **any** M prescribed distinct angles in the closed window one can
choose a single pair with genuine points on the corresponding rays,
in increasing parameter order on both crossings, whose summed Euclidean
pair distances are at most M(b−a)/k. One can include both ends.
These are distances between points, not lengths of joining arcs on Γ.

## Proof

Use all lifts of Γ, counting each geometric crossing once. A proper crossing is a closed subarc with endpoints
on opposite window walls and interior strictly between them. There are
finitely many. On the parameter circle each such traversal takes a
uniformly positive parameter length by uniform continuity of a lift on
two periods (or just use a fixed small angular change less than L).
For a lift advancing by one turn per period, longer traversals intersect
only finitely many periods inside the window by bounded deviation from
linear drift. For zero degree use the compact closed lifts, only finitely
many of which meet the window. The same argument applies with negative
drift. Different crossings have disjoint interiors and can touch at a
wall only at a shared endpoint of two successive traversals.

Order the crossings from small to large radius by strip separation.
The full list alternates in orientation. Here are details that avoid
generic-ray assumptions. Restrict to a rectangle with radial walls
strictly beyond the radial range of Γ. The two colors are the preimages
of the Jordan interior and exterior. Along the interior of each proper
crossing the upper and lower local sides have opposite colors, determined
by its orientation (Jordan–Schoenflies and the fixed orientation of
the covering chart). Between successive crossings the facing colors agree:
one can pass from one to the other without touching the lifted curve
except at the two ends.

To justify this last passage, regard the intervening region as a disk,
with the two wall segments as ends (possibly collapsed to points).
Away from the crossings, remaining curve pieces in its interior return
to the same wall, since a traversal to the other wall would be another
proper crossing. Their closures are disjoint from the open crossing
sides. In disk coordinates with the crossings as bottom and top,
no compact connected subset of the remaining trace together with the
ends can join the two ends. Indeed it splits into two disjoint compact
sets by attaching each returning piece to its own end. Compactness
follows since only finitely many pieces have diameter above any positive
threshold, by uniform continuity on finitely many parameter intervals.
A piece sharing a crossing endpoint is included with its wall. There
is no isolated closed lift inside the disk, since every lift of Γ has
through crossings or is a translate of a closed lift with angular
range at least H>L. Both ends cannot collapse, as that would give a closed lift of angular range L<H. For a collapsed end round off its corner in disk
coordinates inside a small neighborhood disjoint from the other compact
set, absorbing that neighborhood into the corresponding end. Rectangle
duality now gives a bottom-to-top connection in the relative open
complement (equivalently use a sufficiently fine square grid avoiding
the two separated compact sets). This proves alternation even at tangencies.

Keep only the crossings entirely on translates of A. Each copy has
nonnegative signed surplus: its lift starts at its minimum and ends
at its maximum, so the complete traversals alternate in parameter
order starting positive if any occur. Indeed a negative traversal
requires the start at or below the left wall and an earlier visit to
the right wall. The k+1 copies shifted by −2πj, 0≤j≤k, each contribute
one. In radial order there are therefore at least k slots between
consecutive positive entries of this filtered list with no intervening
filtered entry (positive runs number at most one plus the negative count).

In each slot take the lower positive crossing and the immediately
following full-list crossing, which is negative. This negative crossing
cannot even partly follow A in its interior. If it entered a copy at
its minimum inside the window, it could not reach the left wall while
on that copy, and its maximum lies beyond the right wall since H>L.
Likewise it cannot leave through a maximum inside the window, by reversal.
Entry at the initial right wall at a minimum or departure at the final
left wall at a maximum is impossible by extremality. A traversal entirely
on A was already filtered in. Thus the negative crossing belongs to
the closed complement of A's interior. We need not assume
distinct endpoints: a shared endpoint would be a tip of A, in which
case the intervening wall segment collapses. Allow such a zero gap.
Strip separation confines the second crossing between the two positive
ones, proving the radial bound and interior disjointness.

Choose the interior angles in **decreasing** order. Initially use the
whole quadrilateral. At each step the two current end segments have
angles strictly bracketing the requested angle. In the current disk the
vertical line at that angle has a segment joining the two passage sides,
with open segment in the interior. Indeed every end-to-end path meets
the line, so rectangle duality gives a connected compact subset of the
line joining the sides (truncate collapsed corners away from the line).
It is an interval. Trim at the first hit of one side and the last preceding
hit of the other. The resulting crosscut separates the ends by cyclic
boundary order. Keep the closed subdisk on the left-end side, with this
segment as its new right end. This induction forces parameter order on
both sides. Arbitrarily chosen disjoint crosscuts could occur out of
angular order in a folded strip.
Use the wall segments at the two ends. At each angle the chosen lengths
sum to at most b−a by disjointness, also at the walls by endpoint order.
Sum over the prescribed angles and average over pairs.

## Simultaneous selection and excursions

In fact choose seams for every angle at once. For each interior angle take
the first point of the upper passage from below, then the last point of
the lower passage below it. Such a lower hit exists by separation, and
the open segment lies between the two crossings. To check order, extend
the segment downward from the upper point to an artificial horizontal
wall below a, ignoring the lower passage. These extended segments are
disjoint crosscuts in the disk below the upper passage and above the
artificial wall. Their lower ends are ordered by angle, so their upper
ends are ordered along the upper passage by noninterleaving. Transfer
this order to the lower passage by the original segments. Use the two
wall gaps at the endpoints.

Thus both parameter selections are strictly increasing. Their radial
values are measurable by continuity of the passages. For any prescribed
probability measure on the window, summing the gaps then integrating
gives one pair with mean gap at most (b−a)/k. This includes mixtures of
Lebesgue measure and point masses. On either passage the selected points
and their one-sided limits form a closed set. Every complementary interval
has both endpoints at the same lifted angle: otherwise a strictly
intermediate angle would have to be selected between them. These countably
many excursions each have exactly zero net angular increment. This does
not justify discarding their radial changes or their contributions to
area, nor summing angular variation as if it were signed advance.

## Application and remaining obstruction

Use the common center in [paired boundary winding](paired-boundary-winding.md)
off the zero-area curve and the chords. On each flank H is at least
2π times the absolute chord-closed index minus π, since a straight
chord contributes at most π. Thus H is at least of order R⁻² at the
selected center for containing radius R→0. Take k=floor(H/(4π)),
η=1 and a mesh of spacing at most H^(-1/2) in a subwindow of length
H^(1/4). With both original window ends added, M=O(H^(3/4)).
The **same two** genuine passages then have ordered witnesses over
diverging angular width with total distance O((b−a) H^(-1/4)).
This applies directly even in the signed-return alternative of
[the chord grid](2026-12-12-chord-grid.md). No lower bound on a/b follows.

Projection may reuse a passage at several lift levels. The complementary
arc need not be the other designated flank. Even a short radial segment
can meet returning fingers of Γ, and the intervening genuine arcs can
make large excursions between successive witnesses. In particular this
does not furnish the uniform radial residual or fourth contact needed
at first exit. The [folded returns](2026-12-12-folded-return.md) warn
against using the aligned point counts alone. C4 remains open.
