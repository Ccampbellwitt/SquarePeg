# C4-G · Ordered contacts on two different arcs beyond the missing vertex

December 15, 2026. C4 and ROOT remain open. Paper result using the conventions
of [the marked diagonal argument](2026-12-15-c4-marked-diagonal-arcs.md), §§2,
4–5. No claim of a fourth square vertex.

Normalize by the direct similarity taking the marked right triangle to A=0,
B=1, C=i, in positive parameter order on the Jordan curve Γ. Let Ω be its
interior. Assume the triangle is elegant, meaning that Γ is isotopic through
Jordan embeddings to the straight triangle with the three marks fixed. Use
ordered open boundary arcs AB, BC, CA and put Q=1+i. Suppose

* Q is strictly exterior,
* the mod-two degree of elegant BC contacts on the outward ray R(r)=rQ, r>1, is one (the outward class of §4).

Then **at least one of AB, CA has an odd localized degree on this same outward
ray**, with the localization specified below. In particular it has a point
strictly beyond Q. This is in addition to the elegant BC contact, even if the
unfiltered mod-two counts on both other arcs are zero. The two localized
degrees are individually locally constant on the exterior elegant triangle
locus for the fixed curve. The order is forced as well. Among selected
contacts on the ray, restricting to BC and that other arc, the first is on the
other arc and the last on BC. No transverse or finite intersection hypothesis
is needed.

For example, if AB is the other arc, the horizontal line contains points in
the strict order

    C, Y, Q, X, Z

where Y and X are on the open arc AB, and Z is on the open arc BC. After
restoring the scale L=|AB| this gives |CY|<L<|CX|<|CZ|. The missing vertex
lies between real contacts on the same arc. The positions of X and Y in the
parameter order on AB are not specified.

## 1. Which sheet records an elegant contact?

Use the universal cover of P = ℂ ∖ {A,B,C}. Choose a lift of M=Q/2, the
midpoint of the model BC side, and lift R from there for r≥1/2. Parameterize
the triangle and curve with the same three fixed mark parameters. Increasing
reparameterizations rel marks are isotopic to the identity by interpolation of
interval coordinates. Take a triangle isotopy from the model to Γ and lift the
trajectory of the parameter of M starting at the chosen lift. Use the
resulting endpoint to lift the whole actual BC arc.

This lift is independent of the triangle isotopy. Indeed two choices
concatenate after reversal into a loop of parametrized Jordan embeddings based
at the model and fixing the three vertices. The track of M is null-homotopic
in P. To see this, vary the tracked parameter along the open model side
towards B. The resulting loops are freely homotopic in P. Uniform continuity
of the loop of embeddings makes them lie eventually in a small punctured disk
about B, so their free homotopy class is peripheral at B. The same holds at C.
The winding vector in the plane punctured at the three points must
consequently vanish, since a multiple of the B coordinate vector equal to a
multiple of the C coordinate vector is zero. A loop in a punctured disk with
zero winding contracts there. This proves the assertion, including when the
isotopies have been reparameterized at the end to align the marks. Moving the
tracked parameter along the BC interval simply continues the resulting lift
along that edge, by homotopy lifting on a parameter rectangle.

For a contact X=R(r) on BC the two lifts agree exactly when the four-point
configuration is elegant in the sense of §2 of the marked diagonal argument.
Indeed the model can first be deformed to the polygon A,B,X,C by moving M
along R from 1/2 to r, keeping the other three vertices fixed. All
intermediate polygons are simple, including the initial subdivision. An
elegant isotopy from this polygon to Γ then carries the fourth mark constantly
at X, proving necessity.

Conversely, arrange the triangle isotopy so that M's parameter ends at X
(interpolate a reparameterization fixing the three marks). Concatenate the
reverse polygon deformation with this isotopy. Its fourth-mark track from X
back to X lifts closed exactly under the equality in question. Hence this
track contracts rel endpoints in P. This allows a correction to an isotopy
fixing X without moving the other marks. Explicitly take a homotopy H(t,s) of
the track H(t,0) to the constant H(t,1)=X with H(0,s)=H(1,s)=X. On its compact
image choose a common bump radius smaller than the distance to the three
punctures. Subdivide s so finely that the displacement between successive
values is uniformly less than half this radius. At each step apply the
homeomorphism which translates the current point to the next by adding that
displacement times a conical bump of the chosen radius centered at the current
point. The added term has Lipschitz constant below one, giving a homeomorphism
by contraction, varying continuously with t and equal to the identity at both
ends. Composing these steps with each embedding at time t gives the required
fixed-four-mark isotopy.

## 2. The other two lifted edges

By Jordan–Schoenflies the closed Jordan disk with its three marked boundary
points removed is contractible (in disk coordinates contract radially to the
center). It therefore lifts to the cover of P, uniquely after choosing the BC
lift. Denote the resulting copy by D. Its boundary in the cover consists of
the three lifted open arcs. Indeed the punctured closed Jordan disk is closed
relative to P, and continuity of its section makes its image closed in the
cover. In evenly covered neighborhoods the section near each of its points is
the local inverse on one sheet, so interior and boundary there are precisely
the ordinary ones.

For each arc we select exactly the contacts at which the lifted ray agrees
with that lifted edge. At the BC edge this is the previous elegance condition.
The other edges use membership in this one lifted disk, without a new polygon
convention. A common deck transformation does not change any of the tests.

Here is the continuity detail for changing normalized triangles on the fixed
Γ. Work near a genuine positive-order triple, identifying arc parameters by
linear interpolation of ordered gaps. Nearby normalized curves and parameters
vary continuously in the uniform topology. Short paths of nearby triples, not
required to satisfy the right-angle equation in between, can be corrected to
fix the three marked points by small bump translations as above. More
explicitly, use an ambient parameter neighborhood of three distinct ordered
positions on Γ, normalize by the first two, then send the third nearby image
to i by such a bump. The correction is the identity at every actual normalized
triangle. This gives local continuous families of three-mark embeddings over a
contractible parameter box. Transport along paths from its center gives
continuous BC lifts by the preceding track argument and path lifting.

To pin a second edge, join a fixed point of BC to a fixed point of that edge
by a path in the closed disk with open path in Ω. Near each endpoint choose a
small evenly covered disk avoiding the punctures. Trim the ends so that the
central compact path stays in the interior and each removed path lies in the
corresponding disk. The central path remains interior under sufficiently small
variations, by winding number and positive distance from the boundary. At
either trimmed endpoint join to a nearest point of the varying boundary by a
segment, interior except at that boundary point. Then follow a short boundary
arc to the varied endpoint. These two pieces can be kept in the chosen disk.
Trim sufficiently close to the original endpoint, so any nearest point lies
arbitrarily close to it, and use continuity of the inverse original Jordan
parametrization and uniform closeness of the varying embeddings to put both
parameters in a short interval whose images stay in the disk. No continuous
nearest-point choice is needed. The bridges in each disk have uniquely
determined sheet transport. The fixed middle path thus determines the same
local sheet at the second endpoint throughout a neighborhood. Continuing on
the interval of that edge gives continuous lifts there. This applies to both
AB and CA.

## 3. Degree bookkeeping without genericity

Choose T large enough that R(T) and the remaining ray lie outside a disk
containing Γ. For each open parameter arc define q by the localized mod-two
Brouwer degree of

    (u,r) ↦ γ(u) − R(r),    1<r<T,

on the selected contact set of that arc, using the normalized parametrization.
All roots avoid the parameter boundary because Q is strictly exterior and
A,B,C miss the probe. Selection is clopen on the compact root set. Agreement
or disagreement of lifts is locally constant at coincidences by evenly covered
neighborhoods. The same is true in a compact small neighborhood of the
normalized triangle among actual triples, by §2, with one common T. Hence the
localized degrees are defined and locally constant by excision and homotopy
invariance (use uniform closeness on fixed isolating boundaries). An empty
selection contributes zero.

We claim

    q_AB + q_BC + q_CA = 0    modulo two.

To check this with arbitrary contact sets, consider all r in [1,T] for which
R(r) belongs to Γ. They form a compact subset of (1,T), partitioned into
finitely many compact pieces by arc and selection, since each point has a
unique boundary parameter. Near each contact parameter r₀ one can choose a
small open interval on which all contacts have its type. Moreover, if the
contact is selected, local membership of the lifted ray in D on this interval
is exactly membership of the projected ray in the closed Jordan disk. If
unselected, the lifted ray on this interval avoids D. Both assertions follow
from the local sheet description of D.

For precision, a connected component of the compact contact-parameter set may
itself be a nontrivial closed interval. On such a component the type is
constant. The preceding local membership test therefore holds on an open
neighborhood of the entire component, by union. Enclose each component in an
open interval within that neighborhood with both endpoints noncontacts,
possible by maximality of the component. Take a finite subcover of the compact
contact set and partition [1,T] by all its interval endpoints. Each resulting
piece containing contacts lies in the closure of one such interval, with
endpoints noncontacts. The intervals can be chosen with closures inside the
test neighborhoods.

On a piece with selected contacts, the degree contributed there is the full
mod-two intersection count of the parameterized curve against that piece of
probe. This equals the change in the interior indicator at its endpoints, by
boundary winding of the difference map on the parameter rectangle. Cut the
curve at A, so the identical end sides cancel and the other sides give the
winding numbers about the probe endpoints. Thus the contribution is the change
in the lifted disk indicator. On an unselected piece the selected degree and
this change are both zero. On a contact-free piece there is no change either.
Add by excision. The initial and final ray points project outside the closed
disk, proving the claimed identity. Since q_BC=1, precisely one of the other
two degrees is odd.

The same odd edge works for every ray from Q with direction w with
positive coordinate sum. For example deform the probe to Q+u w, u≥0, from direction Q by
linear interpolation. Lift starting at the already chosen lift of Q. All
directions on this compact homotopy have strictly positive coordinate sum
bounded away from zero, so the probe avoids the three punctures and a uniform
truncation suffices. Endpoints stay off Γ, and lifted coincidence is still
clopen. Homotopy invariance preserves each degree separately. In particular
both outward square-side extensions meet that same other open arc.

## 4. Ordering the hits on the same probe

Suppose AB has odd degree. Fix a selected AB hit X on the outward ray from Q.
The selected BC degree on the portion strictly after X is one. Here is a proof
keeping track of which intersections count.

Use a triangle isotopy from the model to the given curve carrying the midpoint
of the model AB edge to X. Call its track X(t). The lift of the track from the
model disk is the moving AB lift by §2. Its endpoint is the specified probe
lift by selection. During the isotopy take the probe from X(t) along the
remaining track to X, followed by the fixed ray suffix to a point beyond the
entire isotopy. This is a continuous family of paths, allowing constant
pieces. The first endpoint is always on the moving open AB edge, hence misses
the closed BC edge. The other endpoint is far outside. The full track avoids
the punctures by injectivity and compactness. Lift the probes using the
tracked starting points. Clopen selection and homotopy invariance apply
exactly as in §3.

At the model end replace the full track relative to its endpoints by the
segment from the AB midpoint to M, then the diagonal M to Q, then the original
probe to X. These paths have the same lifted endpoints in the universal cover,
which justifies this replacement. The resulting model probe meets BC only at
M. The normal coordinate x+y−1 changes sign there and the lifts agree. Its
localized degree is one. For example, one can straighten the corner in a small
disk at M. The comparison gives the asserted suffix count.

Conversely, start at any selected BC hit Z and test AB on its suffix. Use the
track from M and replace it by M to Q to Z. The model path misses AB, so this
suffix count is zero. Additivity gives odd selected AB degree strictly between
Q and Z. These two results imply the stated first and last contacts by
compactness. They also give odd degree for **ordered pairs** of selected AB
and BC hits, in increasing probe parameter. The two compact root sets are
disjoint in that parameter. Isolate the AB roots, and over each use the odd BC
suffix degree. Excision and the product rule of the marked diagonal note give
odd total degree. Equivalently subdivide the ray at finitely many noncontacts
into pieces carrying at most one of the two types, as in §3, and sum the
products for increasing pieces.

### Continuation

On a compact connected family of genuine exterior outward parents, the odd
other arc is fixed. On a connected compact base of such parents and
continuously varied outward directions, the selected incidence on that arc
contains a component projecting onto the entire base. Otherwise each component
of the compact selected set has a clopen neighborhood missing some fiber, by
compact quasicomponent separation. A finite disjoint clopen refinement splits
the odd degree into locally constant degrees each zero at its missed fiber,
impossible. The same proof applies to ordered pairs by the odd degree just
established. Use it on compact protected bands of a family approaching
collapse. At any positive lower bound on leg length the contacts are protected
by compactness and square exclusion. In particular at the [exchange length](2026-12-15-c4-exchange-length.md) e the
contact on the outward diagonal has distance from A at least √2 e plus the
positive missing-vertex clearance at that length.

## 5. An inward contact on the same other edge

Write the odd other edge as AB. The case CA follows by reflecting in the
diagonal AQ and reversing the parametrization, interchanging B and C. Use the
horizontal ray C+u, u>0, with lift specified at u=1 by the previous lift of Q.
The selected AB degree on this entire ray is zero. Indeed, transport the
lifted disk edges along the triangle isotopy of §1. The continuity proof of §2
applies over this compact parameter interval, using the given isotopy itself
for BC. The union of the moving closed AB arcs is bounded and avoids C by
compactness and injectivity, so one common truncation suffices at both ends.
Lifted equality cuts out a clopen part of the roots throughout the homotopy.
At the straight triangle there are no AB intersections. Thus on Γ the selected
AB degree on the whole ray is zero as asserted. Since the part beyond Q has
odd selected degree and Q itself is off Γ, the open segment CQ has odd
selected degree too. Every such extra point Y belongs to AB with |CY| strictly
smaller than the parent leg length L, and the deficit is |YQ|. The gap is
uniform on any compact protected parent band.

## 6. A convex hull bound prevents loss of the outward mark

Take a selected AB contact X on CQ or on any of the outward rays of §3 with
direction of nonnegative imaginary part. Thus X lies in the upper half-plane.
In the cyclically ordered triangle A,X,B the angular increments on arcs XB
about A and AX about B agree with the principal increments. For the proof,
start with X at the midpoint of the model AB. Track this parameter along a
triangle isotopy to the actual X. By continuity of the selected lifted edges
this track ends at the selected lift of X. On the model disk the straight
segment to M joins the starting lift to the chosen lift of M. Continue from M
to Q and from Q to the tested X along the probe. By selected equality, the
resulting reference path has the same lifted endpoints as the track and hence
is homotopic to it rel endpoints in P.

The angular increments in question vary continuously under the isotopy, by
lifting the argument on rectangles of parameters. Initially they are zero.
Their exponentials depend only on the tracked point with A,B fixed. Thus their
final values can be computed using the just-described reference path, which
after its initial point stays strictly above the real axis. In radians the
results are −arg X and arg(X−1)−π, respectively, with arguments in (0,π). In
particular closing each of these arcs by its reverse straight chord gives zero
winding about the indicated anchor.

Close the remaining arc B to A through C by the straight segment A to B. Its
index about X is one. To see this, use all three angular changes. At each
vertex the angular change along the opposite positive arc is the principal
change plus 2π times its index. The sum of the three actual changes is π.
Along the ordered configuration of distinct parameters the sum is π modulo 2π
by cancellation of the endpoint bearings, varies continuously along a positive
Jordan isotopy, and on a positively ordered straight triangle it is π. For
this last reduction one may use the given marked isotopy back to the model,
then move the three distinct marks on that model in cyclic order to its
vertices. The three principal changes for A,X,B sum to −π by its negative
orientation. This proves the index claim.

In particular every open ray from X meets the loop, since omitting a ray would
give a branch of argument. Applied in direction X, the closing chord on the
real axis cannot supply the intersection. Thus some point on the complementary
arc has the form rX with r>1. [ArcEscape](../SquarePeg/ArcEscape.lean)
verifies the ray and strict continuation steps from the relative winding
obstruction for the pair of paths. The index computation and the lift
selection are paper arguments.

Consequently X is in the convex hull of the closed boundary arc B to A through
C, since the closed loop used for its index is contained in that hull. In
particular

    |X−A| ≤ min(diam(arc AB), diam(arc BA)),

where AB is the positive arc and BA its complement. The AB bound uses X on
AB. The BA bound also follows directly from the strict ray hit. The statement is similarity invariant. If the parent leg tends to zero on
the fixed curve, one of these two arcs has diameter tending to zero in the
sense that their minimum does, by uniform continuity of both parametrization
and inverse. Thus the selected mark necessarily collapses too, even for a long
AB gap and unbounded normalized probe parameter.

## 7. A marked spanning consequence

Use any compact connected parent family with exactly two different collapse
faces in the ordered three-gap compactification, all its genuine members in
this exterior outward class with fixed odd edge AB. Use either the open CQ
probe or one of the outward probes in §6. Close the selected roots over the
genuine parents keeping the four cyclic gaps in order A,X,B,C. This is
compact, and over genuine parents no new contacts are added by clopen
selection and local bounds. At collapse §6 and injectivity imply that all four
marks coincide, so exactly one gap equals one. The old AB gap has split into
AX and XB.

One component of this closure meets both parent faces. Otherwise a compact
clopen partition separates their preimages. On the genuine base the localized
degree of the part assigned to the first face is locally constant. Near that
face it equals one by compactness of the other part, and near the second face
it equals zero by compactness of the first. Extending by these values
contradicts connectedness. This reasoning also covers a face with no roots
approaching some of its points. The two attained four-gap faces are different,
since merging AX and XB recovers the parent gaps. The directed chord of any
gap changing between zero and one therefore spans and meets the exact exchange
carrier by the ordered cylinder argument.

There is a stronger application on either long-leg neighborhood in the [local
parity proof](2026-12-15-c4-local-parity.md). On a compact connected outward
crossing of genuine parents in a positive slab there with exterior Q,
the other odd edge is fixed. For AB, the
entire ordered horizontal configuration above persists on a connected set
projecting onto the crossing. Indeed the independent Y count and the ordered
(X,Z) count have product one, and the three marks stay distinct. Along any sequence
of such slabs approaching collapse, first fix the choice of odd edge
by passing to a subsequence. Y and X shrink with the triangle by §6,
and Z does so because BC is short. All may therefore be retained in
the compactification. An odd edge is not assumed to persist through
collapse.
The exterior hypothesis is essential to this use of the argument. No sign is
assigned to the localized families in advance.

For the inward probe, if the parent faces are BC and CA, the gap from C to X,
namely CA plus AX, changes between zero and one. Then CX is an essential chord
strictly shorter than L at its carrier incidence. The same holds for other
face pairs whenever CA plus AX changes value there. This argument supplies no
perpendicular completion of CX. In particular a spanning family of such chords
does not yet imply a smaller essential triangle family. C4 remains open.
