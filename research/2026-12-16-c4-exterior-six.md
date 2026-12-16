# Six simultaneous contacts of exactly the parent side length

Use the positive-order family with X of [the positive-order selector](2026-12-16-c4-exterior-positive.md) §§6–7.
In a direct similarity frame P=0, C=1, D=1+i, B=i and X=x
with 0<x<1. The four distinct actual contacts have positive
parameter order C,D,X,B. The point P is strictly exterior. Write
L for the physical length |PC|. None of the conclusions here
requires a lower bound on x or 1−x. They hold after reflection
and relabeling in the corresponding other-mark case.

## What Lean checks

[Six.ten](../SquarePeg/TenMarks.lean) starts with a continuous family
of injective arcs D,X,B,C missing P, parametrized at common break
times. The base is any compact connected metric space. The affine
parameter on each subarc gives these common times on marked Jordan
families. One compact connected set carries ten strictly ordered
parameters with distinct images over all the parents. The hypotheses
allow the open PC contact X to move. The selection of a parent
with X from exterior winding remains a paper argument.

For each row [SixRows](../SquarePeg/SixRows.lean) tests squared
distance minus one. The [angle proof](../SquarePeg/OrderedAxes.lean)
uses a single continuous argument of the two residuals starting
in quadrant II. The terminal lift either exceeds 3π/2 throughout
or is negative throughout. In the former case select π and 3π/2
in order. In the latter select π/2 and 0 in order. Successive
connected zero sets first fix one time and then restrict the
second to the part following it. This gives V before U on two
short sectors or U before V on two long sectors. The order and
choice hold on the whole selected set. [Six.joint](../SquarePeg/JointRows.lean)
takes the base for each next row to be the preceding selection,
so the three rows hold simultaneously. This direct choice
can differ from the odd-parity choice below.

The [moving circle calculation](../SquarePeg/LongSector.lean)
also applies on any one of the first two rows over the product
of the parent space and the full deformation interval. For
s in [0,1] and squared powers f,g, replace g by g+s max(f,0)
on DX or f by f+s max(g,0) on XB. These substitutions preserve
both the short alternative and the exclusion of simultaneous
zeros. At the X endpoint the sum of powers is strictly negative.
Thus the endpoint quadrants survive even for s=1. In the long
alternative the moving equation there is f+g=0, the original
circumcircle. The two theorems each give connected coverage
over the full product. They do not assert connectedness on a
single parameter slice. The simultaneous additional marks of
§5 use the separate paper degree argument.

## 1. Paired tests on three disjoint open arcs

On each row take the indicated positive curve arc, including its
endpoints when computing degree. Use the normalized frame.

    arc       centers U,V         common circle points E,F
    D to X       D,P                       B,C
    X to B       C,B                       P,D
    B to C       B,C                       P,D

At the initial endpoint the distances to U,V are respectively
strictly less than one and strictly greater than one. At the final
endpoint these inequalities are reversed. For X the only
computations needed are

    |X−P|=x,   |X−C|=1−x,
    |X−D|²=1+(1−x)²,   |X−B|²=1+x².

On each row there are therefore odd scalar crossing degrees modulo
two for each of |Z−U|=1 and |Z−V|=1. Neither common circle
point belongs to the closed arc by the given order and the
exterior condition. In particular the contacts are distinct,
and occur strictly inside the arc.

Call the open minor quarter of the U circle from E to F the short
arc. It lies strictly inside the V disk. Call the complementary
open three-quarter arc long. It lies strictly outside that disk.
Use the analogous terminology with U,V exchanged. Within a
single row the two short degrees have the same parity. Indeed
the arc in the plane of the two scalar residuals starts in
quadrant II and ends in quadrant IV, never meeting the origin.
The two negative coordinate rays bound quadrant III. The
numbers of crossings of these rays agree modulo two, since
neither endpoint is in its closure. Equivalently approximate
the residual path by a close piecewise linear path transverse
to the axes, keeping the endpoints in their quadrants and
avoiding the origin, and count entries and exits. Compact
separation of all ray roots makes these the same localized
degrees. The two long degrees have the same parity as each
other and the opposite parity to the short ones.

Thus for each row select **both short marks or both long marks**
by the odd degree. This gives six simultaneous genuine marks
on Γ, each at precisely distance L from its indicated center.
All six are distinct from one another and from C,D,X,B, since
the three open parameter arcs are disjoint and a pair in one
row can coincide only at a forbidden common circle point.
Only one of the six tests has a missing center P.

## 2. Selection on the whole family

The short parity in each row is locally constant on the connected
marked family. Indeed parametrize the positive curve arcs by
fraction of their positive gap, continuously in the endpoints.
The roots of a scalar equation are compact over any compact
parent family, uniformly off the two ends. The short and long
conditions partition the roots into clopen subsets because the
other scalar is nonzero there. This gives the asserted local
constancy by isolation and continuation. The parity choices in
the three rows need not coincide.

Use six independent parameter fractions. The degree of the
selected simultaneous system on every parent is odd by the
degree product rule. On a compact connected parent family the
marked space is compact, and every clopen part has constant
fiber degree by the same isolation argument. Thus one connected
component covers the parent family since otherwise a finite clopen
partition into pieces missing fibers contradicts the degree.
On a nested compact connected exhaustion one can retain nested
connected lifts by the clopen-refinement and Hausdorff procedure
of the positive-order selector §6. More explicitly, partition each marked
preimage by successively finer finite clopen partitions exhausting
its countable clopen algebra. On the nth compact preimage start
with an odd cell at refinement n, restrict to the preceding
preimage and choose an odd intersection with one of its cells
at refinement n, continuing downwards. Restriction preserves
the common odd fiber degree, so each chosen compact piece maps
onto its parent. Diagonal Hausdorff limits are nested, still
onto, and contained at each level in one connected component.
The containing components remain nested. Their union supplies
the asserted connected marked family. In particular the order
of the two marks within each row is fixed on the selection.
The proof does not specify which of the two is first.

## 3. Relation to the segment cuts

The short parity on a row equals the intersection parity of
the actual arc with the straight segment EF. To see this, first
compute the short degree by parametrizing the short circle arc
itself. Equality with the scalar mod-two degree follows because
in a polar coordinate chart along the open quarter the second
parameter is eliminated by equating the angles, leaving the
radial difference. All intersections are away from the ends.
Then deform the quarter to its chord within the closed circular
segment. Both endpoints E,F avoid the actual arc and neither
endpoint of the actual arc lies in this circular segment.
For the first row D is outside the P disk and X is outside
the D disk. Each cap lies in the intersection of the two disks.
For the other two rows B,C are outside both caps bounded by
PD and either quarter. For X use that its distance to B is
greater than one, while both caps lie in the closed intersection
of the two unit disks centered at B and C. The same disk
argument covers every endpoint in the table. The deformation
therefore preserves the parity.

In particular the positive-order selector §7 gives either the first row
short or odd intersection of B to C with DX. In the latter case
deform DX to DP followed by PX. The triangle DPX contains
neither B nor C, and P is exterior. Hence either the last row
is short or the arc B to C has odd intersection with PX.
This gives an extra mark strictly between P and X in the
remaining long-last-row case.

## 4. Scope

All six marks shrink to the same point as the parent at either
collapse, since the distances to their centers equal L. This
controls their scale relative to those centers, even under
concentration of X near P or C. It does not give uniform angular
separation from E,F on the selected open circular arcs. Nor do
the six positions alone put P on the original curve.

## 5. Long sectors and the original circumcircle

In either of the **first two** rows a long selection forces an
extra genuine contact on the original square circumcircle, on
the same open parameter arc. In the first row the contact is
on the open semicircle BC containing P, in the second on the
open semicircle PD containing C. At the respective interior
punctures P and C, exteriority and parameter order exclude a
hit. Thus even which open quarter is used can be kept constant
on a connected lift.

Use coordinates z=(u,v) in the same normalized square frame.
Move the center in the first row from P to (s,s), and in the
second from C to (1−s,s), for 0≤s≤1/2. In both rows the squared
radius is (1−s)²+s². The respective signed powers are

    F₁=(u−s)²+(v−s)²−(1−s)²−s²,
    F₂=(u−1+s)²+(v−s)²−(1−s)²−s².

At X they are (x−1)(x+1−2s) and x(x−2+2s), strictly negative.
At D in the first row or B in the second the power is 1−2s,
strictly positive before the final time. The long sectors at
s=0 are selected respectively by u+v<1 and u>v. Keep these
same strict half-planes throughout. The terminal zero at D
or B is strictly outside the corresponding closed half-plane.
On either dividing line the power is constant in s, and zero
only at the two forbidden common circle points. Therefore the
localized odd scalar degree persists up to and including s=1/2.
There the two powers are both u²+v²−u−v. The same compact
isolation and connected selection used in §2 apply on the
product of any compact connected parent with the whole center
interval. At the final time we may select all six earlier marks
simultaneously with these new ones, by products of the fiber
degrees. The final marks are distinct from the old ones. On
each row the only common points of an original unit test
circle and the final circumcircle are E,F. All the other rows
have disjoint open parameter arcs.

A direct interval description explains the sign test on a
single parent. On the parameter portions in the designated open
half-plane, the initial power has a compact zero set there,
away from both parameter endpoints. It meets only finitely
many components of the portions, by a finite subcover by such
components. On the closure of each component the endpoints
are either on the dividing line with nonzero power, or at X
with strictly negative power. Thus odd long degree gives at
least one component whose two endpoints have opposite strict
signs. These same signs persist for every s up to 1/2. A scalar
connected crossing on that interval gives a connected family
over the entire pencil. This does not require choosing the
excursion continuously as the parent varies.

A contact somewhere on the open circumcircle arc PC also
follows from x odd in the positive-order selector by deforming PC to
that arc off DB. The two long-row conclusions here retain the
specific split at the genuine straight-side mark X. Neither
conclusion is a contact at P.
