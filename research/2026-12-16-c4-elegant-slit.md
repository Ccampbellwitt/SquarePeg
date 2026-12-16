# C4 · Simultaneous elegant contacts on the missing edge and diagonal

**Paper result.** Under square exclusion, the
[marked slit count](2026-12-16-c4-slit-selection.md) has a selection
with an elegant triangle BQC and **two distinct earlier marks** on
one actual diagonal BC. One mark lies strictly between C and the
missing point A*, the other strictly between Q and A*. The marks
and all three triangle vertices can be kept together on one compact
connected family over every compact interval of sufficiently small
positive acute gaps. The later-arm version holds in a separate
selection. These are new selections, with no identification with
the nested classes of [#230](2026-12-15-c4-linked-diagonal-classes.md)
or the signs of [#229](2026-12-15-c4-actual-sign-parity.md).

## 1. Normalization and marks

Use the positive parametrization of period one and the conventions
of the [slit paper, §1](2026-12-16-c4-slit-selection.md#1-the-mark-and-its-domain).
Thus B=γ(b), C=γ(b+g), Q=B+(1−i)(C−B)/2 lies on the intervening
arc, and A*=B+(1+i)(C−B)/2 is off the curve. Apply the direct
similarity sending Q to 0 and C to 1. It sends B to i and A* to 1+i.
The direction of the curve is Q,C,B in this cyclic notation.

Fix 0<L<1/8. Test the incoming arc γ(b−s), 0≤s≤L, with s
increasing **backwards**, and the later arc γ(b+g+s) with s
increasing forwards. By uniform separation for circular parameter
distances at least L/2, at sufficiently small gaps the entire
intervening long portion from b+g+L to b+1−L misses the closed
normalized square [0,1]², with strict margin. Indeed every point
of that square is at physical distance at most |C−B| from B.
The same holds on all sufficiently close parametrized embeddings.
The two tested arcs are disjoint. Their inner ends B and C must
still be checked for each test.

For the earlier arc consider the paths

    P(t)=1+it,                  D(t)=t(1+i),      0≤t≤1.

Both are directed **toward** A*. Neither starts on the tested arc
and neither contains B. For fixed BQC take the degree of the earlier
point minus the test point in coordinates (s,t), both increasing as
specified. Our main comparisons can use integer degree. Counts of
families below use its reduction modulo two.

We retain an intersection X only when the oriented embedding with
marks Q,C,X,B is isotopic, fixing these points, to the polygon
0,1,X,i in that order. This is the elegance convention of
[the marked-diagonal paper, §2](2026-12-15-c4-marked-diagonal-arcs.md#2-the-marking-and-its-stability).
Both tests have their interiors in the open first quadrant, where
the polygon is simple and positive, also for a straight subdivision
of the side joining 1 to i. Forgetting X leaves an elegant triangle
by deforming the free polygon vertex to (1+i)/2. We use only
isotopy through embeddings with the given marks fixed.

For clarity, this is a locally constant restriction **near roots**.
For small motions of distinct marks, use disjoint disk-supported
homeomorphisms correcting their positions, continuously in the
motions. A sufficiently small Lipschitz perturbation of the identity
by a bump translation suffices. A path of nearby data then corrects
to two paths of curves fixing the same marks, one from the actual
embeddings and one from the model polygons. Polygon simplicity is
open here, so the comparison works off the equations using the
actual marks. Nearby parameters in the ambient coordinate charts
can be joined inside those charts. This gives clopen selections on
compact solution sets even if their components are not paths.

## 2. Comparing the two paths on the same triangle

Write e for the signed degree with P, restricted to the elegant
marks. We claim that the same signed degree is obtained with D.

The point requiring care is that the chord C to Q lies on the real
axis. At an interior point X of this chord the polygon 0,1,X,i
doubles back. We do **not** use that polygon to define a label
there. Instead continue the model isotopy class to that point
from the upper side.

Here is a precise transport convention. With 0,1,i fixed, at a
fourth point z distinct from them consider the isotopy classes of
positive embeddings through the four marks in the stated order.
Nearby fourth points are identified by small homeomorphisms moving
only this mark and fixing the three others. These identifications
are locally consistent on classes. On a sufficiently small disk
fix a reference position and use bump translations from it as a
local trivialization. On overlaps two such identifications differ
by a continuous family fixing the reference marks after identifying
the reference positions. Hence their action on classes is locally
constant. In particular a chosen class transports along a path,
independently of subdivision, and along a homotopy with fixed ends
the final class does not change. This last assertion follows by
subdividing its compact parameter square into small rectangles
mapping into single trivializations and cancelling shared edges.

In the closed triangle with vertices C,Q,A* remove the two vertices
C,Q. The remainder is convex and misses B. Transport the polygon
class from A* over this remainder. On the part in the open first
quadrant this agrees with the ordinary polygon class by the
continuous family of polygons. On the open chord CQ this gives
the required continuation. Comparing a marked embedding to this
class is locally constant at actual intersections by the same
correction of moving points as in §1. In particular this convention
does not choose a new label separately at each hit of the chord.

Deform P to the broken path C to Q to A* through broken paths with
intermediate vertex moving linearly from the midpoint of CA* to Q.
The start is always C, the end is A* and the only encounter with Q
is at the final break. None of these three positions belongs to the
earlier arc. All intersections are compactly away from the deleted
vertices, from the endpoints of the tested arc and from the ends
of the path parameter. Thus the localized degree is constant.
At the final break additivity gives the degree on CQ plus that on
D, with both path parameters increasing in traversal order.

The CQ term is zero. Since the triangle is elegant, there is an
isotopy of the triangle-marked polygon to the actual embedding
fixing Q,C,B. Its reversed Q-to-C subarcs deform CQ to the reversed
actual Q-to-C arc. The earlier arc being tested is kept **fixed**.
The interiors of the deforming paths avoid the three marks.
There is one further boundary to control. The isotopy need not
stay close to the triangle and might otherwise cross the far end
γ(b−L). In physical coordinates take a closed disk about B with
the marks B,Q,C,A*, the short actual B-to-C arc and the model
square in its interior, missing γ(b−L). Such a disk exists uniformly
at sufficiently small gaps by uniform continuity and separation.
Postcompose the path homotopy with radial retraction onto this
disk. Both end paths are unchanged and no new encounter with the
three interior marks is possible. The intermediate test paths do
not have to be embeddings.

Transport the class from the open CQ chord along this corrected
homotopy, using the local trivializations on the parameter strip
with the two endpoint lines removed. The transported class is a
label over the parameters of that strip. It need not be a
single-valued function of the physical position for arbitrary
deformations. Compactness excludes intersections near the two
endpoint lines. Local comparison with the actual marked curve
therefore cuts out a clopen piece of the compact intersection
set. At the final path there is no intersection at all by
injectivity of the original parametrization. Homotopy invariance
makes the selected CQ contribution zero. This proves the equality
of degrees.

In particular, when e is odd every path from Q to A* with interior
in the open first quadrant and contained in the normalized square
has an elegant earlier intersection. Straight interpolation to D
preserves these constraints, and the two ends avoid the earlier
arc. More generally a homotopy keeping endpoints off the tested
arc, avoiding B,Q,C at interior mark positions and avoiding the
far slit end preserves the degree with transported labels. There
is no unrestricted path-independence statement in the punctured
plane.

## 3. Odd selection and simultaneous points

For every sufficiently small fixed g the four-dimensional marked
count of [the slit paper, §2](2026-12-16-c4-slit-selection.md#2-a-direct-count-at-the-acute-gap),
restricted to elegant P hits, is odd. Here are the details specific
to this restriction.

* At the fixed gap use b modulo one, q strictly between b and b+g,
  and 0<s<L, 0<t<1. The complex residuals are γ(q)−Q and
  γ(b−s)−P(t), with the test translated back to physical coordinates.
  The normalization can be made using the predicted Q even off the
  first equation. The closure avoids s=0,L, the ends of the q
  interval and t=0 by separation and injectivity. At t=1 a root
  would be a square. Thus the same exclusions hold on a sufficiently
  close embedding homotopy at this gap by compactness. The labels
  remain clopen by §1.
* Use the [close embedding and smooth parity argument](2026-12-15-c4-marked-diagonal-arcs.md#3-a-square-count-on-a-single-long-gap).
  Concretely the conformal disk map onto the bounded domain extends
  homeomorphically to the boundary. Approach its boundary values on
  smaller circles, correcting the increasing boundary parametrization
  by uniformly close increasing smooth diffeomorphisms of the
  circle. Interpolate their increasing lifts to connect the
  parametrizations. A final small generic smooth perturbation
  through embeddings makes all square contacts transverse.
  This compares the count at the fixed gap only.
* On one such approximation decrease the gap to the empty end for
  BQC given by the smooth local graph property. The t=0 face still
  cannot contribute, and the only extra face is t=1. The marked
  polygon there is the positive square. In the parameters b,q,s,g
  the four real equations on that face are transverse square
  equations by the invertible changes of coordinates in the slit
  paper. For sufficiently late approximations every square clusters
  on a span smaller than both the chosen upper gap and L/2.
  Each elegant orbit contributes exactly once with order X B Q C
  after the unique long gap. The odd elegant orbit count follows
  from the smooth isotopy to an ellipse in the cited proof, where
  the cyclic quotient is taken before the boundary count. Excision
  and the mod-two boundary degree formula now give the assertion.

Project first to the genuine BQC triangles at this gap. Restrict
to elegant ones and use the parity of the fiber degree e as a weight.
This is locally constant on these roots by compact isolation and
the endpoint exclusions. The marked degree is the degree of the
first equation on the clopen part with e odd, modulo two. To see
this, use the [fiber product calculation](2026-12-15-c4-marked-diagonal-arcs.md#4-two-odd-degrees-and-the-projection-to-triples).
Around each base root the labels of the marked roots extend to
nearby actual distinct quadruples, and fixed fiber isolators work
in a sufficiently small base neighborhood. The selected parity is
constant there. Separate the compact parts of the base root set
with different parities, approximate the two real base equations
by a regular map with finitely many simple zeros inside these
neighborhoods, and freeze the fiber data near each such zero.
Excision and the product rule give the stated weight. This uses
no partition of a continuum of base zeros into arbitrarily small
disjoint isolators.

On any compact positive gap interval in range the selected base
has a compact connected family projecting onto the interval.
Indeed each clopen part has locally constant fiber degree, so a
finite clopen refinement into pieces missing fibers would contradict
the odd total. This is the [component argument of #229](2026-12-15-c4-actual-sign-parity.md#5-physical-scale-and-connected-matched-tests).
Apply the argument again over this connected family, first to P,
then to D over the enlarged family. The degree is odd in each
fiber by §2. This yields simultaneous earlier contacts

    X = 1 + it,       Y = u(1+i),       0<t,u<1

on **the same** BQC. In particular the five points Q,C,B,X,Y
are distinct. They stay uniformly separated on the compact family.
Their order relative to each other on the incoming arc is constant
by injectivity and connectedness. The missing sign at A* is also
constant. Neither claim is uniform down to gap zero.

At a fixed triangle with e odd, the two earlier hits can even be
taken on a **single earlier subarc confined to the clipping disk**
of §2. Concatenate the two path homotopies there, leaving D fixed
on the second half of the broken path during the deformation of
CQ. Match the labels along the seam by construction. The break
at Q has no intersection. The initial edge reparametrization can
be taken to be P itself. The selected degree over this interval
of tests stays odd, so one connected family of earlier hits joins
its ends. At the final test only D can be hit. Projecting that
family onto the earlier arc parameter gives an interval, every
point of which maps into the disk. This uses a fixed triangle,
without choosing isotopies continuously over a family of triangles.

For later contacts reflect in the normalized diagonal Q to A*
and reverse the curve parameter. The normalizing coordinates then
exchange C and B, while the two orientation reversals preserve
positive cyclic order. Equivalently repeat the upper-cut count
with the tested parameter b+g+s and the edge B to A*. The order
after the unique long gap is B Q C X. In the normalized plane the
polygon remains 0,1,X,i. This gives a separate odd base selection
with simultaneous later contacts on B to A* and Q to A*.

## 4. The two arms and the side of A*

At a fixed elegant triangle let e and f denote the signed degrees
on the inward diagonal D for the earlier and later tests, using
the outward parameters s on both. The degree on the entire
positively traversed C-to-B arc is f−e. The minus sign comes from
the reversal of the earlier parameter. The intervening long
portion misses the square. Write p for the signed elegant degree
of the same full arc on the ray t(1+i), t>1, again with the
curve variable first and ray variable second. Then

    f − e + p = 1.

Indeed extend the test to all t>0. Along an isotopy fixing B,Q,C
to the triangular polygon the compact C-to-B arcs stay uniformly
away from Q and uniformly bounded. The endpoints C and B miss
the ray. The whole-ray degree is therefore invariant, allowing
t=1 during this calculation. On the model segment from 1 to i
the unique crossing is elegant and the differential columns
i−1 and −(1+i) have positive determinant. Additivity on the
original square-free curve gives the formula. In particular if
both arm counts are odd on one triangle, the outer count is
odd and the [outer subarc result](2026-12-15-c4-marked-diagonal-arcs.md#5-what-the-selected-arc-actually-does)
gives a subarc in x+y≥2 running between the two boundary rays
and meeting every ray x−y=λ(x+y−2) with x+y>2. The two separate
odd selections alone do not give such a common triangle.

Even the signed intersections on the two tested arms do not
determine whether A* is inside the curve. The following local
examples check this limitation, without claiming to be square-free.
Keep the normalization above. Take the positive polygon

    Q=(0,0), C=(1,0), (M,0), (M,1/2), (1/2,1/2), B=(0,1)

and close back to Q, with M>5. Choose the earlier tested arc from
B backwards to (3,1/2) and the later one from C to (3,0), so the
middle portion is far outside the square. Such arcs can be assigned
the same small parameter length by reparametrization. The detour
from C through the two far vertices to (1/2,1/2) can be pulled
to its chord within the trapezoid it bounds. This fixes the
triangle and proves elegance also for the diagonal hit at its
midpoint. For the edge hit at (1,1/2) first straighten the
rectangular detour to that hit, then straighten the remaining
part from there to B. These changes fix the four marked points
for that test. In each case the earlier crossing has degree −1
and the later diagonal degree is zero. At the midpoint corner
the sign follows directly from the change of sign of x−y.
The point A* is outside.

Now replace the portion of BQ between (0,0.9) and (0,0.7) by
the polygonal path through the following successive points:

    (−0.1,0.9), (−0.1,1.1), (0.7,1.1), (0.7,0.75),
    (1.2,0.75), (1.2,1.3), (−0.3,1.3), (−0.3,0.7).

This path and the old portion bound a simple polygonal disk
whose interior misses the rest of the original curve. Sweeping
one boundary arc across the disk to the other is an isotopy
fixing all the tested marks. Both tested arms and their signed
counts are unchanged, but A* is now inside that disk and inside
the new positive curve. The additional intersection behavior
on the intervening B-to-Q arc matters for the side of A*.

The extra contact therefore gives a barrier for paths in the
specified marking class, not a fourth corner. A proof of C4
still needs a mechanism forcing an endpoint contact at A* or
another contradiction to square exclusion.
