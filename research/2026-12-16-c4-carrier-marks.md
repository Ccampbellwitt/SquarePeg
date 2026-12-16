# C4 · A marked quadrilateral at the exchange length

**Paper result conditional on square exclusion.** The
[ordered continuation](2026-12-16-c4-carrier-order.md) uses §§1–4
and then directly retains the elegant edge and ordered lens contacts.
Sections 5–8 here give an independent angle argument, with the same
carrier and an additional prescribed angular level.

Use the notation
of [the elegant slit](2026-12-16-c4-elegant-slit.md), with a positive
parametrization γ by turns of a Jordan curve Γ. For an actual
triangle Q,C,B in positive boundary order put

    v=C−Q,     B=Q+iv,     A*=Q+(1+i)v.

In normalized coordinates based at Q with unit v, these points are
0,1,i,1+i. A fourth actual vertex Y has normalized coordinate
w=(Y−Q)/v. Require the cyclic order Q,C,Y,B. Fix any
[exact exchange carrier](2026-12-15-c4-exchange-length.md) K of
length e and impose **(C,Y) ∈ K** in this directed order.

## 1. Conclusions

There is such a configuration on the open diagonal w=t(1+i),
0<t<1. In particular

    |CY|=|YB|=e,      |CQ|=|BQ|=e/√((1−t)²+t²)>e,
    √2 e < |BC| ≤ 2e.

Here |UV| denotes Euclidean distance. There is also a compact
connected family of such ordered marked configurations, keeping
(C,Y) in K, allowing w to vary in the closed triangle
T={0≤Im w≤Re w≤1}. The family meets two different open edges
of T. More precisely, either

* one such family meets both CA* and QA*, or
* one meets CA* and QC, and a different one meets QC and QA*.

In the second alternative there are two different configurations
with a collinear mark on QC. Different configurations may use
the same normalized w. The edges here are in normalized coordinates.
An endpoint of an edge cannot occur. Throughout these families
|CQ|>e and |BY|≥e. The latter equality holds exactly on QA*.
Indeed |1−w|<1 on T away from Q,A*, and
|i−w|²−|1−w|²=2(Re w−Im w). The strict excess of |CQ|
over e is uniform on the entire compact configuration set for K.

[The earlier marked-diagonal argument, §6](2026-12-15-c4-marked-diagonal-arcs.md#6-a-protected-contact-on-an-actual-square-edge)
already obtains the CA* contact with CY prescribed. Its §1 inward
diagonal result puts a **triangle leg** in K. Here the prescribed
chord ends at the diagonal mark, giving two equal exchange lengths
and two strictly longer legs. The assertion concerns membership
in K only for CY. The equality of the length of YB does not imply
its membership.

## 2. An equation for the carrier

In the open ordered-pair cylinder N the carrier separates its ends.
Write each point as (u,a) with midpoint longitude
u=exp(2πi(start+gap/2)) and centered height a=2gap−1. Exchange
sends (u,a) to (−u,−a). If a bottom-to-top path (u,a) misses K,
then for (z,b) in K the number

    a − b Re(u/z) + i Im(u/z)

never vanishes. A zero would put the path on K or its exchange,
which is K. The real part is strictly negative at the bottom and
strictly positive at the top. Lift the argument continuously on
the product of the path interval and K, beginning in (π/2,3π/2).
This is the covering homotopy property for the exponential. Exchange
of (z,b) conjugates the number, so the two lifted arguments sum
to 2π. By connectedness of K the final values lie in a single
interval (−π/2,π/2)+2πn, incompatible with that sum.

On the closed cylinder let f be distance to K with negative sign
in the component of its complement containing the bottom and
positive sign elsewhere. Components of the complement are open.
This is continuous, negative near the bottom, positive near the top
and zero exactly on K. Use f(C,Y) in parameter coordinates.

## 3. Compactness and the edge degrees

Use four free parameters on the open cyclic-order chamber Q,C,Y,B
of the four-torus. Use the same letters for their image points.
Write g for the positive parameter gap C to Y. Our five real
equations are

    B−Q−i(C−Q)=0,    Y−Q−w(C−Q)=0,    f(C,Y)=0.

On an edge use the open linear parameter of w as fifth variable.
All degrees below are modulo two. The same compactness argument
applies on all of T and with f replaced by any straight
interpolation to g−g₀, for fixed 0<g₀<1. Indeed the last equation
keeps g in a compact subinterval of (0,1), so |CY| is bounded
below. Since |CY|=|1−w||v|≤|v|, the three triangle vertices
stay distinct, and so do C,Y. The point i is outside T so Y
cannot approach B. If Y approached Q the two arcs between them
contain C and B respectively. One of these arcs must shrink in
parameter by injectivity and continuity of the inverse, contradicting
the distinct limiting triangle. This excludes all collisions, also
at w=0,1. At w=1+i there would be a square. Hence the full root set
is compact in the chamber times T and misses its corners. The edge
degrees equal those for the cut g=g₀.

The open CA* edge has odd degree by the earlier §6 argument,
using all positively cyclic configurations. We recall the proof
simultaneously for CA* and QA*. At g=g₀ transfer to a sufficiently
late generic smooth approximation by a uniformly close embedding
homotopy as in [the elegant slit](2026-12-16-c4-elegant-slit.md).
Compactness at the fixed cut protects the degree. On this one
smooth curve consider g₀≤g<1 and the four real equations without
the cut equation. As g tends to one the complementary arc Y to C
through B,Q shrinks, so it cannot contain the right triangle on a
smooth local graph of sufficiently small slope. Away from one the
same partial-collision exclusions hold. On either edge the endpoint
other than A* is excluded. The A* face consists exactly of positively
cyclic squares with CY gap at least g₀. The equations on that face
are transverse by genericity. All squares of sufficiently late
approximations cluster on arcs shorter than min(g₀,1−g₀) by
compactness and square exclusion on Γ. Each positive cyclic orbit
therefore has exactly one labeling with CY above the cut.

For clarity the parity input for all positive cyclic square orbits
is the same smooth isotopy argument as for elegant ones. During
a generic smooth isotopy to a noncircular ellipse take the free
cyclic quotient of the transverse square cobordism, retaining the
positive cyclic order. The order is clopen, the uniform local graph
condition excludes collapse, and the ellipse has one transverse
orbit. Thus this count is odd. The boundary degree formula now
gives odd degree on each edge at g₀. In this use of the formula
the residuals need not be regular away from the square face.
One can truncate near g=1, excise to a compact isolator, and use
a small regular perturbation preserving both cut degrees and the
transverse face count. Eliminating g−g₀ on its cut simply uses g
as a coordinate.

## 4. Connected families

Denote the full compact zero set over T by Z. On every clopen
piece of Z the three localized edge degrees sum to zero modulo
two. Indeed isolate that piece in the chamber times T away from
the other roots, collisions and the three corners. The five real
residuals on this six-dimensional region have no zeros on the
artificial boundary. The relative boundary degree formula gives
the sum assertion. Equivalently approximate the residuals there
by a smooth map transverse to zero on the interior and each edge,
keeping all zeros away from the artificial frontier and corners.
The compact one-manifold of zeros has an even number of boundary
points, and the three edge counts are unchanged by the approximation.

If a component meets both CA* and QA* we are done. Otherwise
separate the two compact edge root sets by a clopen partition of
Z using compact quasicomponents and finite covers. On the piece
containing the CA* roots the CA* degree is odd and the QA* degree
zero. Some component there meets both CA* and QC, since otherwise
another clopen separation would leave an odd CA* degree alone.
The other piece gives a component meeting QA* and QC by the same
argument. This proves the alternatives.

The scale gain compares distances on one configuration. It does
not produce an essential family at smaller maximum scale or show
that a chosen minimum essential family contains these configurations.
No matching of actual missing corners or solution of C4 follows.

One quantitative refinement distinguishes the two alternatives.
Write D for the diameter of Γ. On every configuration in Z,

    |1−w| = √2 e/|BC| ≥ √2 e/D.

If D<2e then no such w has Re w=1/2 since on that vertical
segment in T one has |1−w|≤1/√2. Also every eligible QC mark
has Re w<1/2 by the same bound. Consequently the CA* family
must reach QA*, entirely in Re w>1/2. In particular it gives
a diagonal mark t>1/2. Without this diameter restriction, any
family running from CA* to QC either crosses Re w=1/2 or ends
at a QC mark with Re w≥1/2, and either event implies D≥2e.

## 5. Keeping CY in K while prescribing the triangle leg

There is a stronger continuation if we let Y move **anywhere** on
the positive arc C to B. For every 0<δ<e a compact connected family
of such configurations keeps (C,Y) in K, runs from a CA* mark
to a triangle of leg δ and has |CQ|≥δ throughout. Thus |CQ|
realizes every value in (0,e] with this same exchange constraint.
The mark need not stay inside the square. In fact along a sequence
of these small legs the normalized Y must escape to infinity.
This result uses the exclusion of *all* squares on Γ.

Work now in the four-dimensional open chamber of Q,C,Y,B.
Use only the three real equations

    R = (B−Q−i(C−Q), f(C,Y)) = 0.

Call their solutions marks in this section. On any part with
L=|CQ|≥δ, all possible limit collisions are excluded except Y=B.
Indeed CY has length e, the triangle stays distinct and Y cannot
merge with the nonconsecutive vertex Q. Allow Y=B in this compact
closure. Square exclusion puts A* off Γ throughout.

Use the ratio

    r(Z) = (1−i)(Z−A*)/(Z−C).

It is nonzero on the reverse arc B to Y, since that arc avoids C
and A* is missing. It starts at r(B)=1. Let θ be its real argument
lift along this arc starting at zero, evaluated at Y. This is a
continuous real function on the marks, including Y=B where θ=0.
Indeed use linear interpolation of lifted curve parameters along
the reverse arc to get a continuous homotopy from the constant
direction 1. This homotopy is constant at a merger. We can also
define the lift on a neighborhood of any compact part of the marks
in the open chamber by taking the principal argument of
r(B) as initial value and lifting the argument of r itself. Here
A* is still predicted from Q,C, even off the first complex equation.
The initial value is continuous as r(B) is close to 1. Keeping this
initial argument matters for the ambient edge test. Simply dividing
by r(B) would move the angle level off the triangle locus.

The edge direction is that of i−1. More precisely, let
Λ=3π/4+2πℤ. Then θ∈Λ exactly when (Y−A*)/(Y−C) is strictly
negative real, that is, Y is strictly between C and A*.
These marks form a compact set by §3, all with L>e. Their total
mod-two degree, imposing θ as the fourth equation at these
levels, is odd. To verify the change from the edge degree, write
w=(Y−Q)/v=x+iy. Eliminating the edge parameter t from
w=1+it leaves x−1=0 with 0<y<1. This elimination is a
translation in t depending continuously on the four parameters,
followed by the product property of degree. Division by v is
invertible in the complex mark residual and preserves mod-two
degree, for example by local trivialization or the mod-two Thom
class of a vector bundle automorphism. Near an edge root the local
angle branch of (w−1−i)/(w−1) minus its value on the edge is
a nonvanishing factor times x−1, since the derivative normal to
the edge is nonzero. These computations also hold on an ambient
neighborhood by using the predicted A*=Q+(1+i)v and the same
angle construction. For the numerator the arc still avoids A*
on a sufficiently small neighborhood, by compact separation.
Thus local excision gives the claimed degree.

Choose λ∈Λ such that the CA* degree on θ=λ is odd. Only
finitely many levels occur on the compact edge roots. Restrict
to L≥δ and the closed side θλ≥λ², which excludes the value 0
at the merger. This is a compact set of
marks in the open chamber, since Y=B is now excluded. Denote it
by Zδ. Its two designated faces θ=λ and L=δ are disjoint since
the former has L>e. Some component joins them. Otherwise a clopen
piece would contain the entire θ=λ face and avoid L=δ. On this
compact piece the degree at θ=λ would have to vanish. Indeed
isolate the piece by an open neighborhood with compact closure
avoiding L=δ, Y=B and all other marks on the chosen closed side.
On this neighborhood use the equations (R,θ−s) and vary s from
λ along that half-line to beyond the bounded angle range. There
is no boundary zero, and no final zero. The initial degree is the
selected odd one, a contradiction. The neighborhood may be taken
inside the domain of the angle constructions by compactness, on its closure.
This proves the continuation without any assumption of regular
triangle fibers or continuous choices of the mark.

At L=e, both CQ and BQ have the exchange length while CY belongs
to the given carrier. At L→0 the arc B to C through Q shrinks
in parameter, since Y stays far from C. The angle barrier has
removed the finite merger, but the limiting triangle can collapse
with a far Y. No carrier membership for CQ or BQ is inferred.

Two consequences of the same proof are worth recording. First,
L=e/√2 gives |BC|=e simultaneously with (C,Y) in K. In fact
for each 0<δ≤e the mod-two degree of (R,L−δ) on the chosen
side is odd. The two-face boundary identity on Zδ
gives this, since θ=λ carries odd degree and the faces are
disjoint also for δ=e. For precision, in an isolating region
for Zδ apply the boundary identity to the five residuals
(R, ±(θ−λ)−u, L−δ−v) with two extra nonnegative variables
u,v and the sign chosen for the retained side. Take upper bounds
strictly larger than all occurring values. The faces u=0,v=0
are exactly the two counts after eliminating the other variable.
The argument uses only compact isolation, as in §4.

Second, in the direction away from zero the marked angle realizes
all intermediate values between λ and the next value of
−π/4+2πℤ. On the small-leg face the ratio r(Y)/(1−i) differs
from 1 by a vector of modulus δ/e. Hence the stated conclusion
follows by connectedness as δ decreases to zero.

## 6. A second genuine mark on the same triangle

In addition to Y of §5 we can keep a point X strictly between
C and A*, on the open positive arc C to B, on **the same triangle**.
For the directed pair (C,X) use the top component U of the open
subset of the closed pair cylinder defined by length < e, namely
the component meeting the end circle at gap 1. Then we can impose

    (C,X) ∈ U,       (C,Y) ∈ K,       0<L≤e.

Every leg in the displayed interval occurs. X,Y are distinct
because |CX|<L≤|CY|. We can require the cyclic order
**Q,C,Y,X,B**. In particular the two directed pairs have the
same start.

First, U does not meet the bottom at gap zero since K separates
the ends and lies entirely on length e. The components of the
short-chord region are relatively clopen in it since it is open in
a locally path connected cylinder. Whole collars of the two ends
belong to their respective components by compactness.

Fix 0<δ<e. Trim the crossing in §5 to a compact connected
crossing of δ≤L≤e. Indeed, in the closed subspace L≤e of that
family, if no component reached both faces, separate the two faces
by a clopen partition there. The part containing the δ face is
closed in the original family and also relatively open since it
misses L=e. This contradicts connectedness.

On the trimmed family the inequality λθ(Y)>λ² is now strict
since equality requires L>e. Compute θ(Z) on the reverse arc
from B to Y by continuously lifting the same ratio starting at B.
On this family times the unit interval these angles vary
continuously, using linear interpolation of reverse parameter
distances. At B the value is zero. Thus the scalar λθ(Z)−λ²
has strictly opposite signs on the ends. By [root projection](../SquarePeg/RootProjection.lean)
a compact connected family of roots X projects onto the entire
trimmed family. At each root θ(X)=λ, so X is strictly between
C and A*. Its parameter lies strictly between Y and B on the
positive arc. This proves the simultaneous contact with the
asserted strict order.

Every such marked family for sufficiently small δ has (C,X) in
U throughout. Indeed |CX|<L≤e, so the connected image lies in one
component of the short-chord region. At L=δ the distance |CX|
is less than δ. By injectivity and inverse continuity the gap
C to X must therefore be close to either zero or one. It is larger
than the gap C to Y, uniformly bounded away from zero since
(C,Y) belongs to K. Thus it lies in the top collar for δ small
enough. This proves the claim, without a monotonicity assumption
on any distance along the given curve.

## 7. Connected continuation of both marks to the top end

For a limit as δ decreases to zero, keep the five parameters
on their circles, L, and the forward gaps C to X and C to Y in
the closed unit interval. We may include all cyclic gaps as
additional coordinates. Take a Hausdorff limit along a subsequence
of the compact connected families, in this compact metric product.
It is compact connected and still projects onto [0,e]. At each
positive leg compact protection preserves all conclusions. At
leg zero Q,C,B,X coincide, (C,Y) remains in K and the gap C to X
is 1 by the collar argument. In particular the limit reaches the
specified top collapse, with Y still far away. In the positive
order this means that the shrinking arc X to C goes through B,Q.
The angle used above need not extend to collapse.

This continuation keeps an additional actual edge point, even
though the leg and the edge mark can shrink together. It supplies
no essential phase on a smaller triangle family. In particular
a family ending only at the gap-one face for CX need not reach
the gap-zero face. There is no deduction here that CQ, BQ or
CX lies in the given carrier or that the missing corner is genuine.

Two additional lengths reach e on the very same connected family,
possibly at different parents. Indeed for X=Q+(1+it)v one has

    |QX| = L√(1+t²),        |BX| = L√(1+(1−t)²).

Both lie strictly between L and √2 L, so each attains e at some
leg strictly between e/√2 and e. Also max(|QX|,|BX|) is at least
√5 L/2. These length tests add no carrier membership.

The [Lean lift and escape proof](../SquarePeg/MarkedEscape.lean)
takes the localized boundary index as input. The geometric
construction of that index by smooth approximation remains on paper.

## 8. A third mark on one fixed alternative

On the same positive-leg family, the arc from Y to B has an
additional genuine point W on either the open segment CQ or the
open segment QA*. One choice works throughout a compact connected
continuation covering all the leg lengths. The six vertices
Q,C,Y,X,W,B are distinct at every positive leg. We have not
prescribed the order between X and W.

For any of the three directed segments RS equal to CA*, CQ, QA*
use the continuous argument along the reverse arc B to Y of

    (Z−S)/(Z−R).

All segment endpoints are off this arc. For Q this uses the
parameter order. The start B misses all three segments. So does
Y, since their interiors are at distance strictly less than L
from C while |CY|=e≥L. In the normalized coordinates the start
direction of each ratio is constant. Choose an argument there
off the odd multiples of π and lift continuously along the reverse
arc. The difference between the lifted final and initial arguments,
less the difference between their principal values, divided by 2π
is an integer j_RS. This counts the net crossings of odd multiples
of π and is locally constant throughout the family.

We have j_CA*=j_CQ+j_QA*. In fact the ratios multiply and their
principal endpoint arguments add without a carry. To see the latter
at either endpoint Z=B or Y, the point Z is outside the entire
closed triangle CQA*, by strict convexity of the disk centered
at C and the exclusions at Q,A*. Thus the three vectors from Z
to these vertices have arguments in a common open semicircle.
The principal differences telescope. On the other hand j_CA*
is nonzero since the continuous angle from §6 crossed the selected
level λ strictly between its two endpoint values. Hence one of
the other two integers is nonzero with the same choice throughout.
Its start and end lifts straddle a fixed odd multiple of π since
neither endpoint can meet one. Apply root projection to that
angle on the connected family already carrying X, using the
same reverse arc B to Y. The new mark W is distinct from X since
the three open edges are pairwise disjoint. Taking the compact
limit as in §7 preserves this assertion on every positive leg
after passing to a subsequence with one fixed edge. All edge
marks collapse with the triangle at leg zero.
