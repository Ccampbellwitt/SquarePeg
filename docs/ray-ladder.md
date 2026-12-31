# Model-free outward-ray winding ladder

**Paper theorem under square exclusion, with fixed refined labels.**
The reverse exterior class with q_A=−1 has a degree-carrying beyond-Q
mark which is a wide true observer, without any limiting spiral.
A second, ordered beyond-Q mark is available on the complementary
arc. Both are genuine and distinct at positive base size. This
does not assert that all arbitrary initial odd cells contain this
refined q class, nor identify Q with either mark.

## 1. Two winding coordinates on the actual outward ray

Normalize A=0, B=1, C=i, Q=1+i by a direct similarity, with
reverse boundary order C→B→A→C. The short avoiding arc S=C→B
and remaining long arc L=B→C through A are positively traversed.
Short/long refer to marked cyclic arcs, not metric length.
Close them by respective return chords BC and CB. On
\[
 R(\lambda)=A+\lambda(Q-A),\quad \lambda>1
\]
the chords and their endpoints are absent. At a point off Γ
let W_s,W_l be the windings of the closed loops. The return
chords cancel; positive Jordan orientation gives
\[
 w=W_s+W_l\in\{0,1\},\qquad J=2W_s-w.
\]
Here w=1 inside and 0 outside. At Q, the coordinates are
(q_A,q−q_A), where q is the inside indicator of Q by square
exclusion. At a sufficiently large ray parameter both vanish.
Restrict to the compact ray interval with these clear ends.

At a short hit, W_l=l is locally constant and J=w−2l
at nearby off-curve points. At a long hit, W_s=k is locally
constant and J=2k−w. Thus the two threshold functions
\[
 T_l=\mathbf1_{J\ge 1-2l},\qquad
 U_k=\mathbf1_{J\ge 2k}
\]
change only at prescribed colored hits. At a short hit
with W_l=l, T_l equals w off the curve; at every other
short hit and at every long hit T_l is locally constant.
At a long hit with W_s=k, U_k equals 1−w; at all other
hits U_k is locally constant. Only integer windings and the
two values of w are used.

Use H(R)=Im((R−A)/(Q−A)), oriented by increasing positive
boundary parameter, selecting Re((R−A)/(Q−A))>1. The
degree of H on an isolated collection of ray hits between
two clear ray parameters equals the winding about the near
parameter minus the winding about the far parameter. This
follows by subtracting signed outward-ray counts, or by
polygonal approximation preserving endpoint clearance and
selected scalar degrees. Tangencies, vertex hits, nonisolated
hits and ray segments of the curve are allowed.

For each threshold, its selected compact ray hits are
disjoint from all other hits: opposite arc windings are
locally constant, and the two arcs intersect only at B,C
off the ray. Isolate those hits in a finite disjoint union
of ray intervals with clear endpoints, missing all other
hits and on each of which the prescribed other winding
is constant. Compact separation provides these intervals
even for whole segments of hits. The threshold extends
locally constantly over all nonselected hits. Summing the
winding differences over the intervals, its total change
from Q to the large endpoint gives the signed scalar masses
\[
 d_s(l)=\mathbf1_{2q_A-q\ge1-2l}-\mathbf1_{0\ge1-2l},\qquad
 d_l(k)=\mathbf1_{0\ge2k}-\mathbf1_{2q_A-q\ge2k}.
\]
The minus sign for T_l and plus sign for U_k come from the
local expressions w and 1−w, respectively. Euclid and
Erdős independently audited these identities including
nontransverse isolated sets.

## 2. The wide exterior mark no longer needs an exact model

Take E with exterior Q and q_A=−1. Then J(Q)=−2.
The short marker class W_l=1 has signed scalar degree −1
(T_1 goes from 0 to 1). It gives a genuine mark Y on C→B,
Y=A+μ(Q−A), μ>1, whose complementary B→C arc closed
by CB has winding ONE about Y. The geometric angular
increment at Y from B to C has residue −α,
0<α<π/2. Hence the true turn is 2π−α>3π/2. This wide
subclass carries the nonzero fiber degree independently
of the exact 180° model. The separate exact interval
proof of all-hit protection is kept for reference and
starting-order margins.

On a compact positive-side base band, both endpoints are
off the ray, Q remains off Γ, and the winding label about
Y is locally constant on the actual marked root set.
The ray coefficient is bounded by diameter divided by
positive diagonal size. The ordinary scalar-fiber product
and clopen isolation multiply the base degree by −1;
uniqueness or transversality of the extra mark is not needed.

**Simultaneous collapse.** If base side tends to zero
and A,B,C,Q→P but Y→Y₀≠P, fix a homeomorphism of the
closed unit disk onto the closed Jordan domain K.
The inverse images of B,C approach one boundary point.
The image of their straight chord tends uniformly to P
and misses Y. As seen from Y it lies in a small sector
about P−Y₀; its argument increment tends to zero. The
true lift on K minus the boundary observer Y is unique
up to a constant since disk minus a boundary point is
simply connected. This contradicts the turn >270°. Hence
Y must collapse with the base, uniformly in absolute
distance along all such shrinking sequences on a fixed curve.

Wide Y avoids every supporting mark. It also avoids fixed
exterior tangent-disk cuts for sufficiently small side.
If sides tend to zero with exterior tangent disks of
radius at least D>0 at their actual Y, the mapped chord
lies in a ball of shrinking radius η about Y. The disk
avoidance confines its directions to one sector of width
π+2arcsin(η/(2D))<3π/2, contrary to the true increment.
This cutoff depends on D and the fixed curve; no bound
linear in side is asserted.

## 3. An ordered second mark with nonzero joint degree

For E, U_0 increases from 0 to 1, so the long beyond-Q
markers Z with W_s=0 have scalar degree +1. This also
holds for I (inside Q, q_A=0), where J(Q)=−1. A long mark
can be on either A→C or B→A. Its label W_s=0 is narrow
and does not imply that it shrinks with the base.

More strongly for E, at each such Z the threshold T_1 is
locally constant 1 since J=−w. Restrict the short marker
fiber to 1<λ_Y<λ_Z; applying §1 with a clear ray endpoint
just before Z gives degree −1 for every chosen Z. Multiply
by the long fiber degree +1. The ordered double-marker
fiber has degree −1 (use actual positive marker parameters
Z,Y and rows H_Z,H_Y; exchanging both does not change it).

This product applies to original compact positive-side
isolators. The two marks belong to different open arcs
and cannot coincide; equal ray coefficients would coincide
physically. Their order and labels are clopen among actual
joint roots and the endpoints and λ=1 remain clear. Thus
the genuine five-contact selection
\[
 A,B,C,Y,Z\in\Gamma,\qquad 1<\lambda_Y<\lambda_Z,
 \qquad W_l(Y)=1,\ W_s(Z)=0
\]
multiplies the E base degree by −1 and supports the original
compact cap continuation. Y is wide and collapses with
the base; Z is not assumed protected. This does not
identify the predicted fourth corner.

## 4. A closed-domain bridge beyond exterior Q

Here a pointwise existence statement is stronger than the
mere ordering, but it is NOT identified with the product
degree above. At exterior off-curve ray points define
negative color if W_s≤−1 and positive color if W_s≥0.
Their closures within the compact ray [Q,far endpoint]
are disjoint. Near a short hit, W_l is fixed and exterior
W_s=−W_l; near a long hit W_s is fixed directly. So no
point can be approached by both exterior colors.

For E, Q is negative and the far end positive. Take b
the first point of the positive exterior closure and a
the last point of the negative exterior closure before b.
The closures are disjoint compact sets, hence 1<a<b.
Both ends are on Γ. There is no exterior point in (a,b),
so [R(a),R(b)]⊂K. Throughout the interval define the
interior coordinate by W_s at interior points and long
hits, and by 1−W_l at short hits. It is a locally constant
integer on the entire interval, including ray segments of
Γ, by the same disjoint-arc argument. Call its constant j.
Near a the exterior coordinate k_a≤−1 gives j=k_a+1
at a short hit or j=k_a at a long hit. Near b the
exterior coordinate k_b≥0 gives j=k_b+1 at a short hit or
j=k_b at a long hit. Necessarily j=0, k_a=−1, k_b=0,
a is short and b is long. Thus Y=R(a), Z=R(b) are
precisely the wide and narrow ordered marks, and
\[
 [Y,Z]\subseteq K.
\]
Some open subinterval lies in the interior: otherwise
a connected segment of Γ would lie in the union of two
disjoint compact arc-hit sets while meeting both.
Interior tangencies and boundary segments may occur.
The bridge relation is closed but not shown clopen or
continuously selectable, so do not restrict §3's degree
to bridges without further proof.

If such individually chosen bridges have Y and the base
shrinking together but Z remaining away, a subsequence
limits to a genuine straight segment in K from the
shrinking point to the limiting companion. Direction
coverage alone does not exclude that situation.

## 5. Scope

[test_ray_ladder.py](../tests/test_ray_ladder.py) checks both
threshold degrees, ordered product and an actual closed-domain
bridge by exact rational segment cuts on two local polygon
examples (not globally square-free). [RayLadder](../SquarePeg/RayLadder.lean)
contains supporting integer threshold, prefix and bridge algebra
awaiting Lean CI. The Jordan topology and degree/product
application remain paper arguments, audited independently by
Euclid and Erdős.

The exact model restriction has been removed for the **wide
exterior marker**, conditional on the specified reverse q_A
class. This does not guarantee that class on every Jordan
curve, rule out separated narrow companions, derive a common
base, or force positive-size square contact. C4 and ROOT remain
open.

**Further paper refinement.** [Full ray colors and connected interior level continuation](ray-bridge-continuation.md) improve the pointwise bridge to an open-interior segment, carry an actual nonzero interior level fiber across compact positive base continua, and extend the ladder to an outward half-circle. Two distinct escaping genuine bridge directions at a full-direction arm would contradict the angular cut lemma. The [fixed-polygon switch](ray-bridge-switch.md) excludes connected selection of transition bridges in general; the ordered double-marker degree is still not a bridge-endpoint degree.
