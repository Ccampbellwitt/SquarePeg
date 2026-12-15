# C4-G · Two marks on one parent triangle

December 15, 2026. C4 and ROOT remain open.

The [full-circle transfer in K111][K111] produces a connected family of
marks with no real lift of the mark phase. There is a stronger conclusion.
**One connected family of ordered pairs of marks on the same parent
runs from offset zero to offset one.** In particular it attains the
[exchange distance](2026-12-15-c4-exchange-length.md) of the fixed
Jordan curve. No radial order or bound on returns is needed.

There is a restriction on losing all separated pairs to parent collapse
as the subcritical threshold tends to the minimum. In that event a
new minimum family must have one specified endpoint confined to an
arc traced out in the limit by connected passages of arbitrarily small
genuine triangles. A fixed endpoint would give a square. Section 5
gives the precise alternatives.

## 1. Two simultaneous zeros

Let T be connected, Y compact connected and nonempty, and s a continuous
involution of Y. If a continuous real w on T × Y is strictly negative
on one whole fiber and strictly positive on another, then

    w(t,y) = w(t,s y) = 0

for some t,y. Otherwise normalize the nowhere vanishing complex function

    w(t,y) + w(t,s y) + i (w(t,y) − w(t,s y))

to a circle map F. Exchange inverts F. Existence of a continuous real
argument odd under exchange is locally constant in t. Indeed the ratio
of sufficiently close slices avoids the negative real ray uniformly by
compactness of Y. Its principal argument is odd and can be added or
subtracted. The positive slice has such an argument. On the negative
slice any odd argument must vanish somewhere by connectedness, impossible.

[OddLift](../SquarePeg/OddLift.lean) and
[PairLevel](../SquarePeg/PairLevel.lean) verify this, including the
application to every compact connected exchange-invariant family in
the ordered chord band. Pull w back by the endpoint projection and
subtract the desired level. For an embedded circle γ, one positive e
works for every such scalar sweep, since there is an entire exchange
family at distance e. The two zeros are over a **common** t. This
proof alone makes no assertion about their connected components.

## 2. A connected sweep of pairs

Now T is compact connected metric, with a continuous function
W on T × S¹ and a,b in T such that W(a,·) < c < W(b,·).
Write E(r) = exp(2πir). There is a compact connected family P of
triples (t,x,r) in T × S¹ × [0,1], meeting both r=0 and r=1, with

    y = x E(r),       W(t,x) = W(t,y) = c.

Here x,y are absolute circle coordinates. This is a paper theorem
with the following Lean steps.

**Equal heights.** Two continuous real functions f,g on [0,1] with a
common minimum at 0 and a common maximum at 1 have a compact connected
set of equal-height pairs (s,t) joining (0,0) to (1,1). To see this,
suppose a clopen partition of the equality set separated those corners.
Take a continuous function u on the square equal to 0 and 1 on the
two pieces. Paste exp(iπu) on f≤g to exp(−iπu) on f≥g. They agree at
equality. A lift starting at zero, available by contraction of the
square, would end at π along the left and top edges and at −π along
the bottom and right edges. See [EqualHeight](../SquarePeg/EqualHeight.lean).

**From a loop to pairs.** On an annulus with height coordinate in
[0,1], take a loop with angular winding one. Cut it at a minimum and
maximum of height and run both arcs from low to high. For constant
height use any two distinct parameter cuts. Choose angular lifts in
turns agreeing initially. Order the arcs so their final difference is
one. On the connected equal-height family their difference runs from
zero to one. Trim to one compact connected crossing in the closed
strip of differences [0,1]. Indeed if no component joined the strip
faces, separate those faces by a clopen partition in the strip and
adjoin the two closed outer portions to get a disconnection.
[StripCrossing](../SquarePeg/StripCrossing.lean) verifies the trimming,
and [paired_arc_sweep](../SquarePeg/MarkSweep.lean) verifies the
combined conclusion from the two height functions and angular lifts.
Neither the heights nor the difference need be monotone.

**Approximation and return to T.** For each n take a finite 1/n-chain
from a to b. Such chains exist because the reachable set is clopen.
Use its successive entries as equally spaced row labels of a triangulated annulus,
with angular mesh at most 1/n and triangles confined to a single
row interval and angular cell. Sample W−c at vertices, perturb by
less than 1/n to avoid vertex zeros, keeping the end signs, and
interpolate affinely. The zero set consists of disjoint simple
polygonal loops in the interior. There are finitely many since
each triangle has at most one segment, with two incident segments
at each crossed edge and no vertex zeros. At least one loop is
essential. A generic path across the annulus changes sign an odd
number of times, and meets each disk-bounding loop evenly. A simple
essential loop has winding ±1 by the Jordan curve theorem in the
planar annulus. Orient it positively and apply the preceding step.

For each resulting pair replace its common height by the same lower
row label in T, assigning a row height its own label. Keep the first
angle and the real difference r. The two residuals tend uniformly to
zero by uniform continuity of W, since the sample labels in a cell
are at most 1/n apart. Take closures and a Hausdorff convergent
subsequence in the fixed compact product. Both end offsets survive.
Rounding need not be continuous. For fixed n the unrounded pair set
is connected, hence admits arbitrarily fine chains between any two
points. With height steps smaller than one row interval and other
steps at most 1/n, rounded steps in the maximum metric are at most
1/n. The closures therefore admit chains of steps at most 3/n. A
disconnected limit would separate the late sets between two open
neighborhoods a fixed positive distance apart, which is impossible.
This proves the assertion without inserting paths into T.

## 3. What survives on this very family

The two projections (t,x) and (t,y) of P intersect at the end offsets,
so their union S is compact connected in the level. Let β be any
continuous circle-valued function of t. A lift of the mark divided by
β on S would give, by subtraction, a real lift of y/x on P vanishing
where x=y. In turns it differs from r by a constant integer, impossible
at the two ends. This is [pair_essential](../SquarePeg/MarkSweep.lean).
Hence the union meets every continuous section of the mark circle,
since a missing ratio 1 gives a real branch.

The projection of P into the ordered band meets every carrier avoiding
the ends by [sweep_meets_carrier](../SquarePeg/ExchangeChord.lean).
In particular some pair has physical distance e. This holds for the
same S carrying the winding. The section hit and the distance hit can
be at different parents. At the e hit at least one mark has distance
at least e/2 from any given anchor.

## 4. Application to the minimum leg

Use the [minimum essential triangle scale][minimum] in **leg units**
M, on one hypothetical square-free Jordan curve Γ. We assume the
paper input that an essential family exists. As in [K106–K111][K111],
work with a compact connected family T of genuine triangles including
collapse, A,B ∈ Γ, C=A+J(B−A) ∈ Γ, J a fixed quarter turn. Keep the
forward offset u from A to B with both ends attained and L=|B−A|≤M.
Write α for the circle coordinate on Γ. For M/√2 ≤ d < M let D_d
consist of ordered chords (U,V) in the closed band of length ≤d with

    U+J(V−U) ∈ Γ   or   V+J(V−U) ∈ Γ.

Both ends belong. Off collapse square exclusion makes the choice
unique. On the compact physical image the third vertex is continuous
by gluing on the two closed pieces. The relative leg lift below M
from [the minimum argument][minimum] gives a lift of α(V)/α(U) zero
at equality, using opposite signs for the two choices of right angle.
Consequently no component of D_d meets both ends. Partition it into
two clopen pieces D⁰_d,D¹_d containing the corresponding ends. In
a fixed compatible band metric use

    w_d(q) = dist(q,D⁰_d) / (dist(q,D⁰_d) + dist(q,D¹_d)).

This choice of extension matters in Section 5. Subtract the forward
offset of q to obtain a continuous φ_d(U,V) on Γ², zero on the
diagonal since the two end values agree after subtraction. Take

    W_d(t,X) = u + φ_d(A,X) − φ_d(B,X),     c = 1/2.

Identify X with its circle coordinate when using Section 2. The two
collapsed slices give 0 and 1, and there are no collapsed parents
on the level. As in K111, on the level the two chords AX and BX cannot
both belong to D_d, since W_d is congruent modulo one to the difference
of their w_d values. This excludes the midpoint of BC. At X=B,
W_d=w_d(A,B), forcing L>d. Sections 2–3 give a **single connected
pair sweep** P_d with these restrictions on both marks. It reaches
L>d and reaches mark distance e. Compactness gives a positive minimum
L on each P_d, potentially depending on d.

## 5. The cost of losing all separated pairs

Take d_n increasing to M, with any such partitions and pair sweeps.
Either some subsequence has pairs with **both L and |X−Y| bounded
below by the same positive constant**, or the maximum of
min(L,|X−Y|) on the sweeps tends to zero. We analyze the latter case.

For each j≥3 trim a late P_d to a connected compact crossing of
1/j ≤ r ≤ 1−1/j. At fixed j the mark separation on this strip has
a positive minimum by injectivity of γ. Choose increasing indices so
the entire trimmed crossing has L<1/j. The parents are still genuine.
Take a Hausdorff limit R of these crossings, and along that subsequence
limits D⁰,D¹ of the two compact partition pieces. Thus R is connected,
meets both end offsets, and every parent has A=B=C and one fixed u
in {0,1}.

**Two genuine limiting tests.** On R, both AX and AY belong to D_M
in physical coordinates. In fact if X≠A, the ordered AX chord belongs
to D⁰ ∩ D¹. Otherwise the limiting distance denominator there is
positive. Distances to the two pieces converge uniformly to distances
to their limits. The AX and BX band points along approximants converge
to the same interior point, so both w values tend to the same number
and their offsets do too. This would give W_d → u ∈ {0,1}. The same
reasoning applies to Y. Coincidences with A are already admissible.
The compactness and closed equations of D_M ensure genuine contacts
at every noncollapsed limit chord.

**A new minimum family.** Let H be the union of the physical AX and
AY images of R, with A varying. It is compact connected. The leg
phase on H has no absolute lift by Section 3, using α(A) as reference.
Assign the unique third vertex as above. If both right-angle roles
occur, the leg lifts on their two closed pieces, if available with
zero on collapse, would glue after sign correction. Thus one role
alone retains a relative obstruction. To extract a sweep, take all band
representatives of H. Some component spans the ends, since a clopen
separator would produce a lift by subtracting 1 from the offset on
the upper piece, descending through equality. Trim this component
to connected crossings of [ε,1−ε]. On each the right-angle role
is fixed. Their Hausdorff limit along one role still spans. Its
maximum length is exactly M by minimality. All its first endpoints
are confined to the connected projection I of the collapsed A's
of R. In particular this argument preserves the specified first
endpoint even if the right angle switches to the other endpoint.

**The projection cannot shrink to a point.** If I={a}, every X∈Γ
occurs as one of the marks by Section 3. At a point farthest from a
the second candidate X+J(X−a) multiplies the radius by √2, hence
only a+J(X−a) is possible. Repeat at the same maximum radius to
get the four vertices of a square. See [AnchorRotation](../SquarePeg/AnchorRotation.lean)
and [square_of_fixed_pair](../SquarePeg/MarkSweep.lean).
Indeed the diameters of such I have a uniform positive lower bound
on the fixed square-free curve. Otherwise take a further Hausdorff
limit of the R's with diameters tending to zero, keeping the same J
on a subsequence. The closed admissibility tests and both offsets
survive, giving the singleton contradiction.

**Actual small triangles along an arc.** The set I is a nontrivial
closed arc or the whole curve. It is approached by the first endpoint
images of the connected trimmed families with 0<L<1/j. The other
two images have the same limit. On a proper arc I, every compact
subarc of its relative interior is covered by each of the three
images for all sufficiently large j. Cut the parameter circle outside
I and use connectedness and convergence of the image intervals. If
I is the whole curve, each image is either the circle or omits one
open interval of vanishing length. Pass to a subsequence and choose
a common open arc avoiding the at most three limiting gap locations.
On a further subsequence the local order of A,B,C is fixed, by
connectedness. Indeed injectivity and uniform smallness give one
unique parameter gap larger than half a turn, whose label is locally
constant, and the vertices never coincide on a trimmed family. At each point of this open arc, arbitrarily small triangles
occur with that point first in local order and also with it last.
Thus on **each** side of the point there are arbitrarily short pairs
of secants from it making angle at least π/4, or π/2 on the side where
it is the right angle. This conclusion uses the actual connected
approximating families, beyond mere connectedness of a limit set.

## 6. Choosing the first projection as small as possible

The argument also applies with the right angle at B, namely
C=B+J(B−A). The chord AB is again in D_d when L≤d, which is all
the B-return argument needs. Use the same two tests and omit the
midpoint conclusion for this role.

Among all spanning leg families at bound M with either fixed role
and either fixed quarter turn, minimize the parameter length of a
closed arc containing the first projection. This minimum exists by
compactness of the hyperspace of continua in the closed band and
compactness of the arcs, allowing a point and the whole circle.
The spanning condition and each fixed contact equation are closed.
In the escape case, I of Section 5 lies inside the chosen arc and
supports a new spanning family as first projection constraint.
Minimality forces I to be the whole chosen arc. Thus one collapsed
end of the original minimizing sweep projects over this entire arc.

There is an explicit physical bound when the new family has right
angle at its **second** endpoint. Every V outside I must occur as
second endpoint. Otherwise both endpoints avoid V, so cutting the
circle at V gives a real lift of their ratio, by subtraction, zero
on equality. This contradicts spanning. For V in I one can use
the trivial pair U=V. Consequently

    (1+J) Γ ⊆ Γ + J I,      diam I ≥ (√2−1) diam Γ.

Indeed the tested point is (1+J)V−JU. The diameter inequality
follows by taking differences. For the first role the analogous
inclusion is J Γ ⊆ Γ + (J−1) I. It gives the weaker estimate
|width_Γ(v)−width_Γ(Jv)| ≤ √2 diam I for unit v by projecting,
then interchanging the two orthogonal directions.

## 7. Remaining implication

The first alternative of Section 5 supplies separated marks at
protected parent scale. They can coincide with known vertices and
neither need be Q=B+J(B−A). The second alternative forces a large
arc of shrinking triangles along with another minimum family, with
no strict reduction of M. We have neither excluded these passages on
arbitrary Jordan arcs nor promoted the mark equation to a fourth
square contact. No graph assumption, uniform radial variation,
local flatness, or comparison of the shrinking scales was used.

[K111]: https://github.com/Ccampbellwitt/SquarePeg/blob/a18dcdd7daac3b03a16f00db486c3096292d3cc6/research/2026-12-15-c4-paired-angular-transfer.md
[minimum]: 2026-12-14-c4-minimal-essential-triple-scale.md
