# Nested shape tests and square existence at rough graph tips

**Proof status.** Sections 1–6 describe Lean theorems. The worked
example and the double spiral in §7 are paper arguments. The
unrestricted Square Peg conjecture remains open. See the
[chart and index construction](c4-lean-continuation.md) for the
starting point, independent of any smooth approximation.

## 1. A square theorem with radial height hypotheses

Let Γ be a continuous injection of the circle into the plane. At each
point allow a weakly monotone local projection or any of the
[earlier local alternatives](../SquarePeg/RoughTipSquare.lean).
There is now a further option. In orthogonal coordinates with a common
scale, centered at the point, suppose the two arms are continuous
graphs

    y = u(x) > 0,      y = −v(x) < 0       for x > 0,
    u(0) = v(0) = 0.

The outward abscissa must be strictly increasing on each closed arm.
Either order of traversal works. Write L for a positive lower bound on
a ratio u(x)/x or v(x)/x, valid throughout some punctured neighborhood
of zero. Any **one** of the following conditions suffices at this point.

* One arm has L > 2/11.
* Both arms have L > (5√5 − 11)/2, approximately 0.09017.
* One arm has bounds L ≤ height/x ≤ H with H < L(1+H).

For the last condition height denotes u or v, always positive. The
formal statement uses L,H ≤ 1. For a ratio above 1 the first test
applies after decreasing the lower bound. The third test includes any
arm whose ratio tends to a positive finite number. Indeed for a limit
in (0,1), nearby upper and lower bounds satisfy the strict inequality
by continuity. The remaining positive limits satisfy the first test.

**Conclusion.** The image of Γ contains a square of positive side.
The entry point is
[`SectorSquare.square_circle`](../SquarePeg/SectorSquare.lean).
The conditions are local and can be mixed around Γ. There is no
requirement bounding the slopes of secants between two nonzero
abscissae. Repetitions of pairs of heights are allowed. These constants
are sufficient thresholds. Optimality has not been established.

**Example on paper.** Use u(x) = v(x) = x(1/2 + (3/10) sin(1/x²))
on (0,1], extend at zero and join the outer ends by a vertical
segment. The ratio is at least 1/5. The two outer corners have local
monotone projections by their one-sided tangents. At zero no linear
projection is monotone through the point. A nonzero coefficient of
height makes the derivative change sign on the upper graph arbitrarily
close to zero, and the abscissa reverses there.

Even the earlier repeated-height condition in these coordinates fails.
Take x tending to zero with u(x) = 3x/4. In [2.9x,3.1x] the sine
attains both extrema for every sufficiently small x. An intermediate
abscissa z thus has u(z) = 3x/4. The two vertical chords have the same
end heights with separation greater than 1.5x, their length.

## 2. Simultaneous requests

Assume for contradiction there is no square. Choose the positive chart
on the exact image, write A,B,D,C for the vertices in curve order and
a < b < d < c < a+1 for a parameter lift. Put

    B+C = A+D,     p = |AB|,     b′ = |BD|,
    Z = (b′²−p², α−1/4).

Here α is the real, unwrapped turn at B in turns. We work on the
zero-label set of the [preceding guide](c4-lean-continuation.md),
so the four lifted turns alternate between α and 1/2−α. The
[corner test](../SquarePeg/CornerShape.lean) is exactly Z on this set.
The vector is nonzero by square exclusion.

Let d(s) be the unit direction tracing the left semicircle from −i at
0 through −1 at 1/2 to i at 1. Every match Z = |Z|d(s) has b′ ≤ p.
Call a family **forcing on [m,M]** if every two continuous functions
f,g from the ambient space of quadruples to [0,1] have a simultaneous
match somewhere in the family,

    Z = |Z| d(f(A,B,D,C)),      p = m + (M−m) g(A,B,D,C).

The requests can inspect the whole configuration. The single matching
configuration can change when the functions change. See
[LongSweep](../SquarePeg/LongSweep.lean) and
[ForceComponent](../SquarePeg/ForceComponent.lean).

Fix an arbitrarily small bound η on parameter span. For the spacing
β = (b−a)+(c−d) small, p is uniformly small. Therefore b′ is small
at every semicircle hit. By compactness and injectivity, d−b must
be near 0 or near 1. In the first case we have a short arc, and in
the second we have one after rotating the labels twice. This keeps
Z and p fixed. The two cases are disjoint closed pieces of the compact
set over a closed interval of small **positive** spacings. A continuous
interpolation on the ambient space equals the correct relabeling on
each piece. Apply the index crossing to the angle request after this
map. Choose the larger spacing first, giving a positive uniform side
floor M there. For any 0 < m < M choose the smaller spacing so that
every p there is below m. On the connected crossing, p minus the
requested size has opposite signs at the two ends. This proves
[`SweepForcing.short`](../SquarePeg/SweepForcing.lean).

Take a minimal compact forcing subset by the finite intersection
property on decreasing chains. If it split into two closed pieces,
choose failing requests on each piece and interpolate between them.
The resulting failure on the whole set is impossible. Hence the
subset is connected. [DemandLevels](../SquarePeg/DemandLevels.lean)
also proves the following restrictions.

* Shrinking the range of the size request to a closed subinterval
  with the same upper end retains forcing.
* Fix any continuous angle request. Some compact connected subset
  satisfying it meets both size faces.
* Let a continuous real test on the family be nonpositive at p = m
  and nonnegative at p = M. Its zero set contains a compact connected
  subset meeting every angle request. For each angle use the preceding
  crossing, then minimize again on the resulting zero set. In
  particular this works at each prescribed p in [m,M].

## 3. A single site and nested families

[SkippedTurn](../SquarePeg/SkippedTurn.lean) controls the real turn
from AB to BC. The inequality AB·BC ≤ 0 puts this turn outside the
open interval (−1/4,1/4). Its sign is fixed on a connected family.
For sufficiently short arcs the positive case prevents B from being
a chosen interior disk contact. The negative case prevents a chosen
exterior disk contact. The second assertion uses the lower bound in
[ExteriorTurn](../SquarePeg/ExteriorTurn.lean), dual to the interior
upper bound. [InteriorContacts](../SquarePeg/InteriorContacts.lean)
gives both dense sets. Two pairs of endpoints around a parameter
therefore trap the entire family once its second vertex enters the
smaller interval. See [SweepPatch](../SquarePeg/SweepPatch.lean).

If every point had a failing neighborhood, select finitely many
trapping intervals covering one period. Choose a common shortness
bound and then M. Choose the smallest of the finitely many failing
lower cutoffs at M. A forcing family there lies in a single patch
and still works on its allegedly failing band. This contradiction
proves [`LocalizedSweep.site`](../SquarePeg/LocalizedSweep.lean).
One parameter t works in **every** neighborhood, with M allowed
to depend on the neighborhood.

For r < 1/4 consider all allowed configurations in the closed patch
[t−r,t+r] with m ≤ p ≤ M. This set K(m) is compact for m > 0.
With weak order the first and last edges cannot collapse, since
p ≥ m. Coincident middle vertices would force A = C by the
parallelogram identity, contradicting injectivity. This proves
[PatchCompact](../SquarePeg/PatchCompact.lean).

We can choose a **common upper configuration** at p = M, satisfying
any one prescribed angle request, whose components in all K(m) are
forcing. For a fixed m, points whose component is forcing form a
closed set. A failing test misses that component in a closed witness
set. Compactness and the equality of components with quasicomponents
provide a clopen neighborhood of the component missing the witness
set, so the failure persists nearby. For finitely many cutoffs, start
with the smallest. Successively restrict to the higher bands and
extract connected forcing subsets inside the preceding ones. Pick
an upper-face hit of the angle request in the last subset. It works
at every cutoff in the finite list. Compactness of the upper face
finishes the argument. See [CompactAnchor](../SquarePeg/CompactAnchor.lean).

The components at the chosen point grow as m decreases. Their union
is connected, consists entirely of distinct-vertex configurations
and approaches side zero. The common member can be a rectangle.
[`NestedSweep.nested_rect` and `union`](../SquarePeg/NestedSweep.lean)
make the quantifiers explicit. Neither a parametrized path nor a
nondegenerate limit at side zero follows.

## 4. Shape and location restrictions

For each fixed sufficiently small p there is a connected direction
sweep at that exact size in the patch. The middle request gives an
ordered rectangle with four real quarter turns and a strictly shorter
second side. The endpoint requests give two rhombi, with real turns
below and above 1/4 respectively. If the lower turn is outside
(0,1/4), the family hits α = 0. If the upper turn is outside
(1/4,1/2), the family hits α = 1/2. These are flat configurations
BD = k AB or BD = −k AB with 0 < k < 1. See
[SweepExits](../SquarePeg/SweepExits.lean).

This is a different conclusion from
[PrincipalSweep](../SquarePeg/PrincipalSweep.lean), which forces
both principal rhombi globally at a fixed length but can lose the
longer-side bound on the intervening set. One cannot simply turn
a transverse ray towards an omitted point and assert the desired
branch. A new match can occur near a flat before it reaches the
equal-length locus.

At a point with strict local projections everywhere else in its
closed patch, [RadiusSweep](../SquarePeg/RadiusSweep.lean) gives
a sweep at each sufficiently small prescribed maximum distance of
the four vertices from the point. Indeed on a vanishing size face
all four vertices collapse together. A different limit parameter
would have a strictly projected neighborhood, contrary to AB+DC = 0.
At size M the maximum distance is at least M/2.

When every parallelogram in the closed patch straddles t, the two
positive parameter gaps t−a and c−t shrink uniformly at the small
end. This follows from |AC| = |BD| ≤ p and the injectivity bound.
At p = M both have positive minima. Cutting by either gap gives
a complete direction sweep with A prescribed, or another sweep
with C prescribed, for every sufficiently close choice. Two graph
arms with separate strict projections suffice for straddling.

For first and last parameter walls u < t < v, put X = u−a,
Y = c−v. Given a continuous test F positive at X = 0 and negative
at Y = 0, cut instead by

    max(min(X,Y), min(X,−F), min(Y,F)).

It has the required signs at the two size faces. At a zero,
F = 0 and XY < 0. A connected direction sweep therefore lies on
the same side of each wall throughout. This is
[`SweepWalls.mixed`](../SquarePeg/SweepWalls.lean).
For the earlier rectangle-only statement it suffices to check signs
on rectangles. [LocalWall](../SquarePeg/LocalWall.lean) and
[LocalRepeats](../SquarePeg/LocalRepeats.lean) then give an actual
long rectangle with horizontal long sides in the specified window
for every sufficiently close pair of strict prefix height records.
Heights may repeat elsewhere.

## 5. A shifted chord on each prescribed outer vertex

Use the two graphs of §1. In this section a,b,d,c denote **abscissae**
in the chosen rotated and scaled coordinates, not curve parameters.
First consider the upper arm incoming. The endpoints A,C are on
opposite arms. Write the ordinate of a vertex P as Y(P) and set

    AB = (−p,−m),       BD = (q,−h),
    p = a−b = c−d,      q = c−a = d−b,
    m = Y(A)−Y(B) = Y(C)−Y(D),      h = u(a)+v(c).

Here p and m are components of an edge. The old size variable is
|AB| and we no longer need its cutoff symbol. At least one of AB,DC
is on one closed arm, so p > 0. Also h > 0. In the other traversal
order the same horizontal identity holds, but the second side goes
up. The positive quarter-turn rectangle then cannot occur. This is
the [orientation check](../SquarePeg/SectorSquare.lean).

On a connected sweep containing the principal rectangle the real
turn α lies in (−1/4,3/4). At either boundary BD would be a positive
multiple of −i AB and point up. At equal lengths,

    2(p+h)(mh−pq) = (m−q)((p+h)²+(m+q)²).

The dot product mh−pq has opposite signs at the two exits, by the
real turn interval. Thus q−m changes sign even if one of the exits
is clockwise. See [ProjectedAngles](../SquarePeg/ProjectedAngles.lean).
For each sufficiently close A, and separately for each sufficiently
close C, [SectorTip](../SquarePeg/SectorTip.lean) gives an actual match

    q = m,      h < p.

Indeed h ≤ p follows from the length bound and equality would give
a square. In particular u(a) < a and v(c) < c for all sufficiently
small abscissae.

## 6. Eliminating the inner vertices

Write U,V for upper bounds in [0,1] on u(x)/x and v(x)/x near zero.
These exist by §5. Suppose v(x) ≥ Lx nearby with 0 ≤ L ≤ 1.
Shrink the entire parameter patch to satisfy all three bounds.
At a shifted match put F = u(a). Then

    F−Ub ≤ m,       F+L(a+m) ≤ a−b,       m+L(a+m) ≤ V(b+m).

The first uses Y(B) ≤ Ub, the second uses h < p, and the third
uses −Y(D) ≤ Vd. They hold with either arm assignment of B,D.
The small patch controls c,d even when one exceeds a. This avoids
a separate argument to exclude three vertices on one arm.

Put B₀ = 1−V+L, C₀ = V+B₀U. Eliminating b,m gives

    (B₀ F/a + L)(1−LU) ≤ C₀(1−L−(1+L)F/a).

Let U₀,V₀ be the infima over all valid local upper bounds. For
each z < U₀ we can prescribe a with F/a > z, however small the
patch. Substitution of z preserves the inequality by monotonicity.
Pass by continuity to z = U₀ and then to U = U₀, V = V₀. Suppress
the subscripts. We get

    L(1+U+V+U²) ≤ V(1−U+U²) − U².

The symmetric inequality also holds for a lower bound on u(x)/x.
See [SectorBounds](../SquarePeg/SectorBounds.lean) and
[SectorLimit](../SquarePeg/SectorLimit.lean).

To see the first constant take zero for that other lower bound.
Then D = 1−V+V² > 0 and DU ≥ V². The inequality for L > 2/11
would imply R(U) > 0, where

    R(U) = (9V−2) − (11V+2)U − (13−11V)U².

But R is decreasing for U ≥ 0 and
D²R(V²/D) = (V−2)(3V−1)²(V²+1) ≤ 0.

For a common lower bound assume U ≥ V by symmetry. At
J = (5√5−11)/2 the right side minus the left increases with V.
At V = U it is nonpositive by the identity

    J(1+U)² − U(1−U)² = (U−(√5−2))² ((1+√5)/2−U).

Finally the inequality implies L(1+V) ≤ V. This gives L(1+H) ≤ H
for every upper bound H ≥ V and rules out the last interval in §1.
See [SectorAlgebra](../SquarePeg/SectorAlgebra.lean) and
[SectorTests](../SquarePeg/SectorTests.lean). The earlier local
square hypotheses already exclude stationary collapse in their
own patches. Together these facts prove §1.

## 7. What remains

The [double spiral](c4-double-spiral.md) supplies an explicit
square-free **arc** with the rectangle collapse from pass 61.
Its points alone do not form a Jordan curve. It tests the weaker
rectangle condition, and has a geometric obstruction to the full
direction sweep. The example and the analysis of its acute side
are paper arguments.

For general arcs the obstruction to a common midpoint and equal
perpendicular diagonals is still unresolved. Even at two graph
arms the radial inequalities allow both ratios to tend to zero.
A proof cannot assume a uniform positive size as the patch shrinks.

The [height peak tests](c4-height-peaks.md) use connected shifted matches
to treat some tips with both ratios tending to zero.
