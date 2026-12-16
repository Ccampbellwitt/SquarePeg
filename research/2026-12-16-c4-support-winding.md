# The two orders of a side on one support gap

Let Γ be the image of a continuous injection γ of the circle into
the plane. Suppose Γ has no nondegenerate inscribed square. Write ρ
for signed distance, positive in the bounded domain Ω. For distinct
points X,Y on Γ consider the signed side test

    S(X,Y) = (ρ(X+i(Y−X)), ρ(Y+i(Y−X))).

It never vanishes. A zero would complete the side XY to a square.
We use the winding of S with X=γ(z), Y=γ(−z), as z traverses the
parameter circle. It is odd by [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340)
and the [global argument from #225](2026-12-15-c4-shared-vertices.md#global-follow-up--four-roles-near-one-point-paper-proof-outside-lean).
The half-turn section is a generator of the cylinder of distinct
ordered pairs. Simultaneously negating both signs preserves the
winding. **The odd winding theorem is an external input.**

## What is proved in Lean

There is a supporting line through a fixed Q and a closed subarc J
between successive contacts with the opposite parallel support.
The open arc misses that opposite line. The entire closed arc
has strictly positive distance from the supporting line at Q.

On the arc consider both paths S(Q,C) and S(C,Q). Neither endpoint
value lies in the closed first quadrant. Lift the argument along
each path and subtract at either end the canonical argument with
cut on the positive real axis. The change of this difference,
divided by 2π, is an integer. Its parity is independent of the
lift. **Exactly one path has odd parity.** That path crosses both
positive axes and every ray between them on the open arc.

Both axis hits are actual right isosceles triangles with a fourth
corner strictly inside. They share Q and the same choice of
rotation. Depending on the hit, Q is a right vertex or an acute
one. The two moving marks can differ. Their side lengths have a
common positive lower bound. In fact the minimum of the projected
depth over the closed gap is positive.

The [formal theorem](../SquarePeg/PairedSweep.lean) is
`Defining.paired_contacts`, together with
[`Gap.positive`](../SquarePeg/SupportDepth.lean).
The hypotheses on ρ in Lean are just continuity, zero set Γ and
compactness of {ρ≥0}. The extra hypothesis `OddDegree` records
odd winding by the half-angle increment on a real lift. For the
weaker conclusion of both inside contacts on a single gap,
[`Defining.support_contacts`](../SquarePeg/SupportContacts.lean)
only needs absence of a continuous real lift on the half-turn.
In that version the change may be even and nonzero.

## Compact support fibers and the paired change

Write F for the unit phase of S in parameter coordinates. Choose
a unit vector n. Allow q,c distinct when the chord γ(c)−γ(q) has
nonnegative projection on n. A pivot has q minimizing and c
maximizing this projection of γ. The width is positive in every
direction, since a circle cannot embed in a line. Pivots form
a compact set above the circle of normals.

On all allowed triples p=(n,q,c) at once, there is a continuous
real function b with

    exp(i b(p)) = U(n)/F(q,c),

where U(n) is F(n,−n) or F(1/n,−1/n), with one choice throughout.
Here the unit circles of parameters and directions have been
identified. To see this, first use the
[directed chord theorem](../SquarePeg/DirectedChordDegree.lean).
The chord direction differs from q or its inverse by a real
argument. Its angle relative to n is in [−π/2,π/2]. Hence q can
be deformed continuously to n or its inverse while varying the
open parameter gap linearly toward π. This homotopy stays in the
ordered-pair cylinder. Lifting the quotient of the end and initial
phases gives b. See [NormalPhase](../SquarePeg/NormalPhase.lean).

At a pivot the two tested corners are translates of the base
endpoints by the same vector. If both ρ values were nonnegative,
their projections would both be on the corresponding supports.
A strictly positive value is impossible there by openness. Two
zeros are excluded by square avoidance. In particular the cut
argument A is continuous at every pivot phase.

On the pivot set put L(p)=b(p)+A(F(q,c)). This lifts U(n).
If L were constant on each fiber it would descend to the circle,
by the compact quotient property of the projection. This already
gives a contradiction for nonzero winding. For the stronger
argument write p*=(−n,c,q), and consider

    w(p) = exp(i (L(p)−L(p*))/2).

If w descended to v(n), then v(n)²=U(n)/U(−n) and
v(−n)=1/v(n). Write u(t) for a real argument of U(exp(it)).
The continuous function

    v(exp(it)) exp(i (u(t+π)−u(t))/2)

has square one and must be constant. Yet multiplying its values
at t and t+π gives −1 by odd winding. This proves the required
obstruction, including the inverse parametrization. See
[SupportOdd](../SquarePeg/SupportOdd.lean) and
[OppositePivots](../SquarePeg/OppositePivots.lean).

The pivot fiber is a product of the two support sets. If w takes
different values at two pivots with the same normal, change first
one contact and then the other. One change already gives different
values. Move that one contact along the
[arc avoiding the fixed one](../SquarePeg/SupportMotion.lean).
All triples remain allowed. On the closed subset of support
contacts the two values of w have closed preimages. Take the last
occurrence of the initial value and the first subsequent occurrence
of the other. This isolates one complementary gap without assuming
finitely many support contacts. The two lift changes there differ
by an odd multiple of 2π. Each is an integral multiple of 2π, so
one is odd and the other even. Moving the cut through the closed
first quadrant preserves both endpoint corrections. Avoiding any
one of these rays on the whole gap would make the corresponding
correction constant on the interval. This proves the hits.
The [nonzero version](../SquarePeg/SupportSweep.lean) uses the
[discrete fibers of a real lift](../SquarePeg/SupportCut.lean).

## Why the moving arc stays away from the fixed support

For clarity let q be fixed at the minimum and c move between
maximizers u,v. Let D(a,b) be the open parameter gap in radians.
On distinct ordered parameters with projection of a no greater
than that of b, the direction adjustment above gives a continuous
real T(a,b) such that a exp(i T(a,b)) is the same fixed unit
direction. For fixed minimizing a, T is constant as b ranges
over the punctured circle. For fixed maximizing b, T−D is constant
as a ranges over the punctured circle.

If the moving arc met a second minimum q′, these row and column
identities would give

    D(q,u)−D(q′,u) = D(q,v)−D(q′,v).

But q′ is strictly between u and v on the arc avoiding q.
The two differences then differ by a whole turn. The same proof
applies upon reversing the normal and exchanging the endpoints.
This is the strict projection lemma
[SupportDepth](../SquarePeg/SupportDepth.lean). It uses neither
transversality nor a bound on the number of returns.

## One acute mark outside the gap

**Paper consequence.** Write Z=C−Q and

    B=Q+σiZ,     M=C+σiZ,     Φσ(C)=(ρ(B),ρ(M)),     σ=±1.

The first order is Φ₊ and the reverse order is Φ₋ with coordinates
exchanged. Count intersections modulo two with the open positive
vertical ray. Switching the ray to the positive horizontal one
does not change parity, by endpoint exclusion. Thus the sum for
Φ₊ and Φ₋ is odd. In this paragraph Q is the right vertex and
the acute marks are B,C.

Contacts with **both** acute marks in the gap contribute twice.
To check this for an arbitrary Jordan curve use the additional
parameter of B. The two real equations are the complex equation

    γ(b)−Q = σi(γ(c)−Q)

restricted to ρ(M)>0. The zeros in the closed gap square are
compactly isolated in the open gap square. The threshold ρ(M)=0
would give a square, and an endpoint at either mark is impossible
by applying the support exclusion with that mark first. The same
compactness separates these zeros from those with B off the arc.
Interchanging b,c and negating σ preserves the condition on M
and the mod-two degree of the equations. Indeed the residuals
differ by an invertible real rotation after the exchange.

For the projection back to a scalar count choose a Schoenflies
collar of a proper open arc containing the closed gap and use a
real longitudinal coordinate. The relevant B marks are a compact
subset of the open gap, so one chart suffices. Intersection with
the diagonal of the two plane points has the same local mod-two
degree in this chart. Eliminate the parameter b with the
longitudinal coordinate. The transverse coordinate vanishes exactly
on Γ and has the sign of ρ up to a fixed sign. It therefore gives
the same scalar crossing parity on an isolating neighborhood of
the selected c values. No discrete or transverse contact set is
required.

It follows that for at least one σ there is odd mod-two degree
with C on the gap, B **off the closed gap**, and M strictly inside.
The parity of this restricted count for a specified σ need not
equal its unrestricted parity. No identification with the cyclic
symmetric kite count of [the earlier selection](2026-12-16-c4-support-kites.md#8-opposite-support-motions-and-a-right-triangle-crossing-a-pocket)
is assumed.

## Filling the pocket

**Paper consequence for the unrestricted odd orientation.** The
moving arc and the segment joining its ends bound an exterior
pocket, by the [convex hull order argument](2026-12-16-c4-support-kites.md#one-gap-in-the-support-contacts-and-one-compact-family-of-kites).
Here Q need only be on the opposite support. In the closed disk
bounded by the convex hull, disjoint subarcs cannot join alternating
boundary points. This follows by approximating them by disjoint
crosscuts with the same endpoints. Applied to the two ends and
Q it excludes any further point of Γ in the open segment.
The complementary open arc lies outside the pocket since it
contains Q. The interior can be joined to the exterior across
the segment, avoiding Γ.

Evaluate Φσ with C now varying over the closed pocket. At an
open segment zero we have three genuine contacts and C on that
segment. Otherwise the segment misses zero and also the positive
vertical ray by the same projection argument. Closing the odd
arc along the segment gives odd winding, hence a zero in the
open pocket. In either case Q,B,M are genuine and C is strictly
exterior. There is no collapse since the entire pocket stays
strictly away from the support at Q.

For the exact projection restriction put the origin at Q, with
Γ in −W≤Re z≤0 and C=−W+h+iY. If both entries of Φσ are
nonnegative, projection of B and M gives

    0 ≤ σY ≤ h.

At an open segment zero h=0 forces Y=0, and both additional
points lie on their respective supporting lines. An interior
pocket zero need not have this property.

## Remaining implication

The inside tests and the pocket zero do not have the same three
genuine vertices. In particular the latter allows C to move off
Γ. A proof still needs a protected side change on one genuine
triple family or an equal perpendicular pair with common midpoint.
C4 and ROOT remain open.
