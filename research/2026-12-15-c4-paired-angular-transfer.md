# C4-G · Angular transfer using two chords with a common endpoint

December 15, 2026. This continues [K97–K104](2026-12-15-c4-marked-kite-constraints.md).
The main result below is a dichotomy on an actual connected triangle family.
It needs neither the elegant marking nor the parity count of approximating squares.
The topology is in [AngularTransfer.lean](../SquarePeg/AngularTransfer.lean).
The Jordan application, geometric formulas and scope checks are paper proofs.
C4 and ROOT remain open.

## K105. Transfer the relative obstruction on a closed overlap

Let T be a connected metric space, I the unit interval and Z its two endpoints.
Suppose a continuous circle map H on T × I equals 1 on T × Z and has
nonzero winding on the interval over a, relative to its endpoints.
Let two closed sets E,D cover the product. Suppose E contains the a-slice
and D the b-slice, and both contain the fixed rows T × Z.

The restriction to E ∩ D has no continuous real argument vanishing on
the fixed rows. Indeed, extend a putative argument to a real function g
on the product by Tietze. Use H on E and exp(ig) on D. They agree on the
overlap. The winding of this new phase is locally constant as the base
point varies, since close interval slices have a continuous principal
argument for their quotient, zero at both endpoints. The a-slice has the
original nonzero winding, while the b-slice has the normalized lift g.
Connectedness gives a contradiction. There is no path selection in T.

For a real function W with W(a,h) ≤ c ≤ W(b,h) for all h, use the two
closed sublevels W ≤ c and W ≥ c, adjoining the fixed rows to both.
One may delete the auxiliary fixed rows away from W=c. More generally,
if the phase is 1 outside an open set U disjoint from the prescribed zero
locus, a lift on any closed P containing U, zero on P outside U, extends
by zero outside U. At the frontier of U these lifts agree. This is why
the conclusion keeps the specified integer branch at the boundary.
The Lean statements are `transfer_on_overlap`, `transfer_on_level`,
`localize_support`, `on_level` and `supported_rays`.

In particular, for compact T the level W=c contains a compact connected
subset meeting h=0 and h=1. Apply the preceding argument to exp(2πih).
If no component of the level joined these two closed sets, a clopen
partition would separate them. Subtract 2π on the part containing h=1
from the lift 2πh, giving a normalized lift on the level, a contradiction.
This is `level_crossing`.

## K106. A test for strictly smaller triangles

Let γ be an injective continuous parametrization of a fixed Jordan
curve Γ in the complex plane. The ordered chord band retains the
initial parameter and the forward offset in [0,1], with the two circles
at offsets 0 and 1 kept distinct. This is homeomorphic to the midpoint
longitude model in [ExchangeChord](../SquarePeg/ExchangeChord.lean).

Use a compact connected family T of right-isosceles triangles with
boundary order A,B,C. Write

    B=A+v,   C=A+Jv,   J=+i or −i fixed,   L=|v|,   M=max L>0.

Retain the initial parameter and three forward gaps (u,k,1−u−k)
of A→B, B→C, C→A including their limits. Assume u takes both 0 and 1.
The collapsed gap vectors are exactly among the three vertices of the
gap simplex, by injectivity and the triangle equations. In particular the
u=0 end may include a hypotenuse collapse with k=1. If another leg
spans instead, reverse the parametrization and interchange the leg labels
as needed. In a family given without fixed handedness, the two signs
are separated off collapse. One may work on a fixed-sign spanning
family, or first take connected crossings of the bands
ε ≤ u ≤ 1−ε and pass to a constant-sign Hausdorff subsequence. Such
crossings follow by clopen separation of the two level sets in the band,
adjoining the lower and upper parts to the respective sides.

For the unrestricted relative minimum, one can also start from a compact
physical triple family with a leg phase essential relative to total
collapse. Off collapse use its forward leg offset u in (0,1). In every
closed band ε ≤ u ≤ 1−ε, some component must join the two boundary
levels. Otherwise a clopen partition separating them permits the lifts
u and u−1 in turns on the two pieces, agreeing with the corresponding
lifts outside the band and tending to zero at collapse. On each joining
component both handedness and cyclic order are constant. Pass to a
subsequence with the same choices and take a Hausdorff limit in the
compact ordered gap model. Reversing the boundary orientation if needed
makes A,B,C cyclic and preserves spanning of the chosen leg. This gives
the required T without increasing the maximum leg.

Fix M/√2 ≤ d < M. In the band form the closed set P of directed chords
(Y,X) with

    |Y−X| ≤ d,      X−J(Y−X) ∈ Γ.

P includes both end circles. If a component of P meets both ends,
the continuous third vertex X−J(Y−X) gives a genuine smaller
right-isosceles family with maximum leg ≤ d and spanning Y→X offset.
At collapse keep that offset. On the physical image the leg phase
α(X)/α(Y), with α the circle coordinate on Γ, cannot have a real lift
zero at equality. Its pullback would differ from 2π times the retained
offset by a constant multiple of 2π on the connected component, which
is impossible at the two ends. Thus this is genuine essential descent
in the [unrestricted minimum](2026-12-14-c4-minimal-essential-triple-scale.md)
with the scale expressed in legs. The smaller triangle may change labels.

Otherwise a clopen partition of P separates its two end circles. Extend
the 0/1 function of this partition continuously over the band, obtaining
w. This is `spanning_or_switch`. The choice of w is auxiliary and the
argument below works for every such extension.

## K107. A connected crossing that avoids every midpoint

For each parent and h in I mark X on the actual B-to-C boundary arc,
at fraction h of the parameter gap k. Define f and g as ordered chords

    f=(A,X) with forward offset u+hk,
    g=(B,X) with forward offset hk.
    W=w(f)−w(g).

Both projections are continuous on T × I, including all collapsed
fibers. If u=0, A=B and the offsets agree, so W=0 even if k=1 and X
is far away. If u=1, k=0 and the two offsets are 1 and 0, so W=1.
Thus W=1/2 contains a compact connected set crossing h=0 to h=1.
On the entire level, f and g cannot both belong to P because their
w-values there would be integers. This is the conclusion of
`paired_crossing`. Using the same function on both chords accounts
for the hypotenuse collapse without choosing a branch there.

Every parent on this compact level is genuine since collapse would
give W=0 or 1. Its minimum leg is positive. At X=(B+C)/2 one has

    X−J(A−X)=C,     X−J(B−X)=A,
    |A−X|=|B−X|=L/√2 ≤ d.

Both chords would belong to P. Consequently the **entire level** is
uniformly separated from the midpoint. In particular the earlier
conditional descent from a whole midpoint family is strengthened to a
choice of separating level that avoids even isolated midpoint hits.
The fixed exchange carrier K need not coincide with this level.

## K108. Preserve actual angular variation in a noncollinear region

On the crossing just found, use the coordinates X=A+xv+yJv. Let

    D=(y−x)/sqrt(x²+y²),     H=x+y−1.

X differs from A everywhere on this crossing by cyclic order, even
when h is 0 or 1. Hence D is continuous, with endpoint values −1
and +1. The equation H=0 means B,X,C are collinear. Joint vanishing
of H and D would be exactly the excluded midpoint.

By compactness choose 0<δ<1 and η>0 such that |D|≤δ implies |H|≥η.
There is a compact connected subset of this strip joining D=−δ to
D=δ. Otherwise separate the two level sets by a clopen partition
inside the closed strip. Adjoin D≤−δ to the lower part and D≥δ to
the upper part, disconnecting the original crossing. On the resulting
subset H has one strict sign. All four marks are distinct, and

    distance(X,line BC) = L |H|/√2

has a uniform positive lower bound. D takes every value in [−δ,δ].
Since |D|<1, x+y has a fixed nonzero sign. Thus these are actual
directions in a single sector about one of the two diagonal rays.
In particular, for the clamped function
r = max(0,min(1,(D+δ)/(2δ))), the phase exp(2πir) on this subset has
no lift zero on both faces. Any putative lift would differ from 2πr
by a constant multiple of 2π. The endpoint conditions would require
two different constants. This explicitly retains the relative turn.

The crossing on W=1/2 may be chosen with D itself in this argument.
On an individual parent arc the phase of the clamped D is homotopic
to exp(2πih) by straight interpolation of the real parameters fixing
both ends. The restriction to the level uses genuine parents only.
There is no need to assign a physical direction to a collapsed triangle.

If the inward intersection parity p₋ of the [marked diagonal
argument](2026-12-15-c4-marked-diagonal-arcs.md) is one on the genuine
parent family, the sector can be located on the **positive inward**
ray. The next section explains this refinement without imposing that
label on a global minimizer.

## K109. The inward sector and a separate exact-carrier application

Take a compact connected slab of genuine parents spanning u=ε and
u=1−ε. For ε sufficiently small, continuity and compactness give
W<1/2 and W>1/2 on those respective interval fibers. Write z=x+iy
in the parent frame, so the missing vertex is q=1+i. For eligible
four-mark contacts use the closed lens

    |z−1| ≤ 1,   |z−i| ≤ 1.

Here eligibility is the four-mark isotopy condition of the marked
diagonal paper. The arc contains no A and the square-free curve misses
q. The lens away from 0 lies in the open first quadrant, and B,C
are outside the lens. Thus on this compact slab the eligible closed
lens is closed, the eligible strict lens is open, and neither interval
endpoint is in it. These statements use local stability of eligibility
from that paper.

In reciprocal coordinates write 1/z=a−ib and set

    s=a−1/2,  t=b−1/2,  x₀=s−t,  y₀=min(s,t).

The lens is s,t≥0 and the missing square is s=t=0. On the eligible
lens use the phase exp(iπ(1+x₀/(|x₀|+y₀))) and elsewhere use 1.
It is continuous since the boundary values are 1. Its mod-two winding
on each arc equals p₋. Indeed the preimage of −1 is the eligible open
diagonal 0<z/(1+i)<1, with the quotient in this expression real.
Locally the sign coordinate x₀ is (x−y)/|z|². Eliminating the radial
variable in the diagonal test gives the same one-dimensional mod-two
degree, including for nonisolated roots by compact isolation and
excision. This step uses the paper degree input.

Apply K105 on W=1/2 and localize to the closed eligible lens with zero
lift on the two boundary faces. By the connected-ray criterion in
[OuterArc](../SquarePeg/OuterArc.lean), a single compact connected
subset reaches both s=0 and t=0 and all intervening rays. Indeed the
ratio (s−t)/min(s,t) ranges over all real values in the strict lens.
At s=t this gives a positive inward diagonal contact. Restricting as
in K108 gives a noncollinear angular sector either before or beyond
the midpoint. This argument allows the distinguished side to vary
between different families.

There is a second choice of cut when T has only leg collapses.
On that parent family f=(A,X) goes uniformly to the two opposite
ends, since k tends to zero at both ends. Let K be any exact exchange
carrier. Its complement separates the two band ends by
[ExchangeChord](../SquarePeg/ExchangeChord.lean). Take distance to K
with negative sign on the component containing the bottom, positive
on all other components, and zero on K. This is continuous because
the band is locally path connected and the distance tends to zero
at the boundary. Use this function of f in place of W with cut value
zero. The lens argument now gives one connected family of contacts
with AX in K throughout. The general paired cut and the exact-carrier
cut give separate families.

In physical lengths the lens identities are

    L²−|BX|² = 2s |AX|²,     L²−|XC|² = 2t |AX|²,
    |QX|² = 2(s²+t²) |AX|².

Thus the same connected family includes both types of three-equal-side
quadrilateral. At one end BX=L and XC<L, and at the other XC=L and BX<L.
When AX=e and M<√2 e the diagonal hits satisfy z=λ(1+i) with
λ=e/(√2 L)>1/2. At M≤e every lens point is strictly beyond BC:
|z|≥1 and x,y>0 give x+y>|z|. For larger M the exact carrier alone
need not exclude the midpoint.


## K110. A counterexample to a general scale comparison

A useful check on any attempt to set the two scales equal is the convex
pentagon with consecutive vertices

    (−2,−1), (0,−1), (3,0), (0,1), (−2,1).

Its exchange length e is 2. It contains the open unit disk about (−1,0)
and has vertical width 2, so the two bounds in the
[exchange argument](2026-12-15-c4-exchange-length.md) agree.
Its least maximum leg among connected triangle families spanning any two
gap faces is exactly 2√10/3. The following calculation includes both bounds.

**Lower bound.** At least one leg spans offsets zero and one. By the radial
bearing argument in [K103](2026-12-15-c4-marked-kite-constraints.md)
that leg must pass through p=(−1/3,0). By reflection or interchanging
the other vertices it suffices to study AB with C=A+i(B−A).
If |AB|<2√10/3, one endpoint lies in the open disk about p of squared
radius 10/9. On a sloping side the squared radius is 10(1+x²)/9 and
the left side is farther away. The endpoint therefore lies on a
horizontal side with −2/3<x<0. Its reflection through p lies on the
opposite horizontal side. The segment between them, apart from the
endpoints, lies inside the rectangle, and continuing past the
reflection leaves the strip. Thus that reflection is the other endpoint.

Write the horizontal coordinates of A,B as −1/3−r,−1/3+r with |r|<1/3.
If A is on the bottom, C has horizontal coordinate −7/3−r<−2.
If A is on the top, C=(5/3−r,1+2r) lies above the upper slope by
5/9+5r/3>0. Both cases contradict C belonging to the pentagon.

**Attainment.** Use B=A+v and C=A+iv. Concatenate the following paths.

| Parameter | A | v |
|---|---|---|
| q from 1 down to 0, u=2/(1+q) | (−2,1−u) | (u,−qu) |
| t from 0 to 1/3 | (−2+6t,−1) | (2,2t) |
| x from 0 to 3, u=2−x/3 for x≤3/5 and u=3(3−x)/4 afterwards | (x,−1+x/3) | (u,u/3) |

In the first stage B and C lie on the lower and upper flats.
In the second they lie on the lower slope and upper flat. In the third
A and B lie on the lower slope while C moves from the upper flat to
the upper slope at x=3/5. The formulas agree at the joins. Squaring
the lengths gives respectively 4(1+q²)/(1+q)², 4(1+t²), and 10u²/9.
The maximum is 40/9 in squared units. The positive determinant and
convexity give the specified cyclic order. At the tip the gaps limit
to (0,0,1). Reflecting across the horizontal axis and interchanging
B,C gives the other half, starting at the same triple
((−2,0),(−1,−1),(−1,1)) and ending at (1,0,0) in gap coordinates.
Their union is the required connected family.

In particular, connectedness and exact exchange alone cannot give
M≤e. This pentagon contains the square with corners (−2,±1),(0,±1).
The example makes no assertion about the stronger hypothesis of
square exclusion. The [symbolic tests](../tests/test_paired_angular_transfer.py)
check the three vertices against all five half-planes on every path
piece, the slope identity, the length bound, and attainment.

## K111. Use the full marked circle to retain its original winding

There is a stronger version of K107 on a minimum family. Let M be
the **global** minimum of the maximum leg over essential physical
triangle continua as in K106. Assume square exclusion and fix
M/√2 ≤ d < M. For a directed chord (Y,X) of length at most d, enlarge
the test set to include either of the two contacts

    X+J(X−Y) ∈ Γ     or     Y+J(X−Y) ∈ Γ.

At positive length both contacts together would form a square.
The enlarged set still admits a function w as in K106. Here is the
justification for allowing either right angle. On all ordered triples
of leg at most d, the leg phase has a real lift zero on collapse by
[the compact sublevel argument](2026-12-14-c4-minimal-essential-triple-scale.md),
§2, using leg units. On the first closed piece use that lift with X
the right angle and Y the initial endpoint. On the second use its
negative with Y the right angle and X the initial endpoint. They agree
at collapse and give a normalized lift of α(X)/α(Y) on the union.
A component spanning the cylinder ends would contradict this lift.
Clopen separation now applies to the enlarged set.

Write w(Y,X) using the forward offset r of the ordered chord. The
difference w(Y,X)−r descends to a continuous real function φ on Γ²
with φ(Y,Y)=0. Indeed the band is compact, the target is Hausdorff,
and the difference agrees on the identified end fibers. For an
independent mark X anywhere on Γ set

    W₀(Triangle,X) = u + φ(A,X) − φ(B,X).

At collapsed parents this is u, even when the mark is far away.
It equals W of K107 over the actual B-to-C arc, including its endpoints.
For arbitrary X, W₀ agrees with w(A,X)−w(B,X) modulo an integer.
Consequently W₀=1/2 excludes simultaneous membership in the enlarged
test set and still excludes X=(B+C)/2.

Use `on_level` with parameter space T, fiber Γ, empty fixed set and
phase α(X)/α(B). On every fiber this phase has degree one. On
W₀=1/2 it therefore has no absolute real lift. By
[essential_component](../SquarePeg/ContactPasting.lean) a single
compact connected component S carries this obstruction. The phases
relative to A and C have the same property on S, since they differ
from the B phase by exponentials of the real gaps u and −k in turns.
In particular all three coincidences X=A, X=B, X=C occur on S,
possibly over different triangles. The reason is that an omitted
circle value supplies a branch of the argument.

The return X=B has an additional constraint. There W₀=w(A,B)=1/2.
If L≤d then C=A+J(B−A) puts AB in the enlarged test set, a contradiction.
Thus **every B return on this level satisfies L>d**. This holds for
every d strictly below M in the indicated range. The level and S can
change with d. No statement about all points of a limiting level follows.

## K112. Keep the B-to-C crossing on the same component

Every parent on S is genuine and k is bounded away from 0 and 1 there.
On S define a circle phase equal to exp(2πih) on the closed B-to-C arc
and 1 on the complementary arc. Here h is the fraction of the B-to-C
parameter gap. It differs from α(X)/α(B) by an exponential with real
lift, in turns,

    h − r       for 0 ≤ r ≤ k,
    1 − r       for k ≤ r ≤ 1,

where r is the forward B-to-X offset. The formulas agree at k and take
value zero at both representatives of B. Thus the new phase is still
absolutely nonliftable on S.

Localize to the closed B-to-C part of S using `localize_support` with
the open arc as U. A relative lift there must vanish at both endpoints.
If no component joined the two endpoint sets, clopen separation would
give such a lift from h and h−1. Hence a single compact connected
subset of S runs from X=B to X=C. Its B end satisfies L>d. On that
same crossing K108 supplies a smaller connected sector of distinct
marks separated from collinearity. The B return and the sector can
occur at different parent triangles, and the sector itself need not
carry the absolute winding of S.

This argument transfers the original **mark** winding on the full
circle and controls the return to B. It does not identify a mark
return with a fourth square vertex or prove a smaller triangle family
has nonliftable leg phase. These last distinctions are essential to
the interpretation of the two transfers.

## What remains

The argument transports winding along the actual marked arc and produces
a connected set separated from the line BC. The two endpoint levels
of the new sector have distinct genuine marks. They are **not collapse
faces** of a shorter triangle space. In particular the arc winding does
not automatically supply the original leg phase on a smaller exact
triangle. On the paired level at least one proposed shorter leg fails
the length or completion test. It is still necessary to contradict
this alternative on the same curve, or obtain a separate smaller
essential family. No universal upper bound M≤e, equality of the two
cuts, or inward label of a minimizer is used.
