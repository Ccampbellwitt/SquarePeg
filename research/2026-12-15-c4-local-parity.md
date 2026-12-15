# C4-G · Local parity at the long-leg ends

December 15, 2026. C4 and ROOT remain open.

This is a paper-level consequence of the smooth elegant-square count,
mark stability and projection argument in [the marked diagonal
note](2026-12-15-c4-marked-diagonal-arcs.md), §§2–4, and the disk
winding test in [the paired level note](2026-12-15-c4-paired-level.md),
§5. Assume a fixed square-free Jordan embedding γ with positive
orientation. Write A,B,C in positive parameter order with C=A+i(B−A),
and Q=B+C−A. Use the elegant triangles and their two clopen classes
p₋=1 and p₊=1 of the marked diagonal note. Write g₁,g₂,g₃ for the
positive gaps AB, BC, CA. Keep an actual fourth mark X on the positive
open arc B to C with A,B,X,C elegant and

    X = A + r(Q−A),     L = |B−A|,     R = |X−A|/√2 = rL.

Require p₋=1 and 0<r<1 on the minus family, p₊=1 and r>1 on the
plus family. The parameters of the actual marks are part of the data.

## Statement

Fix j=1 or j=3. There is a parameter z and a nested sequence of
arbitrarily small closed parameter intervals Jₙ tending to z, with
positive thresholds δₙ decreasing to zero, having the following property.
At **every** cut gⱼ=1−h, 0<h≤δₙ, both classes have odd localized
triangle degree modulo two in the same interval Jₙ. The localization
uses the middle parameter of the short complementary arc, C for j=1
and B for j=3. All four parameters tend uniformly to z as n increases
on these localized sets.

For each n and each class, there is a compact connected family of
these marked configurations in the localized region traversing
**any** closed subinterval of 0<h≤δₙ.
Taking limits gives a compact connected family from h=0 to h=δₙ
after adding collapse, with all genuine members in the indicated class.
A compactification described below can be used to ensure that the
added points form a totally disconnected set. Thus both classes have
connected crossings down to arbitrarily small scales at the same
limiting anchor. This holds separately at either long-leg end.

The anchor here is the common limit as n increases. We do not assert
that the two families for fixed n land at the identical point of Jₙ,
or that a single connected set of genuine triangles continues all
the way to z from a fixed positive scale. These quantifier distinctions
matter for using planar nonintersection.

There is also a compact connected family of infinite sequences of
genuine marked configurations alternating between the two classes.
Match R in passing from minus to plus, then L from plus to minus.
The leg strictly decreases at the first step of each pair. The scales tend
uniformly to zero and all four parameters tend uniformly to z. Each
matching preserves every previously selected finite sequence as a
prefix of an infinite one. The existence of a fourth contact at Q
and the closure of C4 remain open.

## Moving the barriers

Choose nested finite sets Dₙ of interior disk contacts on the parameter
circle with complementary interval lengths less than 2^(−n−2).
They exist by the density argument of the paired level note. Give each
contact a fixed open supporting disk contained in the bounded component.
Shrink the disk by a homothety of factor one half about its tangency
point. The new closed disk meets the curve only at that point, by
strict convexity of the original disk. In particular the contact is the
unique nearest point on γ to the new center.

Use the generic smooth approximants γₖ and the arbitrarily close
embedding homotopies to γ of the marked diagonal note. For each fixed
finite list of centers and all sufficiently large k the centers stay
interior throughout these homotopies, by invariance of winding under
uniformly small perturbations away from a center. For each such center
choose any nearest parameter on each moving curve. The radii converge
uniformly in the homotopy parameter to the original radii. The nearest
parameters converge uniformly to the indicated contacts. Otherwise
compactness and uniform approximation would contradict uniqueness in
the limit. They therefore retain cyclic order, and the same chosen
contacts on γₖ can be used for all coarser subdivisions. No continuous
choice of nearest parameter in the homotopy is required.

Choose δₙ<1/4 strictly decreasing to zero, sufficiently small that
every parameter arc of length ≤δₙ has diameter less than one third
of the smallest of the finitely many radii for Dₙ. For all sufficiently
close approximants and throughout their close homotopies, such arcs
have diameter less than each corresponding moving radius. If gⱼ≥1−δₙ
on an elegant genuine triangle, the complementary arc is this short.
The winding of the long arc closed by its straight chord about the
middle vertex is zero. Indeed the isotopy relative to the three marks
preserves this winding and the straight reference triangle has winding
zero for this loop. If the middle parameter equals one of the moving
contacts, the supporting disk test gives winding one. This contradiction
excludes all these contacts. The same applies on γ.

## The degree in one interval

Write J for the closure of a complementary interval of Dₙ, and use
the corresponding moving interval on γₖ. On γ, at fixed 0<h≤δₙ the
triangle roots in question are compact off all collisions. The gap
gⱼ is fixed in (0,1), so the leg length has a positive lower bound by
injectivity. The other gaps then cannot vanish. The middle parameter
avoids the interval endpoints, and the two classes are clopen on
elegant roots. Use the two-variable degree of the marked diagonal
note with the gap gⱼ fixed. In the case j=3 one can start at C,
place A at the prescribed gap, and subdivide the complementary arc
at B. These are ordinary cyclic gap coordinates. The normalization
(C−A)/(B−A)−i and the additional probe on the B-to-C arc are unchanged.
At fixed positive leg bound the compactness and product-degree
proofs work in either chart. Localized degree is constant throughout
0<h≤δₙ by continuation over compact subintervals, including one-sided
continuation at δₙ.

For a fixed cut h the same two-variable localized count holds on γₖ
for all sufficiently large k. To see this, first use the **fixed**
endpoints of J throughout the approximating homotopy. There is positive
clearance of the middle parameters of the elegant roots at this cut
from those endpoints, persisting uniformly along all sufficiently close
homotopies. Otherwise compactness and marked stability yield a forbidden
root on γ. Marked stability here uses the locally path connected
parameter neighborhoods of the actual embedding homotopies in the
marked diagonal note. Alternatively concatenate the successively
smaller homotopies at γ into a single continuous interval family
accumulating at γ, so that this stability also applies to limits.
There are no squares at the cut on sufficiently close curves, again
by compactness. Thus excision and degree invariance apply to the fixed
interval, and moving its endpoints to the nearby chosen contacts
on γₖ does not change the selected roots.

Now work only on γₖ with these chosen **fixed** barriers, using the
four-equation cobordism for gⱼ from 1−h up to 1. Restrict the middle
parameter to the indicated interval. All elegant marked roots project
to elegant triangles. The barrier test excludes any new boundary term
along the interval endpoints, including at squares. Near gⱼ=1 there
are no genuine roots for this fixed smooth curve, since the three
points on a short smooth arc cannot have perpendicular secants. Thus
the leg is bounded below on the roots for this fixed k, and the probe
parameter is bounded above. The merge at probe parameter zero is
excluded by the cyclic order as in the marked diagonal note. The only
remaining boundary contributions are the initial cut and the elegant
squares at probe parameter one. The latter are the *same* on the two
sides of the probe parameter. All are transverse by the generic square
condition, which is unchanged by a cyclic gap chart. By the projection
argument in §4 of that note the initial count on each side equals the
corresponding localized triangle degree.

In particular, modulo two, **each class has the same localized
degree**, namely the number of elegant squares of γₖ with gⱼ>1−h
and middle parameter in that moving interval. Here for j=3 the long
square gap is CA and for j=1 it is AB. Every elegant square orbit has
exactly one such long-gap representative before imposing the interval
test, for all sufficiently large k at this fixed h. Indeed all square
orbits collapse uniformly in parameter by square exclusion on γ,
and h<1/4. Summing over J gives odd total by the smooth count.

This comparison uses the same gap j on the two probe sides. The two
choices of j use different middle vertices of a given small square,
which might straddle a barrier. Equality between the two gap counts
in an individual interval is not used.

## The common limiting anchor and the connected crossings

The common mod-two count on an interval equals the sum on its children
at the next subdivision. Evaluate on γ at a single cut small enough
for both subdivisions. No middle parameter meets the additional
barriers, so this is excision. Choose an odd interval and recursively
choose an odd child. Their closures Jₙ shrink to a single parameter z.
Every vertex of every selected triangle lies within δₙ of Jₙ.

Fix n, a class, and a compact nontrivial interval [a,b]⊂(0,δₙ].
On γ restrict the four-equation count to the corresponding probe
range **and** the indicated class of the parent. The product rule in
§4 of the marked diagonal note gives precisely the odd triangle
degree there. The discarded parents have zero fiber degree on this
probe range. This class restriction is made after returning to γ.
The localized genuine marked roots in this slab form a compact set.
Indeed L has a positive minimum, r stays bounded and cannot tend to
zero by the nonconsecutive merger of A and X in the prescribed
order. Nor can r tend to one by square exclusion. All remaining
collisions are excluded by the model, and elegance and the parent
class persist on the compact slab.
If no component joins its two end fibers, clopen separation gives a
partition into two compact sets each missing one end. Each part has
constant localized degree on the slab by excision and continuation,
hence zero because it misses an end. This contradicts odd degree.
The spanning component gives the required compact connected family.

For the limit a↓0 at fixed b one may use the following compact model.
Use the closed four-gap simplex for A,B,X,C and the parameter circle
of A. Forget r and any ratios of parameter gaps. On the genuine
locus r is recovered from R/L. Since the arc from B to C is contained
in the short complementary arc for either choice of j, X collapses
along with the three parent vertices. Record also, for
each m, the vector with one coordinate per interval of Dₘ. When
0<h<δₘ give the coordinate of the middle interval the value
1−h/δₘ and the others zero. Give every coordinate zero for h≥δₘ.
This map is continuous on the genuine long-gap roots by barrier
avoidance and the vanishing at the cutoff. Take the graph closure
in the compact countable product. At h=0 each vector is a coordinate
unit vector. The sequence of vectors determines the collapsed
parameter by the shrinking interval lengths, and the long gap
determines the gap vector. Thus the added set embeds in a product of
finite discrete sets and is totally disconnected. In particular no
artificial arc of collapsed parameters connects different locations.
Hausdorff limits of the lifted spanning components are compact connected,
meet both h=0 and h=b and have the stated class at every positive h.
For b=δₙ the actual leg has a strictly positive lower bound at that
outer cut, depending on n. The common limiting anchor is approached
by both classes because all their parameters on these continua lie
in the δₙ-neighborhood of Jₙ.

Odd degree does not by itself track a single component through the
nested choices. For instance at one subdivision three odd children
can be connected in pairs by returns, with the third carrying the
degree to the outer cut. Different classes could pair different
children. Excluding such pairings or deriving a square from them is
a separate geometric step.

## Common capacities for the two lengths

For each n take the compact union of the two localized marked sets
at h=δₙ. Both L and R have strictly positive minima there. Choose
mₙ positive and no greater than either minimum, with m₁≤1 and
mₙ₊₁≤mₙ/2. The same numbers serve both classes and both gauges.

For either gauge G in {L,R}, either sign and any 0<d≤e≤mₙ there
is a compact connected family of genuine marked configurations in
the nth localization with G ranging exactly over [d,e]. Indeed, at
a small enough positive inner cut both gauges are uniformly less
than d by the short complementary arc estimate. Take a marked
crossing to δₙ and apply [connected trimming](../SquarePeg/StripCrossing.lean)
to G. For d=e take one point by connectedness. This also works for
any other fixed continuous positive gauge vanishing at collapse,
with the outer capacity adjusted to it. The proof for positive d
uses only genuine configurations.

## Matching a whole continuum

We use [match_continua](../SquarePeg/EqualHeight.lean). If two
continuous real functions f and g on compact connected metric spaces
U and V have the same range, the equality set in U × V contains a
compact connected subset projecting onto both U and V. It can contain
a prescribed pair (a,c) of minimizers and a prescribed pair (b,d)
of maximizers simultaneously.

Here is the phase argument verified in Lean. The constant case uses
the whole product. Otherwise normalize g to a function s with range
[0,1] by a positive affine change. If the component of (a,c) in
the equality set missed (b,d) or an entire fiber over x, clopen
separation and continuous extension would give a continuous w on
the product taking only 0 and 2π on the equality set, with value 0 at
(a,c) and 2π on the missed set. Paste exp(iw) on f≤g to 1 on f≥g.
Divide the result at (u,v) by exp(iw(u,d)s(v)). The quotient is 1
on both rows c,d. At u=a it admits the argument
w(a,v)−w(a,d)s(v) vanishing on both rows. In the missed maximum
case its slice at b is exp(−2πis). In the missed fiber case its
slice at x has that same phase times a correction with argument
vanishing on both rows. Indeed paste w(x,v)−2π on f(x)≤g(v) to
zero on f(x)≥g(v), then subtract its value at d times s(v).
The phase exp(−2πis) has no argument vanishing at c,d since any
argument differs from −2πs by a constant multiple of 2π. This
contradicts [relative homotopy invariance](../SquarePeg/RelativePhase.lean)
over connected U. This proves coverage of U. Exchange the factors
and take the union of the two matched sets, which meet at (a,c).
This gives both projections and also covers repeated extrema.

Apply this to a marked crossing of each class with equal gauge
ranges [d,e]. For equal L the pair satisfies R₋<L<R₊. For equal R
it satisfies L₊<R<L₋. These are separate matchings. Simultaneous
equality of both gauges would force r₋=r₊. On any fixed positive
closed interval of matched scales, all these strict inequalities have
a positive margin by compactness.

One can instead use h itself on two marked crossings of the same
slab. In a local parameter chart containing the short complementary
arcs, their starting parameters must then be strictly ordered
throughout the matched component. Indeed equality would give the
same two endpoints of the long gap. Either directed leg determines
the entire triangle, in contradiction to the distinct parity classes.
This supplies no uniform order of the marks X on those two arcs.

## Infinite sequences converging to the same anchor

Choose any starting localization N and any 0<d<e≤m_N. Start with
a compact connected minus family whose L range is [d,e] there.
We construct compact connected sets of finite prefixes. Write Uₖ
for the kth minus configuration and Vₖ for the kth plus configuration,
beginning with k=0. Every selected prefix will satisfy the applicable
equalities

    R(Uₖ) = R(Vₖ),      L(Vₖ) = L(Uₖ₊₁).

Suppose the current prefix set ends with Uₖ. Let bₖ be the maximum
of L(Uₖ) on this set. Initially b₀=e. Choose the largest nₖ with
m_{nₖ}≥bₖ. This exists whenever 0<bₖ≤m_N since mₙ decreases to
zero. On the prefix set the continuous function R(Uₖ) has a closed
interval as its range with positive minimum and maximum at most bₖ.
Take a plus family in localization nₖ with precisely that R range.
Match the full prefix set to this family by R. The resulting compact
connected set of longer prefixes projects onto the previous one.
Now L(Vₖ) has a closed interval as its range, with positive minimum
and maximum at most bₖ, since at every matched pair

    L(Vₖ) < R(Vₖ) = R(Uₖ) < L(Uₖ).

Take a minus family in the same localization nₖ with precisely this
L range. Match again by L, once more preserving the entire preceding
prefix set under projection. This defines Uₖ₊₁ and yields
0<bₖ₊₁<bₖ by compactness. The argument also works when an intermediate
range is a singleton.

The inverse limit is compact connected and projects onto every
selected prefix set. Indeed in the product of the successive compact
connected prefix sets impose compatibility through finitely many
stages. Each such closed set is the product of its last constrained
prefix set with the remaining factors, hence connected. Intersect
these nested compact connected sets. Surjectivity at each step gives
extensions through arbitrarily many stages of any prescribed selected
prefix, hence an infinite extension by compactness. All entries of
every sequence are genuine marked contacts.

To see uniform decay suppose bₖ decreases to β>0. On the compact
space of genuine parent triangles on γ with L≥β the distance from
Q to the curve has a positive minimum by square exclusion. Write
this minimum as √2η. At every minus mark of such a parent,

    L−R = |Q−X|/√2 ≥ η.

Choose a prefix attaining bₖ₊₁. Its preceding minus leg is larger
and hence at least β. The displayed inequalities give bₖ₊₁≤bₖ−η,
a contradiction. Therefore bₖ tends to zero. The bounds on R(Vₖ)
and L(Vₖ) above give uniform decay for both gauges on both classes.
For every fixed n, eventually bₖ≤mₙ, so nₖ tends to infinity. All
parameters in Vₖ and Uₖ₊₁ lie within δ_{nₖ} of J_{nₖ}. This proves
uniform convergence to z, including for the actual marks X.

The matching equates one scalar at each step. The anchors, directions
and parents may change. In particular the marks on opposite sides of
the normalized value one belong to different triangles. There is no
connected variation of r across one at positive scale supplied by
this construction. The common limit is total collapse, where Q
merges with the parent. A geometric argument obtaining genuine square
contact before collapse is still needed.
