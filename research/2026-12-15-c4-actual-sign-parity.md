# C4 · Local parity for the actual missing-corner signs

Paper theorem under square exclusion. We use the small smooth approximations
and embedding homotopies of the [marked-diagonal note](2026-12-15-c4-marked-diagonal-arcs.md),
the [support winding test](2026-12-15-c4-paired-level.md), and the
moving barriers of [local parity](2026-12-15-c4-local-parity.md).
The new count uses **all** squares, including orders which do not follow
the curve, and no elegance restriction.

## 1. Result

Fix a positively parametrized square-free Jordan curve γ of period one.
Consider ordered genuine triangles

    A=γ(a), B=γ(b), C=γ(c), C=A+i(B−A), Q=B+C−A, L=|B−A|.

Write ρ for signed distance to the curve, positive inside. We use
the actual signs of ρ(Q). In a short parameter interval insist that
the **acute vertex B is the middle parameter**. The linear order
is either ABC or CBA. The span h is the parameter length from the
first to the last of those three points in this short interval.

There is one of these two orders, one fixed vector of three integer
arc windings and a nested sequence of closed parameter intervals Jₙ
shrinking to a single point such that the following hold. For each n
there is hₙ>0 tending to zero. Localize to the chosen order, winding
vector and b in Jₙ. At every fixed span 0<h≤hₙ, the two-dimensional
triangle equation has **odd mod-two degree separately for each sign**
in this localization. In the region 0<h<hₙ each sign also has odd
degree for the triangle equation together with L=d, for every
sufficiently small positive d. In particular the two triangles can
be matched at the *same physical length* over every compact interval
of such lengths by a connected family of pairs. A single family can
also project over a compact connected family of varying continuous
scale tests as specified in §5.

The signs here are independent of any counting convention for fourth
marks. Sections 6–8 give a connected separator of complementary triangles,
matching of three physical lengths and a punctured half-disk of actual
residuals near the limiting parameter. No coincidence of both acute
vertices is asserted.

## 2. A square count with a distinguished middle vertex

Use generic smooth approximating embeddings γₖ converging uniformly
in this parametrization. Take all their square configurations transverse,
using independent variations at four distinct parameters. On each such
smooth embedding there are only finitely many squares. Uniform local
graphs exclude collapse, and transversality gives isolation. For any
fixed small positive angular length, eventually all four parameters
of every square are in some interval shorter than this length. Otherwise
a subsequential limit gives a square of γ or, in the collapsed case,
distinct limiting parameters at one physical point. Both are impossible.

Label the square geometrically counterclockwise as 0,1,2,3 and use
all four choices of initial label. For initial label j the triangle
is A=j, B=j+1, C=j−1 and the omitted Q is j+2, modulo four. In the
unique order after the gap longer than half a turn write the four
labels, translating them modulo four to start at 0. The criterion
is that j+1 lie strictly between j and j−1 in this linear order.
Here are all the possibilities.

| word | successful j |
| --- | --- |
| 0123 | 0 |
| 0132 | 0, 2 |
| 0213 | 0, 1 |
| 0231 | 1, 2 |
| 0312 | none |
| 0321 | 1 |

Only the parity matters. It is one precisely for the two orders
agreeing with the geometric cyclic order or its reverse. Among
unlabelled orbits the first order occurs an odd number of times
and the reverse an even number. Indeed apply a generic smooth
isotopy to a noncircular ellipse, just as in the marked-diagonal
count, keeping **all** squares of each of the two cyclic orders.
Distinctness makes each order clopen along the compact transverse
cobordism, and the free cyclic relabeling preserves each order.
Count boundary points after dividing by this action. The ellipse
has one transverse orbit, in the agreeing order. There is no need
for a distinguished long gap during the isotopy. The linear order
table is used only on the sufficiently close approximants. Thus the
total number of selected labelled square incidences is odd.
[MiddleSquare.count_mod_two](../SquarePeg/MiddleSquare.lean) checks
the combinatorial equivalence for all 24 position tuples with
distinct entries. The isotopy and transversality count are on paper.

## 3. Coordinates and barriers

For 0<h<1/4 use (s,h,t) with s in the parameter circle and 0<t<1.
The parameter triple is

    (a,b,c)=(s,s+th,s+h)   for ABC,
    (a,b,c)=(s+h,s+th,s)   for CBA.

These are smooth coordinates off collapse. Use the complex equation
F=C−A−i(B−A)=0, in real and imaginary parts. At a fixed positive
span, or on a compact interval of such spans, all roots avoid t=0,1
by injectivity and the triangle equations. They also have leg length
bounded away from zero. This holds uniformly for sufficiently close
embeddings by compactness. At each genuine triangle define n_U for
U=A,B,C by winding about U of the positive curve arc between the
other two vertices avoiding U, closed by the straight chord in reverse.
The integers are locally constant even in an ambient neighborhood
of a root, including sufficiently small continuous variations of
the embedding. The arc avoids U and noncollinearity keeps the closing
chord off U. On a compact protected root set only finitely many
vectors occur. A sign of ρ(Q) is likewise locally constant wherever
Q avoids the curve, by the winding of the full parametrized curve.

For n_B≠1 use a nested finite sequence of **interior** disk contacts
as cuts of the b circle, with maximum gap tending to zero. For n_B=1
use a separate such sequence of **exterior** contacts. Both exist
by taking nearest points from the corresponding domain approaching
any given boundary point. For a fixed finite list, shrink each open
supporting disk about its contact by factor 1/2, ensuring uniqueness
of the nearest point to its new center. On the approximants choose
nearest parameters to those centers. These tend to the prescribed
ones by uniqueness and uniform convergence, preserve cyclic order
eventually and have radii bounded below. Each center stays on its
original side by winding. Use one choice per center for all coarser
lists.

For each n take hₙ sufficiently small that all curve arcs of
parameter length ≤hₙ have physical diameter smaller than the relevant
radii, with a strict margin also on all sufficiently late approximants.
Take hₙ decreasing to zero. No B of a selected triangle of span ≤hₙ
can occur at a cut of its own list. Indeed the long arc from the
last vertex to the first misses B, the angle at B is π/4 and the short
arc through B lies within the open ball about B of the support radius.
The support winding test gives n_B equal to the winding of the full
curve about the disk center, hence 1 at an interior contact and 0
at an exterior contact. Both contradict the respective selections.
This uses only the actual three vertices and applies at a square too.

## 4. Localizing by the actual sign

Fix n and a cut 0<h≤hₙ. On γ the mod-two degree of F in (s,t) at
this cut can be localized by order, integer vector, complementary
closed interval J of the applicable barrier list for b, and sign of
ρ(Q). These are clopen selections of a compact root set in the open
cylinder. Degrees mean degrees on isolating open neighborhoods, using
excision. They are constant over compact subintervals of 0<h≤hₙ
by homotopy invariance. The equations have compact root set over such
an interval, and the selections stay clopen. In particular no regular
value condition on γ or on h is needed.

At the fixed cut all these degrees agree with the corresponding
degrees on sufficiently late approximants. Use an embedding homotopy
staying uniformly close to γ, first keeping the original cuts fixed.
At this positive span, compactness excludes squares and contact with
the relevant cuts throughout a sufficiently close homotopy. More
explicitly, any sequence contradicting these assertions would limit
to a genuine triangle of γ at this span, retaining its winding vector
by local stability, and giving either a square or a forbidden barrier
contact. The same compactness shows that all winding vectors are in
a fixed finite set at this cut and that replacing the fixed cuts by
the chosen nearby cuts on γₖ preserves every selected root.
Homotopy invariance now gives the claim. This argument compares
only at a fixed positive span, never uniformly down to collapse.

On one sufficiently late γₖ, consider the three-dimensional domain
0<h'≤h in the above coordinates, in either order. At its small end
there are no triangles by the local graph property for this one
smooth curve. We may truncate at a small positive span there. At
the upper cut there are no squares. Localize the zeros of F only by
order, winding vector and b interval, **leaving both signs and the
square contacts together**. This is a clopen part of the compact root
set by §3. The mod-two degrees on the two sign parts at the upper cut
are each equal to the number modulo two of square contacts in this
localization below the cut.

Here are details of the boundary calculation. Use a smooth defining
function positive inside the smooth curve, with nonvanishing normal
derivative at the boundary, evaluated at Q. Denote this scalar by q.
At every square the three equations (F,q)=0 are transverse. In the
four-parameter square equations use F=0 and γₖ(d)−Q=0 for the
fourth parameter d. Eliminating d using the tangent coordinate at
Q leaves its normal equation with nonzero normal factor. These
equations are an invertible recombination of the usual two complex
square residuals. Each Q contact has one d by injectivity. Thus near
each such point the smooth F-zero locus is a regular curve crossing
q=0 once, with one half of each sign. Isolate the chosen compact
F-zero set away from all other pieces and from all boundaries except
the upper cut. A sufficiently small generic constant perturbation of
F makes 0 regular both in the interior and at that cut. By compactness
and the inverse function theorem it retains exactly one transverse
q=0 point near each original such point, and none elsewhere in the
isolator. It preserves the cut degrees by compact isolation. Splitting
the resulting compact one-manifold at q=0 and counting the boundary
of each sign separately gives the asserted equality. In particular
no assumption of transversality of the original triangle equation
away from squares is needed.

Every selected labelled square of §2 is counted exactly once in
the sum over these localizations. Its four parameters cluster on a
span <h, and omitting Q keeps the same linear order on the remaining
three. Hence the sum is odd for each actual sign. At the cut the two
mod-two degrees agree in **each** localization, including ones with
zero degree. In fact their **integer** degrees sum to zero. Orient
the (s,t) cylinder and the target plane consistently. Ignoring q, the
total localized F degree on the smooth approximant is constant from
the empty lower cut to the upper cut, since even through a square
the order, vector and interval selection stays clopen. This equality
also transfers at the fixed upper cut. Passing back to γ gives an odd
localization shared by the two signs. Choose its order and vector once at the first stage.
Subdivide its interval at the next stage and compute at a sufficiently
small positive cut allowed for that stage. The old odd degree is the
sum of the new ones by excision, and their two signs agree in each
child. Choose an odd child and repeat. This proves the nested claim.

## 5. Physical scale and connected matched tests

Fix one chosen localization and sign. Consider the compact closure
of its triangles with 0<h≤hₙ, retaining the parameter coordinates
at h=0. The only additional points are collapsed. Uniform continuity
gives L→0 there. Let λ be a continuous scalar gauge on the ambient
closed coordinate cylinder, vanishing at collapse and strictly
positive at genuine triangles. For 0<d below its minimum at the
outer selected cut h=hₙ, the degree of (F,λ−d) on the selected
roots with 0<h<hₙ is odd. Indeed at the upper cut λ−d is positive,
and near the lower end it is uniformly negative. Homotope the last
coordinate linearly to h−hₙ/2. Throughout, roots stay on genuine
selected triangles, compactly away from the two ends. Sign, index
and interval localization thus remain clopen. At the terminal map,
eliminating h gives the odd cut degree by the product rule (freeze
F at hₙ/2 as the last equation imposes that span). This applies in
particular to λ=L, and even to any continuous gauge with the stated
signs on the two ends of the selected root set.

More generally, take a compact connected metric base Y and vary the
gauge and target continuously with y∈Y. They may differ for the two
signs. Require their differences to be strictly negative on the
collapsed closure and strictly positive on the outer selected
triangles for the corresponding sign. Compactness gives uniform
protection of all selected roots over Y. There is one compact
connected family of pairs, with one triangle of each sign, satisfying
both tests and projecting onto **all** of Y. Indeed on each fiber
the product of the two three-dimensional equations has odd degree
by the product rule. For a clopen part of the compact family of
selected product roots the localized degrees are locally constant
over Y, by excision on a fixed isolator near each base point and
uniform closeness of the fiber maps there. Hence they are constant.
Some component projects onto all Y. Otherwise each component has a
clopen neighborhood missing a fiber by compact quasicomponent
separation. A finite disjoint clopen refinement then splits the
odd degree into pieces each zero on its missed fiber, impossible.

This last component argument is verified abstractly in
[DegreeComponent.full_projection](../SquarePeg/DegreeComponent.lean).
The two scalar tests can even depend jointly on both sets of triangle
coordinates. In this version require each test to be continuous on
the product with Y and strictly negative and positive respectively on
its own collapsed and outer faces over the *entire* other selected
closure. Homotope both to their own h−hₙ/2 at once. No product root
can reach a face. At the end the two cut degrees multiply, so the
original coupled degree is odd.

For example the same connected family can range over a whole
rectangle of **independently specified** small positive leg lengths.
The base can also interpolate from matching the two spans to matching
the two lengths by a convex combination of the two gauges, with a
common target strictly below both outer minima. The selected roots
on these compact parameter families stay a positive distance from
collapse. Nothing here supplies a uniform lower bound through all
nested localizations, or equality of both acute vertices. C4 remains
open.

## 6. A single separating family of complementary triangles

Fix a sufficiently late n. Lift Jₙ to the real line and enlarge it by
hₙ at both ends to an interval E. Use increasing acute parameters
u=min(b,c), v=max(b,c), with g=v−u. Thus g=(1−t)h in order ABC
and g=th in order CBA. Use κ=i in the first case and κ=−i in the
second. On E × (0,hₙ] define

    U=γ(u),   V=γ(u+g),
    G=ρ(U+((1+κ)/2)(V−U)),   H=ρ(U+((1−κ)/2)(V−U)),
    Z=G+iH,   ℓ=|V−U|/√2.

On our selected triangles the two arguments of ρ are respectively
A and Q, by [diagonal_labels](../SquarePeg/DiagonalInterpolation.lean)
and [exchange](../SquarePeg/CornerExchange.lean). Throughout the
chart Z never vanishes by square exclusion. At H=0 the *other*
completion is now a genuine right vertex, and G measures its missing
corner. All such contacts localize at the same limiting parameter
as n grows, by uniform continuity of γ and its inverse. There is no
need to assume any monotonicity of chord length.

Choose d positive, smaller than hₙ and the minimum of g on both
selected outer cuts. For any 0<a<d take the compact rectangle
D=E × [a,d]. Apply §5 to match gaps over [a,d]. This gives a compact
connected space X of pairs with common g covering [a,d]. Write
S₋, S₊ for its two projected diagonal sets in D. They are compact
connected subsets of G=0 with H strictly negative and positive,
respectively. Each meets both horizontal edges. In each pair the
u coordinates differ, since otherwise H would have both signs at
the same diagonal. Their relative order is fixed on X.

**One separator works for all paths.** There is a compact connected
K in H=0 meeting every connected subset of D that meets both S₋
and S₊. Fix one point on each of S₋, S₊. Apply
[common_path_zero](../SquarePeg/CommonSeparator.lean) to H and all
paths in D between the fixed points, in that order. Use continuous
paths with the uniform metric, ordinary evaluation and linear
homotopy to the straight path. The homotopies fix both ends. The
proof uses [component_hits](../SquarePeg/ComponentHits.lean) to pass
from finite lists to all paths without compactness of path space.
The resulting K separates the two points. Components of D minus K
are relatively open and path connected by local path connectedness.
Each S lies in the component of its fixed point, proving the claim.

G has one strict sign on K, uniformly clear of zero by compactness.
At every common gap the horizontal segment between **any** members
of the two sets at this gap meets K strictly between them. In
particular K spans [a,d]. Both acute parameters of the complementary
triangle lie strictly between the respective parameters of the parents.

Even these interleaved choices can be kept connected over X. On D
use distance to K with negative sign on the component containing S₋
and positive sign elsewhere off K. This function is continuous, as
the relative boundary of that component lies in K. Evaluate it on
the straight interpolation between the two diagonals of each x in X.
[Root projection](../SquarePeg/RootProjection.lean) gives a compact
connected family over X with interpolant in K. All its triangles have
leg at least the positive minimum of ℓ on D. The direct theorem
[diagonal_interpolation](../SquarePeg/DiagonalInterpolation.lean)
instead applies H itself, with uniform sign for the other residual.
That proof alone need not select a specified separator.

## 7. Same physical length

For any compact interval [r,s] strictly inside (0,minᵤ ℓ(u,d)),
take a so small that maxᵤ ℓ(u,a)<r. This works by uniform continuity
and positivity on the upper edge. The same S₋, K, S₊ from §6 now
supply a compact connected family of triples of triangles of equal
physical leg over **all** of [r,s]. For each set choose one point on
each horizontal edge. Use [continuum_projection](../SquarePeg/RootProjection.lean)
with the length target as base and the first set as fiber, subtracting
the target from ℓ. The chosen points bracket the target for every
base point. Repeat using the resulting compact connected family as
the new base, first adding the second set and then the third. The
final projection onto the original base is onto. This argument also
allows different continuous targets over a compact connected base,
including dependence on choices made earlier, provided the same two
points of each successive fiber give strict bracketing throughout.

At any **fixed** length in this interval we can require all three
diagonals to lie on a single connected component of the length level
in D. For x in X and t in [0,1], let P(t,x) interpolate the two
diagonals of the pair from S₋ to S₊ at fraction t. Choose c and d′
in X at the low and high gaps. For all t, P(t,c) and P(t,d′) remain
on their respective horizontal edges. Apply continuum projection
to ℓ(P(t,x)) minus the target with base t and fiber X. Its connected
zero family has image meeting both S sets at t=0,1, hence also K.
This argument needs no path through X. It gives no continuous choice
of that level component across different lengths. In §6 the three
gaps match and the endpoints interleave. Here the three lengths match
and the gaps may differ.

## 8. A punctured half-disk of residual values

There is a fixed sign σ and a limiting parameter z such that in
**every neighborhood** of z, ordered distinct acute endpoints in
that neighborhood realize every value

    0 < |Z| < ε,     σ Re Z ≥ 0

for some ε>0 depending on the neighborhood. Use the fixed κ of §6.
The same semicircle of directions occurs on every sufficiently
small positive physical leg level in that neighborhood.

Indeed Z admits a continuous real argument θ on D, a contractible
rectangle. Its values on S₋ and S₊ are constant since there the
directions are −i and i. Their difference is an odd multiple of π.
Interchange the interpolation ends if necessary so the endpoint
phases are increasing. For **any** continuous scale λ positive
throughout the chart and vanishing uniformly as g decreases to zero,
let m be its positive minimum at g=d. With 0<r<s<m, take a so small
that the maximum at g=a is below r. At every scale in [r,s] the
connected level family in §7, using λ in place of ℓ, realizes every
angle between the two endpoint phases by the intermediate value
theorem. In particular it realizes one full closed semicircle from
one imaginary direction to the other. For λ=|Z| this gives exactly
the corresponding radii. Use the same lower edge for λ=ℓ and |Z|
by making it small for both. Let the lower targets tend to zero with
fixed upper targets strictly below the respective minima. One of
the two semicircles occurs along a subsequence, so works for all
these positive levels. Repeat the finite choice as n increases.
The charts shrink to z, giving the claim.

[PhaseBand](../SquarePeg/PhaseBand.lean) proves the connected
fixed-scale sweep and polar inclusion given the continuous phase
and bracketing hypotheses. The Jordan counts supplying X, the lift
on D and the limiting application are paper arguments.

For the middle direction of the chosen semicircle the corresponding
zero is H=0. One may choose K in §6 for that exact lift value, by
applying the same separation proof to θ minus that value. This
selects the complementary sign σ. The original two ends have G=0
and **opposite** missing signs. One of them thus has missing sign
opposite to the complementary triangle. The intervening diagonal
continuum need not consist of genuine triples. In particular, the
origin is omitted and the lower scale bound depends on the chosen
band. Neither the half-disk nor the common physical length makes
both completions genuine on one protected diagonal. C4 and ROOT
remain open.

## 9. One component carrying both signs through the collapse set

The two families in §5 might appear to approach unrelated collapsed
sets at a fixed n. Here is a stronger conclusion about their degree.
Keep n, the selected order, vector and Jₙ fixed. There is a **single**
compact connected component of the following compactification meeting
the outer cut for both signs. On that component each sign separately
has a connected family of genuine triangles reaching from arbitrarily
small spans to the outer cut. The component has at least one collapse
point approached by both signs. It does not follow that the two
specified genuine families reach the same collapse point.

**Compactification.** Include both signs together at spans 0<h≤hₙ.
Keep the three parameter positions in the short lifted chart, dropping
the ratio t at collapse. For each finer list m≥n, attach a finite
vector. When h<hₘ its only nonzero entry is 1−h/hₘ in the interval
containing b. For h≥hₘ put the vector equal to zero. This is continuous
by §3. Take the graph closure X in the compact countable product,
as in [local parity](2026-12-15-c4-local-parity.md). At positive span
the labels and sign are stable and t is recovered, so no new points
occur there. At h=0 the nested interval choices determine the common
position. The collapse set embeds in the product of the finite lists
and is totally disconnected. At a cut point there can be two distinct
labels for a single position.

**Degree on clopen sets.** Let W be clopen in X. At any positive cut
each of the two integer F degrees on W is independent of span by §4.
Their sum is zero even after this localization. Indeed on the collapse
set, membership in W is determined by a single finite stage m. This
follows from compactness, the finite cylinder basis and nesting of
the lists. Assign arbitrary membership to the unused bins at that
stage. For all sufficiently small positive spans the membership rule
then holds throughout X. A sequence of exceptions would have a
collapsed limit with the same stage label on a subsequence, contrary
to clopenness. Thus at a sufficiently small cut W is a union of full
stage-m bins of the fixed order and vector. Each has zero total
degree by §4, including the bins with even sign degrees.

The positive degree on W is therefore an additive index with odd
total, also equal to the negative of the degree of the negative part.
By [hits_all_closed](../SquarePeg/DegreeComponent.lean) there is one
component T meeting both sign parts of **every** positive cut. Each
part is closed, and a clopen W missing it has index zero. In
particular T contains collapse points. The two relative closures of
the genuine sign parts in T cover T. Otherwise a nonempty open part
of T lies in the totally disconnected collapse set. Such a part
contains a nonempty relatively clopen subset of the collapse set
inside it, by the finite cylinder basis. This subset would also be
open and closed in T, a contradiction. Connectedness now gives a
common point of the two closures, necessarily at collapse.

**Genuine crossings.** On T assign h/hₙ to the positive part, −h/hₙ
to the negative part and 0 at collapse. This is continuous. Apply
[open_strip_crossing](../SquarePeg/OpenCrossing.lean) to this function
and to its negative. Each yields a connected set on which the image
is the full open interval (0,1). Taking its closure and retaining
positive spans adds at least one point on the outer cut and preserves
connectedness. All members have the same actual sign within each
such set. The Lean proof selects crossings of finitely many nested
closed strips by successive trimming, then uses compactness to find
one point on crossings of all strips. Merely taking a limit of
closed crossings could join components through endpoint levels.

### What can separate the two genuine families?

Write E for the collapse set in T, and P for its compact set of
positions on the lifted parameter line. At least one of the following
holds at this fixed n.

1. The two genuine families from the outer cut approach the same
   position, with no other limiting position for either at collapse.
2. A connected set of genuine triangles of one sign has two distinct
   limiting positions at collapse.
3. P is a nondegenerate closed interval. At **every internal cut**
   of the refining lists in P there is a connected set of genuine
   triangles of one sign approaching the two different labels at
   that same position. Its b projection crosses the cut and the
   span rises above the positive exclusion threshold for that cut.
   Different cuts may use different families or signs.

For the proof, a singleton P gives the first case. For any partition
of E into two nonempty clopen sets E₀,E₁, use on T the function

    dist(x,E₀) / (dist(x,E₀)+dist(x,E₁)).

The open crossing theorem gives a connected genuine set of one sign
whose closure meets both parts. If P has a gap between its extrema,
split at that gap to get the second case. Otherwise take an internal
cut at stage m and split the labels according to their side of the
cut. If the second case fails, the two limiting positions have to
agree, hence equal that cut. The approaching b values lie strictly
on the respective sides by barrier avoidance. The intermediate value
theorem gives a member with b at the cut, necessarily at h>hₘ.
This proves the third alternative. One cannot simply partition
distinct labels and infer distinct physical limits.

The common component still permits a sign change at zero span only.
In particular the component does not give a protected change of the
missing sign. The alternatives concern one localization at a time,
without an identification of its component with those at later n.
