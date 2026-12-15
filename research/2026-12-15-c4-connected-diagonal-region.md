# C4 · One connected region of diagonals across small scales

**Paper theorem under square exclusion.** We use the [actual missing-sign
count](2026-12-15-c4-actual-sign-parity.md), including its order and
supporting-disk restrictions. The [four-role tests](2026-12-15-c4-four-roles.md)
and a minimizing family are unnecessary here. A [second count](2026-12-15-c4-linked-diagonal-classes.md)
retains both classes under refinement in a separate selection.
C4 and ROOT remain open.

## 1. Conclusion

In every neighborhood of one position on the same hypothetical square-free
Jordan curve there are a lifted diagonal chart and an open connected region
U of distinct diagonals. The two signed completion distances are G and H.
The sign of G is fixed and strict on U. The following conclusions hold.

* One U works down to arbitrarily small gaps. Its map to gap and normalized
  direction has degree +1 or −1. For sufficiently small physical leg
  targets the corresponding map still has total degree +1 or −1. In
  residual coordinates this gives a proper map of degree +1 or −1 over
  an open half-disk with the origin excluded.
* At each such leg, one connected subset of U realizes **all** interior
  directions of the semicircle. In its closure there are genuine triangles
  on G=0 with both signs of H. Inside it there is a genuine triangle on H=0.
* One class of H=0 triangles has nonzero local degree **inside and outside**
  U with opposite integer degrees. The two counts persist in common
  shrinking intervals, with the same order and winding vector. A connected
  family matches these triangles at equal gaps with an intervening genuine
  G=0 contact on a specified side of the boundary of U.
* There are also connected families of **four** triangles at equal gap,
  strictly ordered in both acute endpoints, with successive tested
  coordinates H,G,H,G. The two G contacts have opposite missing signs.
  At each fixed stage the H contacts can also share their order,
  winding vector and bin. This uses a separate word argument.

The formulas for the signs, the precise degree domains and the distinction
between the two matchings matter. On U, a diagonal with H nonzero has
**neither** of its other corners on the curve. A connected passage across
U therefore does not give the required sign change on genuine triples.

## 2. Two barriers in an open strip

Fix a sufficiently late localization of the count. Its genuine triangles
have A right, C=A+i(B−A), Q=B+C−A missing, B the middle parameter,
and a fixed short order ABC or CBA. Let u be the earlier acute parameter
and u+g the later one. Put κ=i for ABC and κ=−i for CBA. In an interval
chart of width less than a period use

    B₀=γ(u),   C₀=γ(u+g),   v=C₀−B₀,
    A*=B₀+((1+κ)/2)v,   Q*=B₀+((1−κ)/2)v,
    G=ρ(A*),   H=ρ(Q*),   ℓ=|v|/√2.

Here ρ is signed distance, positive in the bounded domain. On the parent
triangles A*=A, Q*=Q in both orders. At H=0 the right vertex is Q*
and A* is the missing point. The pair (G,H) is never zero for g>0
in this chart. See [diagonal_labels](../SquarePeg/DiagonalInterpolation.lean).

Take the compact connected component T of §9 of the count, with both
signs on the outer span cut. Choose d>0 below the minimum acute gap
at that cut. On T use g/d on the positive part, −g/d on the negative
part and 0 at collapse. This signed function is continuous because
0≤g≤span. Apply [open_strip_crossing](../SquarePeg/OpenCrossing.lean)
to it and its negative. Project to (u,g) and take relative closures
in the open strip

    D = (l,r) × (0,d).

Choose the horizontal interval with a margin on both sides of the
selected localization, and with room for all second endpoints. This is
possible since the original intervals and outer spans shrink to zero.
One obtains two relatively closed connected sets S₀,S₁ spanning all
gaps in (0,d), in a common compact horizontal subinterval. They lie
on G=0 with H negative and positive respectively. Relative closure
preserves the strict signs by square exclusion.

Choose vertical lines strictly to the left and right of that compact
subinterval, still inside D. Write L and R for the portions of D on or
beyond the respective lines. Each S meets every connected set joining
L to R in D. Indeed if such a set avoids S, it lies in one component
of the open complement. Join its two witnesses by a path there.
Choose horizontal levels strictly below and above the whole path,
inside (0,d). In the compact closure of S in the closed rectangle,
[strip_crossing](../SquarePeg/StripCrossing.lean) gives a compact
connected crossing between those levels, necessarily in S. The path
and this crossing meet by [plane_crossing](../SquarePeg/PlaneCrossing.lean).
This proof also works for non-path-connected S.

## 3. Select just one component

Use the continuous scalar

    f = (|G|+|H|+H) / (2(|G|+|H|)).

It takes values in [0,1]. Its endpoint levels are exactly the two
parts of G=0, with H negative at 0 and positive at 1. Its middle
level is H=0. See [corner_value_tests](../SquarePeg/LevelPassage.lean).

Apply [separating_band](../SquarePeg/BandEdges.lean) with the two
barriers of §2. The strip contracts by linear interpolation and any
two points are joined by a compact segment. There is a component U
of 0<f<1, hence of G≠0, and a continuous W on D with

    W=f on U,   W∈{0,1} off U,   W(L)={0},   W(R)={1}

or with the two edge values exchanged. In particular U stays in the
bounded middle part. Denote the sign of G there by σ. On its relative
boundary G=0 and W=f by continuity. Both f and W run from 0 to 1 in
the sense above, but away from the closure of U their endpoint levels
may have different meanings.

Here is the component argument in detail.

1. For each component V use exp(2πi f) on V and 1 off V. The definitions
   agree on the frontier since components of the open band are open
   and relatively closed there. Contractibility gives a real lift in
   turns. Shift it to equal f on V by connectedness. Off V its values
   are integers. Clipping to [0,1] gives Wᵥ. [BandLift](../SquarePeg/BandLift.lean)
   proves this without compactness of the full strip.
2. Join one point of each S by a segment. Only finitely many components
   are needed to cover f=1/2 on the segment by compactness. If each
   corresponding Wᵥ agreed at the ends, subtract from f the sum of
   those Wᵥ normalized by their initial values. The result goes from
   0 to 1. On selected components it is integer-valued. Elsewhere it
   differs from f by an integer and cannot equal 1/2. This contradicts
   the intermediate value theorem. [BandChoice](../SquarePeg/BandChoice.lean)
   proves the selection for any compact connected joining set.
3. The selected W is constant on each S and those constants differ.
   Each of W≠0 and W≠1 is connected. In a separation the part missing
   U would have only the other endpoint value and be both open and
   closed in D. Consequently one entire edge has W=0, since otherwise
   W≠0 connects the edges avoiding the barrier with W=0. Similarly
   the other edge has W=1. This last step is [BandEdges](../SquarePeg/BandEdges.lean).

## 4. Degree on the same open region

Use coordinates (u,g) and target order (W,g). The restriction to U
is proper onto (0,1) × (0,d), of degree +1 for increasing edge values
and −1 otherwise. Indeed preimages of compact target sets are confined
between the two vertical lines and between two interior gap levels.
They are closed there and W strictly between 0 and 1 implies membership
in U. Compute the degree on this enclosing rectangle by straight
homotopy to the corresponding affine horizontal coordinate and g.
The four strict boundary inequalities persist at any given interior
target. Excision gives the claimed degree on U.

More generally let λ be a continuous positive gauge on the closed
horizontal interval between the lines for 0<g≤b<d, extending by 0
at g=0. Take s positive below its minimum at g=b. The map (W,λ) on

    U ∩ {0<g<b, 0<λ<s}

is proper over (0,1) × (0,s), with the same **total** degree. Use
uniform convergence at the bottom, the strict bound at b, and the
same homotopy, this time replacing λ by an increasing affine vertical
coordinate bracketing the target. This subdomain can be disconnected.
There is no assertion that every component has the total degree.

For λ=ℓ this gives exact physical legs. For λ=√(G²+H²) the target
change to (G,H) is a homeomorphism onto the open half-disk
σG>0, G²+H²<s². Indeed the diamond-normalized direction is
(σ(1−|2W−1|),2W−1), which we divide by its Euclidean norm and
multiply by λ. Thus the actual residual map has degree of absolute
value one there. In particular every target persists under sufficiently
small perturbations on a compact isolating rectangle around its fiber.
The permissible error is target-dependent and can vanish at the origin.

For any compact connected set of interior targets there is a compact
connected family in U mapping onto the whole set. On the compact
inverse image assign each clopen part its localized degree. This is
locally constant in the target by excision and hence constant, and
missing even one target makes it zero. Apply
[full_projection](../SquarePeg/DegreeComponent.lean). For the closed
direction interval and a compact positive range of scales, exhaust the
direction interval by nested compact interior intervals and take a
Hausdorff limit of such families. Uniform protection confines them to
one compact rectangle inside D. The limit is connected, covers every
target by compactness, and is in the closure of U, so W=f throughout.
At the two endpoint values G=0 with opposite H signs.

At any one such scale an even more precise conclusion holds.
[LevelPassage](../SquarePeg/LevelPassage.lean) gives a connected subset
at that exact scale in U with W image (0,1). Its closure realizes both
endpoint values. The theorem first finds a compact connected crossing
on the scale level and then trims away the two endpoint levels before
taking closure. In particular the two genuine G contacts are approached
from within the *same* connected open-direction passage. The interior
also contains a genuine H contact with missing sign σ.

### One component after imposing the scale bound

In fact **at least one component** of the restricted open domain in
§4 has degree of absolute value one. This takes some care since a
component could connect several pieces of the region near g=0.
Orient the domain horizontally in the direction of increasing edge
values for this subsection. Choose 0<δ<b so
λ<s for all 0<g<δ. In the strip R between and including the two
vertical lines, 0<g<δ, let V range over components of U in R. Use
[band_lift](../SquarePeg/BandLift.lean) on W in R to obtain Fᵥ
equal to W on V and binary off V. Write dᵥ for its right edge value
minus its left edge value. Only finitely many V have dᵥ≠0 because
all those V meet the compact middle row set g=δ/2, W=1/2, covered
by disjoint open components.

For each component B of the restricted domain its degree equals

    ∑ {dᵥ : V contained in B},

counting each V once. Indeed use target (1/2,t) for t positive
below the minimum of λ on δ/2≤g≤b. All preimages lie in R, and
only finitely many V meet this compact fiber. The contribution of
each V is dᵥ by using (Fᵥ,λ) on a rectangle with top at δ/2 and
bottom so low that λ<t there. The same homotopy as in §4 works
also with constant equal edge values, yielding zero in that case.

Order the nonzero V by the first occurrences of Fᵥ=1/2 from the
left on the middle row. Their dᵥ alternate, starting with +1.
Here are details. For V before T the constant Fₜ on V is its left
value. The constant Fᵥ on T must be its right value. Otherwise
the segment from the right to the first half-value of Fᵥ seen from
that end avoids T, forcing Fₜ on V to equal its right value too.
For any other component A with dₐ=0, Fₐ on V equals its common
edge value. Indeed Fᵥ is constant on A so one can reach V from
the end with the opposite value without meeting A.

On that middle row subtract from W the sum of Fₐ over **all**
components meeting W=1/2 there. The difference is integer-valued
on those components and the two ends, and avoids all half-integers
elsewhere. Its integer values must therefore coincide by continuity
and the intermediate value theorem. Comparing the left end with the first
half-value for V gives the left value of Fᵥ as the sum of dₜ
over earlier T. This proves alternation.

Grouping this ordered list by B gives a noncrossing partition.
To verify this, connect the compact set Fᵥ=1/2 on the middle row
to its first point by a compact connected set inside V. Use finitely
many small closed balls and paths from their centers. Connect the
first points in each group by paths inside B. Choose y>0 small
enough that the first connections lie in y<g<δ−y and the latter
paths all lie above y. In the rectangle y≤g≤δ−y each nonzero V
contains a simple crosscut from bottom to top meeting its first
connection. Indeed [continuum_projection](../SquarePeg/RootProjection.lean)
applied horizontally gives a compact connected crossing on Fᵥ=1/2.
Take a simple polygonal crosscut in a sufficiently small relative
neighborhood of the crossing inside V. This is possible by connected
open neighborhoods in the rectangle, moving the path interior off
its horizontal edges and erasing loops. Its middle row intersections
can be kept in the chosen balls since their interiors cover the
compact middle row level.

These disjoint crosscuts have lower endpoints in the stated order.
For V before T the segment from the left to the first half-value
of Fᵥ avoids T since Fᵥ on T is its right value. The first connection
then reaches the V crosscut without meeting the T crosscut. Jordan
separation puts V on the left of T. The lower endpoints of each group
are now joined in the upper half-plane above g=y, using the crosscuts,
first connections and paths in B. Distinct groups are disjoint, so
their endpoints cannot alternate. This proves noncrossing.

Choose a group with nonzero sum whose index interval from first to
last is minimal under inclusion. Such a group exists by the total
degree. Any other group with an index strictly inside that interval
lies wholly inside and has zero sum. Thus the chosen sum equals the
sum over a consecutive alternating interval and must be +1 or −1.

## 5. A forced second family of the complementary triangles

At every horizontal cut in D, the one-dimensional signed degree of H
restricted to U has absolute value one. Indeed its zeros there are
exactly W=1/2. Near those zeros W−1/2 is H multiplied by a continuous
positive function. No other W=1/2 points occur, and the edge values
give the degree. This inference uses the separated component of §3.
A single choice of a zero on each row would not supply it.

We next show that **ignoring U**, each sufficiently local class has
total H degree zero. We give details because here the varying diagonal
gap replaces the span, and the right vertex may be the middle one.

At an H zero record the order of the three parameters of B₀,C₀,Q*
in the short lift, and the three winding integers of the genuine
opposite arcs closed by straight chords as in §3 of the
[actual sign proof](2026-12-15-c4-actual-sign-parity.md). Write P
for the vertex with the middle parameter. These data are locally
constant on roots. If the index at P is different from 1, subdivide
the middle parameter using interior supporting contacts. If it is 1,
use exterior contacts. Use nested finite lists of each kind with mesh
tending to zero. Work sufficiently far inside a chart containing the
horizontal extent of U with a margin. First make the mesh small, so
that every relevant closed bin touching this extent, even with small
extra margins, lies in the chart.

At stage m take a positive upper gap eₘ<d small enough that at H
zeros for 0<g≤eₘ all three parameters are in a short interval and the
short arc has diameter less than every supporting radius of that stage.
Indeed the endpoints approach one another uniformly and the predicted
right vertex approaches both, so use uniform inverse continuity. These
strict bounds persist on sufficiently late smooth approximating
embeddings, uniformly for all these gaps, by uniform closeness to the
fixed embedding. Move the finitely many contacts to nearest points on
the approximants after shrinking the original disks to make the nearest
parameters unique on the original curve. As in the parent proof, the
new radii have a uniform lower bound and the centers stay on the
correct side. The [support winding test](2026-12-15-c4-paired-level.md)
excludes P at each cut of its own list. The test only requires the
angle at P to be nonobtuse. It allows a right angle here.

Fix a positive gap in that range. Localize the scalar degree in u by
order, full vector and middle bin, allowing both missing signs. Include
all roots with that label, even outside U. The full selection is compact
in the lifted interval since the bin is well inside it and all three
parameters are close. Its degree agrees on late approximants by the
same fixed-positive-cut comparison as in §4 of the parent proof.
Equivalently use winding to preserve the two sides at the ends of
isolating intervals and uniform closeness to preserve all root labels.
On one late smooth approximant let the gap decrease to zero. The
selections remain clopen over every compact positive gap interval, even
at squares, since we ignore the missing sign and U. At sufficiently
small gap no roots remain by uniform local graphs for that smooth
curve. The full degree is zero, as claimed.

Now subdivide the degree **inside U** by the same labels, initially
at one sufficiently small cut. There are only finitely many labels
there. At least one has odd degree. Each localized inside degree is
constant down to all smaller positive gaps, since H zeros cannot
meet the relative boundary G=0. At a sufficiently small cut for the
next stage subdivide the chosen bin and select an odd child. Continue
with the same order and vector. Each selected inside degree has its
exact negative outside U in the same bin, by the preceding vanishing.

On the outside H zeros the data W∈{0,1} and sign G are locally
constant. In each selected bin some pair of these labels has odd
outside degree. Pass to a subsequence on which that pair is fixed,
say (j,τ). This finite choice comes **after** selecting the nested
inside bins. Fixing it before subdivision could lose the odd child.
Both families now have nonzero degree in the same order and vector,
in the same shrinking bins, throughout the corresponding small gap
ranges. The outside sign τ need not differ from σ.

## 6. Boundary contact and ordering

Fix a selected bin from §5 and a compact positive gap interval
within its range. The product of the two one-dimensional H equations
on a row has odd localized degree on the selected pairs. Excision
over the gap interval and the component argument of §4 give a compact
connected family X of pairs over the full interval. One root is
inside U, the other outside with W=j. They cannot be the same
diagonal. Interpolate from the outside root to the inside root at
their common gap.

There is a connected compact family over **every pair** landing on
the relative boundary of U at exactly W=j. One cannot assume continuity
of a first or last crossing. Instead use on D the continuous test

    |W−j| − min(1/2, dist(·,U)).

At the outside H zero the distance is strictly positive since H
cannot vanish on the boundary. At the inside H zero the test is 1/2.
Every test zero has W=j and belongs to the closure of U. It cannot
belong to U. Apply [boundary_contact](../SquarePeg/BoundaryContact.lean).
The resulting third triangle has G=0 and H negative for j=0, positive
for j=1. Both its endpoint parameters lie strictly between those of
the two H triangles. The crossing of G can be tangential. No nonzero
local G degree is inferred from this test.

There is also a **four-triangle** version on the same gap range.
Keep the selected outside H zero. From it move horizontally toward
the outer line on which W=1−j. By
[root_projection](../SquarePeg/RootProjection.lean) a compact
connected family of intermediate W=1/2 points covers the entire
outside family, with each intermediate point strictly between the
chosen endpoints. These are H zeros in U. Use the preceding boundary
test from the outside triangle to that intermediate point and from
the outer line to the same intermediate point, pulling back over
the compact connected family successively. For the outer line use
a line slightly farther out within D, so its distance to U is
positive. In order from the original outside triangle the four
distinct diagonals now have

| Genuine coordinate | Other sign | W |
| --- | --- | --- |
| H | τ | j |
| G | negative if j=0, positive if j=1 | j |
| H | σ | 1/2 |
| G | positive if j=0, negative if j=1 | 1−j |

The increasing acute parameters of each diagonal are u and u+g.
Thus both columns of endpoint parameters are strictly ordered in
the direction of the sweep. This holds on the same connected family,
with positive minimum leg and positive minimum separation on every
fixed compact gap interval. This last inside H contact can differ
from the matched-class contact in the three-triangle version.

## 7. Keep the class in the ordered quartet

There is a stronger selection at **each fixed stage** of §5. Both H
triangles in the ordered quartet can have the same short order, full
winding vector and middle bin, still on a compact connected family
over every compact positive gap interval in the stage range. We
use the order of all the H crossings, including the ones outside U.
This argument does not give the same nested choice as §5.

Orient the horizontal coordinate from the W=0 line toward the W=1
line. The lines may be placed slightly farther out as in §6. At
the given stage include every bin of either list meeting the closed
interval between the lines enlarged by a small margin, with room for
the selected bins in the chart. Decrease the upper gap if necessary.
Then every H zero in U is included since its middle parameter is
uniformly close to u. Include **all** H zeros in the chart with
those bins, using the list prescribed by the middle index. There is
room on either end of the chart free of selected roots. Outside the
lines W stays at the corresponding endpoint value.

### Two crossing words

Use a letter for each coarse label (order, vector, bin). In the fine
alphabet also record membership in U, or, outside it, the pair
(W, sign G). At each fixed gap cover the selected roots in the
interiors of finitely many disjoint closed intervals, each containing
roots of only one fine label and no unselected roots. Choose endpoints
off H=0. This is possible by compactness and local constancy. For
example take a finite union of sufficiently small open intervals
covering the roots inside disjoint neighborhoods of the classes,
merge overlapping closures of the same class and use the resulting
closed intervals. Subdivide as needed so intervals containing inside
roots stay inside U and those containing outside roots stay off its
closure. Read them in order. For label a write the power

    a^d,   d = (sign H(end) − sign H(start))/2.

Omit zero powers. Reduce by deleting adjacent inverse letters.
Refinement inside an isolator gives powers of the same letter with
the same exponent sum. Two choices have a common refinement around
the roots, so the reduced word is well defined. The same isolators
work at nearby gaps by compactness on small closed gap intervals.
Both reduced words are therefore constant throughout the open
positive gap range, even if additional labels occur in cancelling
pairs. No zero set needs to be finite.

The **coarse word is empty**. As in §5, transfer the isolators at
one positive gap to a late smooth approximation with the moving
cuts. Compactness excludes new selected roots outside the intervals,
excludes wrong labels within them and preserves the signs at the
endpoints. The coarse word on that approximation is constant down
to the empty small-gap level. It ignores the missing point and so
also passes unchanged through squares. In particular forgetting the
fine labels on the reduced fine word gives a word reducing to empty.

### Find the required interval

Read the binary state given by W above or below 1/2, writing 1 above
and 0 below. It starts at 0 and ends at 1. On an inside letter the
state changes by d. On an outside letter the state stays at the
recorded j. This holds because every W=1/2 point is an included
inside H zero. The rules survive deletion of adjacent fine inverses.

Match the remaining letters by any full adjacent-inverse reduction
after forgetting the fine data. The pairs are noncrossing. Some
matched interval, **including its endpoints**, has positive net
state change with exactly one endpoint inside. Indeed the whole
word gains one. Split into the first pair with its interior and the
remainder. Descend to a part with positive gain. If the pair has
two inside endpoints their changes cancel, and if it has two outside
endpoints both changes vanish. In either case a positive gain on
the pair with its interior forces positive gain on the shorter
interior. This induction is [MatchedForest.positive_interval](../SquarePeg/MatchedInterval.lean).
As states are
binary the selected interval starts at 0 and ends at 1. An outside
first letter therefore has j=0 and an outside last letter has j=1.
In both cases the inside letter has exponent +1 and the outside
letter has exponent −1.
The two H labels agree after forgetting the fine data. In the
direction from the outside root toward the line W=1−j the inside
root now comes strictly between them.

### Realize the ordered letters on one connected family

A reduced word on each row alone would give no connected selection.
Use the tree of reduced words, where a step appends a generator or
its inverse and reduces. For an isolator of fine label a with prefix
word p before it, assign its roots the directed edge from q to qa,
where q=p if its initial H sign is negative and q=p a⁻¹ otherwise.
This includes the case d=0. Refining the isolator preserves this
edge for every root because successive sign changes there alternate
on that same edge. Common refinement and the simultaneous isolators
above make the assignment locally constant on the selected roots.

Take any ordered sublist of the edges in the reduced fine word,
recording edges in their positive generator orientations. They are
distinct since a reduced path in the tree never repeats an edge.
Localize the product of the scalar H equations to roots with these
edge assignments in strict increasing order. This is a compact
clopen selection over any compact positive gap interval in range.
Equality of two coordinates is excluded by distinct edges. Its
degree on a row is the sum, over ordered choices of the corresponding
isolators, of the products of their exponents, by excision and
product degree. Zero exponents contribute nothing. Deleting adjacent
inverses leaves the sum unchanged. Their edges coincide, so at most
one can be used, and those terms cancel in pairs. In the reduced
word exactly one term remains, of absolute value one.

Apply the component argument of §4 to the selected two edges. The
ordered H pair persists on a compact connected family covering the
gap interval. Apply the two boundary tests of §6 **directly to this
pair and the opposite line**, without substituting a new H zero.
This proves the claimed ordered quartet with both H labels retained.
Individual letters can have many representatives on a row. There is
no assertion of a continuous choice of representatives or of any
preassigned j. In fact one can track all surviving letters together,
including an inside letter of the odd bin from §5. It survives since
its inside exponent sum is odd. Refining the bins can separate two
letters that originally cancelled. Thus the mixed pair at a finer
stage need not be among the surviving letters of the earlier word,
and this does not fix a single winding vector across all stages.

## 8. A restriction on duplicated collapse labels

Independently, consider the third alternative of
[§9 of the sign count](2026-12-15-c4-actual-sign-parity.md) when
its second alternative fails. On the selected side (interior for
n_B≠1 and exterior otherwise), write Sᵣ for the set of parameters
with an open supporting disk of radius r. It is closed by compactness
of the directions and persistence of the side at the limiting center.
When forming the two refining lists **in advance**, include, over
all stages, a countable dense subset of the accumulation points of
each Sᵣ for positive rational r on the corresponding side. This is
possible with finite nested lists since every such point belongs
to Sᵣ. Retain the original mesh condition.

Then in the interior of the nondegenerate interval P of that
alternative, Sᵣ is locally finite for every fixed r>0. To see this,
take any listed internal cut p and the connected genuine set Y
approaching its two collapse labels. Every collapse point in its
closure lies over p since the second alternative fails. Choose a
small positive span threshold t below which b avoids both p and Sᵣ,
including equality at t. This follows from the cut and the uniform
support winding test. On the compact labelled closure of Y use the
function min(h/t,1) on genuine points with b<p and 1 on all other
genuine points. Extend it by 0 on the left label and 1 on the right
label. This is continuous by cut avoidance at small span and by
the refining labels at collapse. An open crossing gives a connected
set with b<p, covering 0<h<t. Its b projection contains a left
interval ending at p since collapse is possible only there. This
interval misses Sᵣ. Reversing left and right gives the same exclusion
on the right. Thus no listed internal cut can be an accumulation
point of Sᵣ. An accumulation point in the interior of P would also
be one for a smaller rational radius by shrinking disks, giving a
listed such point there by density.

In particular every supporting point in that interior admits a cone
of supporting directions. Shrink its disk by half for a unique
nearest point. All nearby centers have radii bounded below by one
quarter of the original radius and nearest parameters close to the
original one. Local finiteness makes the nearest parameter constant.
The inequalities for two distinct nearby normals then confine the
local curve to a cone of aperture strictly less than π. Indeed for
a contact at the origin and center c one has 2c·x≤|x|² on the curve.
The limiting unit directions belong to the two closed opposite
half-planes, whose common sector has aperture less than π. Enlarge
it slightly to cover a neighborhood. There is no uniform lower
bound on the radii of these disks as the supporting point varies.

## 9. Limits of the argument

All the above uses one curve and the fixed κ of §2. The physical
leg result and the ordered gap result are separate. Neither forces
equal gaps at matched leg, or a shared second endpoint. A zero of
both distances at positive gap is still missing. The contractions,
component selection, edge argument, scalar passages and boundary
selection have Lean proofs, as does the finite matching induction.
The Jordan application, smooth comparison, crossing words and degree
calculations remain paper-level. No estimate in the proof
bounds the half-disk radius below through shrinking localizations.
