# One contact family on arbitrarily many collars

**Conditional paper argument.** See [the formal scope](2026-12-19-c4-radial-proof.md)
for the part checked in Lean.

These refinements of [side-jump](2026-12-19-c4-side-jump.md) §§7–8 and [both-shell](2026-12-19-c4-both-shell.md) use connected
tails in the short chart. See [separate-transfer](2026-12-19-c4-separate-transfer.md) §1 for a replacement
using positive cuts.

## 1. A compact clopen argument

Take nested compact metric spaces Z₁⊂Z₂⊂⋯, and integer additive
weights μ_n on their clopens, with nonzero total, satisfying

    μ_{n+1}(U)=μ_n(U∩Z_n)     for each clopen U of Z_{n+1}.

Call a component K of Z_n supported if every clopen neighborhood
of K contains a clopen subset of nonzero weight. The subset need
not contain K. Supported components meet every closed set F⊂Z_n
which every nonzero clopen must meet: otherwise separate the
component from F by a clopen and use the definition.

There exist nested supported components K_n⊂K_{n+1}. Indeed let
S_n be the set of points on supported components. It is closed
and saturated by components. Each compact clopen set missing
S_n has weight zero, even on all its clopen subsets: a finite
cover by clopens having only zero-weight subclopens can be
disjointized. In particular S_n is nonempty. Every supported
component at stage n+1 meets S_n; otherwise separate it from
that compact set by a clopen and apply compatibility. For each
finite N choose a point on a supported component at level N,
then recursively points of S_n on the next chosen component.
The relation of belonging to one component of a compact metric
space is closed, by compact quasicomponent separation. Passing
to a diagonal subsequence gives the required infinite chain.
Their union is connected. This argument avoids assigning a
degree to a component which might not be open.

## 2. One family for an entire row of side-jump

Use side-jump §7. In addition to the global avoiding hypothesis,
suppose the high endpoints can all be connected to each other in
the required open sector *within one fixed short convex chart*,
and likewise for the low endpoints. It is enough that each side
be taken from a connected tail of the corresponding genuine
parents in this chart, since the connected image lies in a single
component of the open sector. The high and low endpoints still
have to be connected in the same lifted open sector in the full
strip. Take successive local comparison paths in this chart,
with chart diameters of the individual comparisons tending to
zero about the same lifted tip.

Fix one row and choose its trigger class as in side-jump. Take a
nested compact convex exhaustion of the full strip so that stage n
contains the first n comparisons, a global avoiding path for each,
and the local same-side connections through n, all in its interior.
This is possible since only finitely many compact paths are required
at any step. Write Z_n for the zero set in this compact domain
restricted to positive order and the required vanishing actual index
(and optionally the missing sign, provided the initial trigger degree
on that sign is nonzero). These restrictions are clopen among the
zeros. On a clopen part U of Z_n take as weight the scalar degree on
the **trigger portion** of U on comparison 1. Total weight is nonzero.

This weight agrees with the analogous degree on each comparison
through n. Indeed concatenate local same-side connections to identify
the ends of two comparisons; these added paths have no zeros.
Homotope the paths in the intersection of the compact convex domain
with the short chart. On its zero set the trigger/nontrigger
distinction is clopen, so degree is constant. This uses the order
and the fixed acute index exactly as in side-jump. Without restricting
to triggers, the degree on U is zero on every comparison by the
global avoiding path and homotopy in the full convex domain.
Thus every nonzero-weight clopen meets both local types on every
one of the first n comparisons. These are compact test sets. The
weights are compatible by using the same comparison 1 throughout.

Section 1 yields nested genuine compact connected families meeting
both types at all stages through n, with one connected union
approaching both specified limiting triples. All three actual
indices vanish on this union by the support argument in side-jump
§8. The missing sign is fixed. This is stronger than taking a
Hausdorff limit of connected subsets through the collapsed point;
no collapsed point is used to join the genuine parts.

## 3. One active type for the whole exact scale interval

Use the connected parent tails and gauge Q of both-shell. Choose
one parent point from each tail and the fixed straight comparison
between them inside the open short triangle. Set d₀ to the positive
minimum of Q along it. Use compact convex triangular subdomains
T_n increasing to the open triangle with this comparison in the
interior of T₁. Write Z_n for the entire active contact set inside
T_n. Use the [jump-record](2026-12-19-c4-jump-record.md) weight along the fixed comparison, now
localized over clopens of Z_n. The total is one, and compatibility
is immediate. Recall the weight is the sum of scalar degrees times
the exterior-bit minus interior-bit factors on the two types of
predictions. It is invariant under paths in T_n joining the two
fixed points: the compact active set is separated from all
nonactive contacts on each prediction and from contacts on the
other prediction. Homotopy in the convex triangle and local
excision prove the assertion, including when an endpoint has
a nonactive contact. Appending paths avoiding the active locus
does not alter any of these weights.

Take the nested supported components K_n of §1. The union has
one fixed active type, one fixed actual prediction and one fixed
missing sign. For each 0<d<d₀ use the rectangle crossing in
both-shell, including the two paths in the opposite off-active
regions. Its image lies in the interior of some T_n. We show that
K_n has an active hit at Q=d where one of the corresponding radial
extrema fails. It suffices to give the proof for earlier hits,
which use horizontal slices. For later ones use vertical slices.

Suppose both extrema held on K_n at level d. Denote by L the
connected compact level crossing from the rectangle. Every point
of L off K_n has a small open convex neighborhood missing K_n.
For each point of L on K_n take an open rectangle as follows.
Follow the horizontal interval in K_n at level d containing the
point, toward the diagonal until it ends. The level stays a
positive distance from the diagonal. To avoid any artificial
boundary of T_n, first enlarge n, if necessary, so every
horizontal segment from a point of L toward the diagonal up to
its last point of level d stays inside T_n, and likewise vertically.
This is possible by compactness of L inside the open triangle
and uniform smallness of Q near the diagonal. Use the enlarged
K_n from the outset. As in both-shell the interval has a thin
open rectangle in the interior of T_n where Q depends only on b.
Extend just beyond its right end to a vertical line missing K_n
within the rectangle, shrinking the vertical width as needed.
Indeed points past the end arbitrarily close and outside K_n
exist because the level persists horizontally there.

In this rectangle any two points of L can be joined by horizontal
segments on level d to the selected vertical line and a segment
there missing K_n. In the neighborhoods disjoint from K_n use
straight joins. Compact connectedness gives a finite chain of
such joins from one end of L to the other: use overlapping open
sets on L and choose intermediate points in their overlaps on L.
The resulting polygonal path can be appended to the fixed endpoints
by the two off-active paths used for the rectangle, giving a test
of the same weight. Every encounter with K_n occurs locally on
a horizontal portion of this path at level d. This includes the
chain vertices: a vertex in K_n must have horizontal segments
on both sides. At every such encounter the relevant scalar
residual has only one weak sign in a time neighborhood by the
inward disk argument. All zeros in that neighborhood are active
of the same clopen type, after shrinking if needed.

Here is the isolation detail in the presence of intervals of
zeros. The preimage of K_n on this path is compact. Each of its
connected components is a closed interval or a point, away from
the end times. It is a component of the full zero set of the
relevant prediction: a connected zero interval touching K_n is
entirely active by clopenness and belongs to K_n by connectedness.
For a nontrivial zero interval the chosen radial disk side is
constant along it. Indeed b is fixed there, and the local extrema
make the radius locally constant. Balls about successive hits give
the same disk side by restriction. Thus each zero component under
consideration has an open time neighborhood with a single weak
sign, where all contacts are of its active type. Choose nonzero
endpoints close to either end inside such a neighborhood. A finite
subcover of the preimage of K_n by these intervals suffices.
Subdivide at all their endpoints, which are noncontacts. On each
resulting subinterval within the cover every localized scalar
degree is zero, since the residual has only one weak sign there
(use excision into intervals with nonzero endpoints). The other
prediction has no contacts there.

The compact image of the remaining times misses K_n. Hence there
is a clopen neighborhood of K_n in Z_n disjoint from that image.
On every subclopen the weight tested by this new path is zero,
contradicting support. This proves the claim.

Consequently **one nested connected genuine active family** has
radially nonextremal witnesses at every sufficiently small exact
full running radius. In the interior-sign case every such witness
admits W as in both-shell and the simultaneous strict retreats.
A single connected family of W projecting onto the active union
can also be obtained: on the compact W spaces over K_n use as
weight the signed ray degree of a clopen over a fixed base point
of K₁. This is compatible in n and constant over each K_n by
fiber excision. Every supported component projects onto K_n
since nonzero clopens meet every fiber. Apply §1 once more.

## 4. Filtering the active type by all integer levels

Assume also that the two parent points, in their specified lifts,
belong to one connected set of genuine positive exterior parents.
As before each level has a connected tail in the short chart
leading to its given parent point. Use the low-to-high comparison
of short diagonals, with G exterior and H the actual middle point
at both ends, and the endpoint chart data of jump-record. For
each integer m use the sector bit

    [(h,j)=(m−1,m)] [s−r=0],

with primes on the interior. Its weighted active count (exterior
bit minus interior bit, times signed distance degree) is

    [m=0]−[m=1].

For every m the argument of §3 applies to any collection of
clopen types with nonzero total weight. A nonzero total for
the types with the other prediction exterior therefore gives
one connected active family at all small exact radial scales,
with that exterior sign.

Suppose those exterior totals vanish for every m. We compute
the remaining two terms on the same fixed local comparison.
The following global cancellations also hold separately on
clopen restrictions of compact filling zero sets whenever their
defining labels persist globally.

**H actual, G interior.** In the full strip restrict to H actual
with reversed cyclic order, that is, H not on the positive open
arc from A to B. This is a clopen restriction of the H zeros.
The connected parent projection has H actual in the other order.
Hence the endpoints can be joined in the full strip avoiding
the entire reversed H set, by taking its open complement. Homotope
to that path as in §2. The weighted jump coefficient on the local
reverse contacts with G interior is

    [(h′,j′)=(m−1,m)] ( [1+s′−r′=0] − [s′−r′=0] ).

Indeed either outside position adds one to the difference when
passing from interior to exterior readings. Every term on the
right extends as a locally constant integer on the restricted
genuine global zeros: the interior formulas at G and at the
actual H use exact direction identities with no nearest-integer
step. All H zeros of this cyclic order on the short comparison
are outside contacts. The signed degree on each clopen label is
zero by the avoiding homotopy. Thus the whole term is zero.

**G actual, H interior.** Restrict to G actual with positive
triangle order, corresponding to the two outside positions.
The avoiding path here is in G exterior. The same homotopy
shows the signed degree on any fixed tuple of the global labels
(h′,j′,r′,s′) is zero. These are again exact interior formulas at
the actual G and the interior H. In the weight only s′−r′=0
contributes. On that restriction the subtracted interior bit
[(h′,j′)=(m−1,m)] therefore contributes zero overall. The added
exterior bit is one exactly at

    earlier G with (h′,j′)=(m,m), or
    later   G with (h′,j′)=(m−1,m−1).

Let J_m denote the signed degree of the earlier hits with
(h′,j′)=(m,m), s′−r′=0 and H interior, including the stated
positive order. The later hits with the same labels have degree
−J_m. We obtain

    J_m−J_{m−1} = [m=0]−[m=1].

Only finitely many J_m occur on a fixed comparison by compactness.
Consequently J₀=1 and all others vanish.

**The interior alternative.** The J₀ class consists of active
earlier G hits for the original sector bit. Its local supported
components from §3 realize radial failure on every sufficiently
small exact full running radius. Also §2 applies to that precise
class, since on its global positive-order zeros every restriction
except the local earlier-versus-later choice is clopen. It gives
one genuine connected family with limits of both long-gap types
from the G row, H interior, all three actual indices zero, and

    ind(positive arc A→B closed by BA, H) = 1+s′−r′ = 1.

This identity follows from the angular change about H along the
positive arc and the final closing segment, as in jump-record;
it holds throughout the global family. The ray-degree proof
therefore supplies actual W in the open A→B arc beyond H from
G throughout that family, and §1 supplies one nested connected
marked union projecting onto the whole family. In the global G
row, write C′=B, D′=G, B′=A. The B′→C′ gap collapses to zero
at both witness sequences. Thus the D′→W gap tends to zero and
one respectively and the D′W segments cover the entire Jordan
interior by the corrected bearing test. Their lengths exceed the
diameter of the right triangle, |B′−C′|.

The same global supported union can itself be required to have
the exact-scale witnesses. To see this apply the §3 polygonal
rerouting directly to the supported **global** components of §2.
At a chosen level use a stage so large that the original comparison,
the connecting paths in the short chart, the whole rectangle and
the required horizontal slides all lie inside its compact domain.
Use as the local test only earlier hits of the global J₀ class.
Their restriction in the short chart is clopen among contacts,
and localized weight along any path there is the signed degree
of precisely these earlier contacts on the corresponding global
clopen, by local homotopy invariance. In the rerouting argument
replace the component by its intersection with the earlier part
in the short chart. On every compact subdomain used by the
argument this intersection is closed and separated from the
other contact types. A horizontal interval followed toward the
diagonal stays in the same earlier part while its level and
component persist. In isolating clopens at the end, ignore all
later hits: the compact set to avoid is the image of the remaining
times **restricted to earlier contacts in the global class**,
which is disjoint from the selected global component. Vanishing
of the resulting local weights contradicts its global support,
just as before. Thus the same connected union with macroscopic
readings has the radial witnesses, with W above them too. This
does not assert that its restriction to the small chart stays
connected.
