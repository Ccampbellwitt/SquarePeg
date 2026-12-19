# Outermost jumps and the three long-gap connections

Assume square exclusion. Use the notation and sign conventions of
[the side comparison](2026-12-19-c4-side-jump.md). The following applies to two B→C-long parents with
p=q=x=y=t=0 and levels 0 and 1, lying in a common connected genuine
parent set with real lifts c<d<b<c+1. The two short triples have
c<d<b in their respective local charts. They need not lie near the
same parameter. For each of the three tests below take a short
positive-gap path in the lifted open strip, from the level-zero
chord to the level-one chord. In particular straight interpolation
works, with the gap bounded by the larger endpoint gap.

This is Degree's paper refinement, checked by Euclid. It orders the two
returns along the comparison. The [Lean proof](2026-12-19-c4-track-proof.md)
does not use this ordering.

## The filling argument

Use the first side prediction E on the path joining the two (c,d)
chords. At both ends E=P is exterior. On the connected lifted parent
set the same holds throughout, so the two lifted endpoints belong
to one component of the open set E exterior in the full open strip
of gaps between zero and one. This open component is path connected.
Close by any path in it. Fill this loop in the strip by convexity,
using a square parameter disk with the first path on its bottom
edge from left to right and the return on the other three edges.
The image of this particular disk is compact in the open strip.
No uniform size of this compactum across choices of endpoints
is needed.

Let r denote ρ(E) on the disk. Approximate uniformly by PL functions
strictly above r, converging uniformly to r, with no zero vertices
on finite triangulations respecting the four edges. For example
interpolate on a sufficiently fine mesh, add twice a positive
upper bound on the error, and perturb individual vertex values by
less than half that bound. For late approximants the three return
edges are strictly negative by compactness. The zero curves are
disjoint polygonal circles and simple arcs with paired endpoints
on the open bottom edge. This follows by joining the two crossing
points in each mixed triangle; boundary edge crossings change sign.
The intervals of paired bottom endpoints are nested or disjoint
by planar separation. Take the maximal intervals under inclusion.
They are disjoint and their complementary gaps, including both end
gaps, are negative throughout except at the endpoints. In fact no
zero of the approximant occurs in the open gaps and each maximal
interval contains an even number of crossings. The true r is
strictly negative even at the endpoints of these maximal intervals.

Along all complementary gaps the exterior integer h₁ is constant.
At the two ends of each maximal interval the following comparison
holds for all sufficiently late approximants simultaneously.
The cyclic order of the actual E hits in the limit is the same
at both ends, as is their h₁′. More precisely the endpoints admit
labels by replacing near-actual E by its Schoenflies projection onto
Γ. The projected order and the index at V of the projected E→U
arc closed by its chord are constant along each polygonal zero arc.
Indeed in a neighborhood of the compact true zero set these three
projected marks remain distinct and noncollinear. On true zeros
the index agrees with −h₁′ for positive order. For reverse order
use instead the U→E arc avoiding V, with the corresponding sign;
in either order the h₁′ difference of the two χ values on Γ plus
the angle correction is integral on actual hits and extends by
nearest integer near the true zero set. Thus one may simply use
this rounded extension for both orders. All the PL zero arcs
eventually lie in this neighborhood by compactness. At bottom
endpoints h₁ equals this common integer plus [e>v], using the
projected position in the short chart. This last statement is
uniform for each fixed disk: otherwise a subsequence converging
to a true bottom zero contradicts the exact jump formula and
local constancy on the closed exterior. The three short orders
are separated at every true bottom zero because the gap on this
fixed edge is strictly positive.

Now the binary value [h₁≥1] changes from 0 to 1. At least one
maximal interval has this positive change, since the complementary
gaps cannot change it. Its earlier endpoint must have e<u and the
later one e>v, both with h₁′=0. Indeed the correction changes
from zero to one, and the middle order u<e<v has reverse cyclic
order and cannot pair with e>v. Take a Hausdorff limit of these
individual polygonal zero arcs in the disk and convergent endpoints.
The limiting compact continuum of true zeros contains both endpoint
types; in particular the two endpoint path parameters are strictly
ordered, as their orders differ. The other prediction is nonzero
in signed distance throughout this continuum, so has a fixed sign.
The genuine ordered triangle (C,D,B)=(E,U,V) has K_B=0, where
K_B denotes the index at B of C→D closed by DC.

This argument deliberately uses the entire zero arcs rather than
assuming a boundary component of a closed nonnegative region is
path connected. A clopen degree comparison alone loses the pairing
order, since signed contributions on nested intervals may cancel.

## The other two tests

For F on (d,b) the return again has strictly exterior prediction.
Use the binary value [h₂≥0], also changing from 0 to 1. On a
paired arc h₂ equals the common h₂′ minus [f<u]. Hence its first
endpoint has f<u and the last f>v, both with h₂′=0 and positive
cyclic order. The resulting triangle is (C,D,B)=(U,V,F) and K_C=0.

For G on (c,b) the return uses G=P exterior. Apply [h≥0] from
the side comparison §5. Since h=h′−[g<a], the paired arc first has g<a
and last g>b, with h′=0 throughout the true continuum. Here
(C,D,B)=(B,G,A), K_B=0. The second bit [j≥1] independently gives
a pair of the same two orders with j′=0, or K_C=0. There is no
claim that the two G pairs agree. The argument needs no exclusion
of reverse-order triangles. The possible projected indices on a
compact filling all extend by the same rounded χ differences
on a neighborhood of the zero set.

## Limits on shrinking short paths

Now let the two original endpoints tend to collapse with limiting
real c parameters a and h respectively and h≤a. Assume the straight
paths above, or any paths in the short strip whose horizontal
coordinates approach the same nonincreasing schedule and whose
gaps tend uniformly to zero. Take subsequences for all the finitely
many resulting pairs. Write y for the horizontal limit of the
earlier paired endpoint and x for the later one, so h≤x≤y≤a.
The a priori width a−h is at most one by [the strip comparisons](2026-12-16-c4-projected-tips.md). Each
paired continuum is a compact connected set of genuine triangles,
not necessarily a subset of one fixed connected component as
the short paths vary. Choose lifted triples directly from the
disk strip, using the remaining vertex in the required positive
cyclic interval. Their limiting ends, in order along the path,
are as follows. These are limits of parameter triples, not of
positions in the plane.

    E pair    (y,y,y)        (x−1,x,x)
    F pair    (y,y,y+1)      (x,x,x)
    G pair    (y,y+1,y+1)    (x,x,x+1)

For example on E use d=u,b=v, c in (b−1,d). On G use c at the
larger chord parameter and b at the smaller plus one.

### Why comparisons still work for varying compact stages

Use the seam construction in [the access proof](2026-12-16-c4-projected-tips.md), allowing two projected
colors either of which may now consist of a sequence of compact
connected stages with two specified witnesses on each. Assume their
closures relative to the open strip are disjoint. All horizontal
coordinates are uniformly bounded after the above normalizations.
Indeed on each of the two possible missing signs the side test at
(C,D) is a constant unit vector, either (−1,0) or (1,0). The lift
and clopen-tail argument in [the exterior degree argument](2026-12-16-c4-exterior-vector.md) §2 and [the acute calculation](2026-12-16-c4-acute-exposure.md)
therefore gives a globally bounded c lift on each sign. On a connected
stage the lift in the table differs by a constant integer bounded
uniformly from the prescribed witnesses. The finite small-collar
partitions in [the access proof](2026-12-16-c4-projected-tips.md) use only actual triangles and apply here.

Choose the disjoint relative open neighborhoods and horizontal
monochromatic links of the access proof for the two relative closures.
For each stage connect its witnesses by a path in its own open
neighborhood. When the ends go to opposite gap boundaries, choose
as anchor a point of that path at gap 1/2. For the same boundary
with distinct limiting horizontal positions the path must exit a
fixed thin collar, by the uniform smallness of connected subsets
there. Thus an anchor off a fixed thinner collar again exists.
For each of the two tails from that anchor to its witnesses stabilize
the monochromatic runs of the last seam hits by a common diagonal
subsequence. Start with one sufficiently late central path between
the two stabilized initial runs. Append the successive segments
between last hits from later paths at deeper seams using the links
to join within each stabilized run. Each appended segment and link
approaches its prescribed endpoint by the collar bound. The result
is a path between the two precise limiting endpoints disjoint in the
open strip from the other color's construction. Thus interlacing
again contradicts disjointness. There is no assumption that the
stages are nested or even that their union is connected.

### Consequences

For E compare CB to its transpose. In bottom,top horizontal coordinates
these are (y,x−1) and (x,y). For F they are (x,y) and (y+1,x).
For G compare CD to DB; the two pairs are (x,y) and (y+1,x).
They are disjoint even on relative closures by the two ordered-side
exclusions in [the access proof](2026-12-16-c4-projected-tips.md), irrespective of the missing sign.
When y>x their horizontal differences straddle zero strictly, an
impossibility. Thus each type has x=y.

The common coordinate of each pair must be a or h. If h<x<a,
the CB crossing for E or F interlaces the transpose of the
original CB return to gap zero, using the integer translate which
places its gap-one ends around the crossing. For G use CD against
the original DB return to gap zero instead. These comparisons use
only the original connected family, which need not itself be a
nested exhaustion (the fixed connected image has paths in the
chosen open neighborhood).

For each type the limiting x is unique modulo one over all such
approaches: compare CB with transpose CB from a different sequence
of the same type, or CD against DB for G. At two noncongruent
positions the endpoint differences differ by exactly one, and so
strictly straddle an integer. This applies also across the two
choices of bit for G. Moreover the E and F positions must coincide
modulo one. The CD crossing for E at position x has bottom and
top x,x−1, while the DB crossing for F at position z has both
ends z. If the two positions are incongruent the same contradiction
applies.

If instead G has position z incongruent to the E and F position x,
the G and E families must have a common genuine limit in relative
closures: compare their CD projections (z,z) and (x,x−1).
Likewise compare the G and F projections DB, respectively (z+1,z)
and (x,x). In both comparisons take any sequences of stages of the
two respective types, allowing integer translates. An intersection
of relative closures in a single projected chart uniquely determines
the genuine triangle, because the two ordered marks determine the
remaining square positions and square exclusion keeps the missing
point off Γ. Applying the argument after both sequences are restricted
to constant signs and actual-index labels forces equality of these
labels whenever such restrictions exist. Even without a preliminary
bound on the integer labels, a sequence escaping to infinity cannot
participate in such a comparison: take subsequences where a given
integer diverges in absolute value, contradicting the common genuine
limit with its locally constant finite value. The finite actual
indices therefore agree, with K_B=0 forced by E and K_C=0 by F,
hence k_D=0. A common genuine limit does not on its own supply
intersection at a specified finite stage.

All assertions concern ordered short-path parents and their genuine
partners. They do not preclude a single common collapsed endpoint
or determine the missing sign in the coincident case.

### Actual indices vanish even at a common tip

There is an independent support reading, observed by the dual
diagonal reviewer. On any E sequence with x=y, the c interval
between the two witness values converges to [x−1,x]. Thus each
fixed support mark distinct from the tip occurs as C on all
sufficiently late connected stages. This gives K_C=0, since
D→B and its closing segment lie in a closed half-plane from C.
The other acute index K_B is already zero, hence k_D=0 by the
index sum. For F use b, between readings tending to x+1 and x,
to get K_B=0 in addition to K_C=0. For G use d, between readings
tending to x+1 and x, to obtain k_D=0. Either of its two threshold
constructions fixes one remaining index at zero, and the sum
fixes the other. These statements use only actual marks.
