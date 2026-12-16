# A second ordered contact on the same missing side

Use a compact connected family of genuine positive triples of
[the positive-order selector](2026-12-16-c4-exterior-positive.md) §5. Normalize P=0, C=1, D=1+i, B=i as there.
No assumption is made that the actual arc D to B intersects
PC transversely. Write x for the signed label in that section.

If x is not 0 or −1, a compact connected marked family over all
the parents has genuine contacts Y,X on open PC, in order

    P,Y,X,C

along that segment. X lies on the positive open arc D to B,
and Y on the complementary open arc B to D. Thus Y lies either
strictly on B to C or strictly on C to D, one fixed choice
throughout the marked family. The order on Γ and the order on
the segment are separate assertions. No first-hit selection
is needed. The reflected result uses y and PB because reflection and
reversal together preserve the signed label, since both reverse
the orientation entering the index.

## Ordered degree

Use four real variables, the parameters of X and Y on their
respective arcs and the two segment parameters with the parameter
of Y strictly smaller. Test against the two complex equations
identifying the marked points with their segment positions.
Choose product orientation for exit at X and entry at Y. More
explicitly on an oriented arc w and increasing segment parameter
s take residual w(t)−s with variable order (t,s) for X, and
the reversed variable order for Y. At an upward transverse hit
the determinant in (t,s) is positive. This is an exit because
the positive Jordan domain lies to the left of the arc.

All boundaries are protected. The arc endpoints B,D are off
the segment, P is exterior, and X cannot equal C. Since Y
precedes X it cannot escape at C either. A merger X=Y would
require one of the shared arc endpoints. These checks apply
on the closure and are uniform on compact parent sets.

The integer degree is

    x(x+1)/2.

For a fixed parent approximate the positive Jordan embedding
uniformly in parameter by an oriented polygonal Jordan curve
transverse to PC, keeping the segment fixed. One may use the
usual smooth Jordan approximation followed by sufficiently fine
polygonal interpolation and a small generic perturbation. Keep
the parameter intervals fixed. Their images at the ends only
need to remain off PC. The ordered degree persists by boundary
separation, including under straight interpolation of the tested
arcs. P remains exterior by winding invariance.

List the hits of the approximating D-to-B arc along the segment
in increasing order. Write a_j=1 for exits and −1 for entries.
Then Σa_j=x. Indeed close the approximating arc by the short
straight segment between its actual endpoints, still disjoint
from PC. The winding about P minus that about C counts upward
intersections positively, since moving from left to right across
the oriented loop decreases the index by one. This winding
difference is unchanged by approximation. For example the
upward crossing in [the polygon example](2026-12-16-c4-ordered-six-model.md) has x=1.

Immediately before hit j the entry count minus exit count on
the entire boundary since leaving P is (1+a_j)/2, the inside
indicator. Therefore the entry count minus exit count on the
complementary arc before that hit is

    (1+a_j)/2 + Σ_{i<j} a_i.

Multiplying by a_j and summing gives (Σa_j+Σa_j²)/2 plus
Σ_{i<j} a_i a_j, as claimed. The computation allows arbitrary
additional hits on either portion.

## Selection and scope

The same nonzero signed degree holds over the connected parent
space. Localized degrees of clopen pieces are locally constant
by compact isolation. A component must project onto the whole
space, since otherwise a finite disjoint clopen refinement by
pieces each missing a fiber gives zero total. For a nested
exhaustion by compact connected parents use the descending
clopen refinement of the positive-order selector §6, retaining nonzero
integer weight rather than odd weight. Each nonzero piece
projects onto every parent at that stage. The conclusion
persists on the nested union.

In the polygon of the polygon example, besides X=1/2 the segment
has an earlier hit on the edge from (.42,.02) to (−.9,−.82).
Its abscissa is 68/175 and it is an entry on B to C.
These positions persist in both stem models. The second
contact does not itself force the fourth vertex P to be on Γ.
When x=−1, a single entry on D to B is consistent with this
calculation, and the argument does not force a second contact.

## Genuine interior points throughout the marked family

A different scalar degree avoids the exception x=−1. Write A for
the closed positive D-to-B arc, E for the complementary closed
B-to-D arc through C. Let z=P+t(C−P), 0≤t≤1, in physical
coordinates. On the open set of parameters with z in the bounded
Jordan domain Ω impose

    H(z) = dist(z,E) − λ dist(z,A) = 0

for any λ>0. The scalar degree is exactly x. This holds also
for any continuously varying test strictly positive on the
A contacts along PC and strictly negative on the E contacts.
Neither shared endpoint D,B can belong to PC. Since P is exterior
and C is on E, the scalar roots in Ω stay uniformly away from
the boundary and from both parameter ends on any compact family
of genuine parents and any compact positive λ interval. The arc
distances vary continuously because the actual ordered endpoints
vary and the resulting closed arcs vary in Hausdorff distance.

For clarity, take a fixed parent. The boundary parameters where
z lies on Γ are disjoint compact sets for the two colors. Choose
finitely many open intervals on the parameter line covering
these sets, with disjoint closures and endpoints off the two
sets, so H has one strict sign on the closure of each interval
intersected with [0,1]. Use a final interval containing 1.
In each complementary interval the inside indicator is constant.
The degree is the sum over the inside intervals of half the
change of sign of H, using their two endpoints. This computation
is unchanged if Γ is replaced by a sufficiently close positively
oriented polygonal Jordan approximation transverse to PC,
leaving H fixed. Indeed outside the open intervals the inside
indicators persist by winding, all perturbed boundary contacts
stay in intervals of the correct sign by compactness, and
inside those intervals the test cannot vanish. The approximating
point C need not be on PC. For the transverse computation each
inside interval of PC contributes +1 for an exit through A and
−1 for an entry through A, adding both contributions if needed.
An inside interval ending at 1 has negative terminal sign and
no exit contribution. The sum is exactly the signed label x,
by the same winding calculation as for the ordered pair.

Consequently for x nonzero, on any compact connected genuine
parent set, and jointly over any compact positive interval of
ratios, a single compact connected marked set covers the whole
product. This follows by clopen separation as above, localizing
the scalar degree in the open set with z interior. It also
applies jointly to two sides if both labels are nonzero, by
the product of the two scalar tests. The nested clopen argument
applies to an exhaustion by products. If the ratio range is
allowed to increase to all positive numbers, limits over any
fixed genuine parent at ratios tending to zero have z on E
(possibly C), and at ratios tending to infinity on A. There is
no assertion that the full fiber over every parent is connected.

At λ=1 the disk with center z and radius r=dist(z,Γ) is
contained in the closed Jordan domain, with open disk in Ω.
It has genuine contacts on both A and E. They are distinct
and are not B or D, since |z−C|<L and |z−B|,|z−D|≥L,
where L=|C−P|. Moreover

    0 < r ≤ (1−t)L,      r < tL.

The latter inequality follows from P being strictly exterior.
The contacts are less than L apart since 2r<L. These are
medial axis centers, with no continuous choice of nearest
contacts required. The point z lies in the interior of a
straight subinterval of PC in Ω, but this proof does not
identify the endpoints of that interval with nearest contacts.

## Layer selection and a genuine contact on the opposite side

There is a stronger simultaneous choice for x different from
0 and −1. In addition to Y and X as above there is a contact
Z on **open BD**, on the actual subarc from Y to C avoiding B and D.
It is on the B-to-C or the C-to-D arc according to the location
of Y. This yields six distinct actual contacts C,D,B,X,Y,Z.
The same clopen and nested selection applies to these marked
families. The argument also refines the interior point selection.

Write k(w) for the index of A closed by straight BD about w,
and let j(w)=k(w)−k(C). Then j(P)=x and j(C)=0. For each
nonzero integer s put

    ε_s = 1_{x≥s} − 1_{0≥s}.

The entry degree of Y on E against open PC restricted to
j(Y)=s equals ε_s. Indeed A and BD are disjoint from possible
Y on PC except that a limiting question could arise at C.
But C is off A and BD and j vanishes on a neighborhood of C.
Thus every specified nonzero layer is compactly isolated,
uniformly on compact parent sets.

For a transverse polygonal approximation as above, consider the
indicator of being inside the approximate Jordan disk with
j=s, along the oriented segment PC. Use the approximating A
closed by the approximating chord and subtract its index at
the original C. This indicator starts and ends at zero.
Crossings of E change it by the entry sign on the stated
layer. At an exit through A from the interior at layer s, the
index drops from s to s−1. At an entry into the interior at
layer s it increases from s−1 to s. No other A crossings
change the indicator. The net number of drops across this
threshold is ε_s, proving the formula. For passage to the
original curve, the E contacts on PC form a compact set
disjoint from A and BD, since B and D are off PC. On a
neighborhood of that compact set the labels are preserved
by all sufficiently close approximations, by winding
invariance. No nonzero selected layer can escape through C.
This proves the degree claim without any finiteness
assumption on the original intersections.

At any such Y, the signed exit degree of X on A against
open YC is s, by the index difference. Also the signed
intersection degree of the actual arc from Y to C avoiding
B,D against open BD is s up to a fixed orientation sign.
Indeed its endpoints are off BD, and it misses A entirely.
In the difference map for this arc and the loop defining k,
the total degree is the difference of the two endpoint
indices up to sign. Only the straight BD piece contributes.
Equivalently approximate the arc transversely to BD while
preserving its separation from A. The changes of k occur
exactly at those crossings. This proves the second assertion
even if the actual intersections are not isolated.

Choose s=1 for positive x and s=−1 for x≤−2. First select
a connected family of Y using ε_s, then apply the two
independent scalar or planar degree tests for X and Z on
this family. Nonzero degrees on both rows give the indicated
simultaneous selection. Parameter endpoints are protected
on both tests, including on compact closures. For x=−1 the
only nonzero ε_s is at s=0, for which Y may escape at C.

In the interior point selection the same layer count applies
even to s=0. On any interval of PC inside Ω the index j is
constant. The degree on that interval is the contribution of
its A ends, so the degree on layer s is ε_s. This computation
passes to the original by the same boundary avoidance as for
the unrestricted interior degree. On the compact interior
test zeros the index is defined and stable, and the test
does not vanish at any boundary hit. In particular for x≠0
the medial selection can use any layer with ε_s nonzero.
When s≠0 every nearest E mark V there also satisfies j(V)=s.
Indeed z to V misses BD by |z−V|≤|z−C|<L and misses A by the
open disk and the strict exclusion of B,D as nearest marks.
The subarc V to C avoiding B,D likewise hits open BD.

## A further mark in the same test

The Y-to-C arc test against BD can also use BP followed by PD.
Indeed the triangular homotopy is disjoint from Y and C because
in the normalized frame the entire triangle lies on or above
the diagonal through P and D. Its test endpoints B,D miss the
actual arc. The total degree is unchanged. P is exterior, so it
splits into the two degrees on the open segments BP and PD.
For s=1 or −1 one summand is odd. Select that summand on a
connected marked family with Y fixed as a mark. It remains odd
by compact isolation. Adjoin the new incidence by the same
fiber argument. The new genuine mark is distinct from all six
previous ones, since these open segments miss open PC and
open BD and all named vertices. No contact at P is asserted.

For each fixed marked parent with Y as above, a whole subarc
of the indicated actual Y-to-C arc lies inside the closed
triangle BPD and joins open BD to open BP or open PD. In fact
move the break of the broken segment continuously from the
midpoint of BD to P. The intersection degree stays nonzero.
The clopen argument gives a connected compact set of
intersections covering the break parameter. Its projection
to the tested curve parameter is an interval, all of whose
points map into the triangle. The two required boundary hits
belong to that interval. This does not identify the interval
between arbitrary prior choices of the two hits.

## Outside extensions, including the exceptional layer

For x nonzero one always gets an additional genuine mark on
an outside extension of PC. If k(P) is nonzero, the open ray
from P directly away from C has nonzero signed intersection
with A. It also has nonzero signed intersection with E, since
closing E by DB gives index −k(P) at the exterior point P.
These two new marks are necessarily different. If k(C) is
nonzero, the open ray beyond C away from P has nonzero signed
intersection with A. At least one alternative holds because
k(P)−k(C)=x. Each uses a ray missing the entire closing segment
and starting off the tested arc. The integers are locally
constant in the genuine parent space. All ray selections can
therefore be imposed by products of signed degrees jointly
with the preceding tests on compact connected parents. Although
these contacts are collinear with the missing side, they need
not tend to its collapse point when the side length tends to zero.
