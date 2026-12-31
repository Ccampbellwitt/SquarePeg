# All-gap charge and a genuinely distinct shrinking point

**Paper theorem and exact model certificate.** The unrestricted
Square Peg conjecture remains open. This removes a specific
same-point gap-switch obstruction for the exact negative-pitch
180° germ and gives a model-free criterion for doing so elsewhere.

Use geometric labels A,B,C, C=A+i(B-A), Q=B+C-A and s=|B-A|.
In a parametrization of the fixed geometric cyclic order put
a<b<c<a+1, r=c-a. As in
[observer-markers](observer-markers.md), the selected triple
has a fixed prediction sign, order, true-observer vector n,
and, if marked, a fixed clopen choice of marker type, winding
class or scalar levels. All degrees below are relative to this
selection. Assume square exclusion. We use ordinary geometric
localized degree at positive side and its product/continuation
properties on paper, with the [fixed-gap endpoint
comparison](endpoint-degree.md) now available.

## 1. Protect a true-observer cut at both gap ends

If a true observer T has absolute opposite-arc turn at least
270°, every fixed exterior tangent disk at T excludes all
sufficiently small selected triples, independently of which
vertex is middle in the small physical parameter arc.

Indeed let the disk touch T and have center O, radius D.
For any V near T outside that open disk,
2(V-T)·(O-T)≤|V-T|². The possible directions to points within
distance η<D from T have a common angular branch of width
at most π+2 arcsin(η/(2D))<4π/3. The two other true vertices are
within √2s from T. Join them by the image of a straight segment
in a disk-homeomorphism chart of the closed Jordan domain. The
open part is interior, misses T and the exterior disk, and the
whole path tends uniformly to T as both endpoints tend to T.
On this path the sector lift agrees with the single argument
lift about T on the closed domain minus T, up to an additive
constant. The opposite-arc turn therefore has modulus below
240°, contradiction. This does not require the opposite arc
itself to be short or to remain in the ball about T. It also
does not assume a tangent at T.

For reverse geometric order, a nonzero winding integer n_T
(in the positive-boundary opposite-arc convention) gives such
a turn: the residual straight angles are 90° or 45° and the
integer contribution is -360° n_T. The same applies whenever
the corresponding true-observer turn has modulus≥270°.
Exterior tangent points are dense. Endpoints of any fixed
finite list of cells cut at them are therefore empty for all
small enough positive side in this selected class, at BOTH
ends of r. The small-side thresholds may depend on the cuts.

## 2. All-gap charge is the difference of the two gap-end charges

Fix a closed parameter cell J with endpoints of the preceding
kind for a protected true observer T. In the side slice s=ell
allow ALL cyclic gaps, imposing T∈J. Define D_J(ell) as the
localized degree of the base equations together with s-ell
(and the marker equations if retained). The positive-size
zero sets are compact: injectivity excludes every true
collision when ell stays positive, Q cannot hit the curve,
and an opposite-arc mark cannot equal an endpoint or T or Q.
For every sufficiently small ell the two cell cuts miss all
selected roots, so this degree stabilizes. Write the integer
as D_J in a consistently oriented chart.

Here is an equivalent expression in gap degrees. For fixed
0<r<1, let d_J(r) be the localized base (or marked) degree
in the two remaining base coordinates (plus marker
coordinates). At r close to either 0 or 1 the physical
side tends uniformly to zero, since A,C are genuine
and adjacent vertices of the right-isosceles triangle;
all roots have the prescribed right-angle relation.
The fixed T cuts are empty there by §1, so the two
limiting local gap degrees d_J^0 and d_J^1 stabilize.

Fix δ>0 sufficiently small that both such collars are
guarded. The minimum side on δ≤r≤1-δ is positive by
compactness and injectivity of A,C; for small ell all
physical-side roots lie in the two collars. On the
low collar choose r_->0 so all sides at r_- are less
than ell and all sides at r=δ are greater than ell.
Homotope the scalar size test s-ell to r-mid with
these strict endpoint signs. By product/excision its
degree is d_J^0. On the high collar choose analogous
truncation at 1-r_-; sizes are greater at its lower
r end and smaller at its upper end. Homotope the last
test to mid-r. Its degree is -d_J^1. Thus, with the
size coordinate after the oriented base/marker residual,
\[
                          D_J=d_J^0-d_J^1 .
\]
Modulo two this is the sum: no chart orientation ambiguity.
All labels, marker levels and endpoint exclusions must
be retained in this argument. The relevant statement is
on the full positive-size selected root set, not a
selected subset of one exact spiral row.

Consequently any *mismatch* between the local gap-end
charges produces nonzero all-gap physical charge. This
reduction does not assert that every arbitrary Jordan curve
has such a cell. Global signed conservation on the whole
circle is compatible with all local differences being zero.

## 3. Nonzero all-gap degree forces a distinct remote escape

If D_J is nonzero, or odd in the modulo-two version, put
U={T in the interior of J}, independently of r. Choose a
common empty-wall size b>0 and an inner slice d∈(0,b).
Use the cap construction of
[observer-markers §5](observer-markers.md#5-empty-wall-cap-without-a-limiting-spiral)
without a gap wall: for 0<e<d take the compact selected
space s≥e with (s≥d or outside U). The degree on the
inner s=d face in U is nonzero. Lateral exits below d
are impossible; a clopen piece missing the outer s=e
face outside U has zero inner degree by the slice-jump
argument. The same nested active-component extraction
provides a fixed seed on s=d with connected continuations
to arbitrarily small side outside U and a passage through
side≥b before departure. If some actual square appears
instead, the intended conclusion is reached at positive size.

The limit of a sequence on the outer small slices has
T outside int J, so all its vertices and any segment marks
collapse at a boundary point outside int J. In particular
if the fixed charge is localized around an interior P of J
the escape cannot collapse at P, EVEN by changing which
cyclic gap shrinks. No universal lower bound for the
square side or for the remote-vs-start distance is claimed.
The result forces a distinct shrinking point, not fourth
square contact.

The distinction from a cap U requiring r<r_* is crucial:
an r→1 small configuration at P is inside the present U.
It cannot serve as an outer endpoint.

## 4. Exact negative-pitch 180° germ: the charge cannot cancel

Take the curve near P parametrized by signed radius
\[
 g(u)=|u|\exp(i(\pi\,1_{u<0}+(2\pi/\log2)\log|u|)).
\]
Use orientation as in the negative-pitch exact model of
[spiral closure](spiral-closure.md). This local germ is
not a closed square-free curve; the rest of the Jordan
curve may join it arbitrarily. By the full interval
enumeration [test_spiral_closure.py](../tests/test_spiral_closure.py),
all 152 normalized diagonal roots are covered, with
unique true A and geometric B,C assignment. The reverse
inside row of winding vector (0,1,0) has signed charge -1
over all normalized orders (HO+ in that code); the
middle-only rows by themselves are not this all-gap charge.

Every root has positive normalized side. Dilation
with the corresponding spiral rotation scales every
root uniquely to a prescribed positive physical side.
The smooth exact-tail radial chart has nonzero
transverse derivative in the normalized shape parameter,
and scale changes side linearly, so local physical-side
degree is odd for every isolated normalized root.
The existing exact enumeration exhausts both orders of
B,C, all possible arm assignments of A, and the case of
the two acute vertices on one or both arms; equality of
their radii and lost-vertex residues are excluded there.
The finite list gives a common radius/side bound.
Any sufficiently small genuine triple with B in a
fixed tip cell J lies entirely in the exact model window
by uniform continuity and injectivity; normalization
and the common ratio imply convergence to P, not a
remote uncapped root within J. Thus the exact profile
computes the actual local all-gap charge. The same
argument is invariant under increasing local parameter
reparametrization.

For the marked reverse inside class, the three counts
are m=(1+q_A,q_B-1,q_C). The new exact calculation
[test_all_gap_markers.py](../tests/test_all_gap_markers.py)
refines the 15 selected roots:

| Middle mark in the small parameter arc | q-vector | Number |
|---|---|---:|
| B | (0,1,0) | 11 |
| B | (-1,1,1) | 2 |
| A | (0,1,0) | 2 |

Hence the unsigned sums of fiber counts over all
roots have parity (13,0,2) mod 2, and the middle-B
sums (11,0,2) mod 2. In particular the **fixed AQ mark
type AND q=(0,1,0)** has odd all-gap degree; r→0 degree
is odd and the other gap end has even charge. The
interval test computes q using ray crossings of the arc
closed by its chord. It uses integer outward rounding,
not a floating sign inference. The selected B has
opposite-arc turn -315°, so §1 protects all-gap B cuts.

This applies §3 directly to the same AQ marker class in
which the [local gap-switch pair](marker-gap-switch.md)
was constructed. The two exact roots demonstrating a
pointwise switch exist, but they cannot carry all the
odd degree of the original local class back to P:
some selected AQ-marked continuation must shrink at a
different point. This is the new result. It is not
a proof for merely limiting/folded 180° arms because
additional uncapped local roots may have canceling
charge, and it does not establish that a general
Jordan curve has an exact logarithmic germ.

## 5. A second model-free sufficient condition: split long-arc marks

Assume reverse-interior prediction and use a fixed
supporting point S away from the starting collapse
P. For small r, the long opposite arc C→A contains
S. Divide the BQ scalar marker level counts on the
two portions C→S and S→A. At positive size every
mark on BQ is strictly inside the convex hull: Q is
interior, B is in the hull, and the combination is
strict. Thus no such mark can equal the supporting
point S. If on an odd-degree refined base selection
the two portions have odd signed marker counts, the
product of their independent scalar equations gives
odd joint degree and two distinct genuine marks.

Keep the two ordered marks by their fixed support-cut
lift intervals, rather than requiring that A or C
always avoid S. Their original lift inequalities are
c<x<y<a+1. The markers are globally protected from S,
cannot collide (S remains between their lifts), and
cannot be overtaken by the true arc endpoints: neither
A nor C belongs to the segment BQ for a genuine
positive-size right triangle. Thus this cyclic order
and the separate lift intervals persist on the actual
marked selection. At the starting shrink, x→p and
y→p+1. If the physical terminal collapse were the
same P, the protected real lifts would again satisfy
x→p, y→p+1. The elementary inequality
\[
                    0<c-a<1-(y-x)
\]
then forces r→0, NOT r→1. This removes the alternate
gap-end escape for that selected double-mark family;
the original guarded r<r_* cap now forces a distinct
remote point. This is purely conditional on the two
odd split counts. It does not follow from m_B=0:
the split can have both counts zero. In fact Euclid's
exact audit gives zero on both pieces for every selected
middle-B reverse-interior root of the 180° profile.
So this second criterion does not secretly explain §4.

The Lean gap inequality verifies the non-switch
deduction from these lift inequalities, not the marker
product/extraction geometry. Lead derived the all-gap
difference and split-mark criteria; Euclid derived the
exact germ application, computed exact ray counts and
adversarially checked the split-mark order and zero
split obstruction. The companion team pursued wider
positive-model return branches and formal degree
refinement. The unrestricted theorem, general odd
all-gap selection and remote fourth-contact conversion
remain open.


## 6. Robust finite chart and two actual signs

[Finite all-gap chart](finite-all-gap.md) transfers the two odd
sign charges at ONE fixed physical side under sufficiently close
parametrized isolated approximation, including arbitrary smaller
cores. The complementary class reverse-exterior q=(−1,1,0)
has 9 roots, odd degree, with no guaranteed segment marker.
The inner AQ-marked 13 and exterior 9 charges supply two guarded
all-gap cap continuations, both out of the cell. [Capped-size
synchronization](synchronized-caps.md) retains their fixed seed
pair through the excursion with equal sizes below a fixed
positive threshold and both above it otherwise. This is not
a common base: the [same-observer positive band](same-observer-180.md)
explicitly keeps opposite clearances even at equal side and
observer. [Remote endpoint orders](endpoint-orders-180.md)
give further conditional constraints but leave majority B/B
same-mode returns open. All new exact regressions passed locally.


**Further model-free result.** [Adaptive local-middle cuts](arbitrary-all-gap.md) cover the positive-order all-zero true-observer winding vector, so guarded all-gap cells are available for every original selected label. Unmarked local total signed cancellation extends to both gap ends and high local-middle roles; the same-label opposite signs have opposite all-gap differences. If nested odd cells all balance, the two signs admit four matched-size triples in two distinct local-middle roles at the common collapse point. No nonzero difference, common pair or fourth contact is forced. [Actual gap chart](actual-gap-chart.md) supplies the denominator-free compact-band and ordinary physical-slice insertion comparisons; new Lean source awaits CI.
