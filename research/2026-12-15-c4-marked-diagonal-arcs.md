# C4 · Two families of marked diagonal contacts

**Status.** Paper proof under square exclusion. The proof uses the
smooth square cobordism and ordinary mod-two Brouwer degree. Lean
verifies the [component separation](../SquarePeg/ArcSeparation.lean)
and [outward ray argument](../SquarePeg/OuterArc.lean) in §5. C4 and
ROOT remain open.

## 1. Result and notation

Fix a positively parametrized Jordan curve γ in the plane with no
inscribed square. Write Γ for its image. Take an ordered right triangle

    A=γ(s),   B=γ(s+t),   v=B−A,   C=A+iv ∈ Γ,   Q=A+(1+i)v,

in positive boundary order A,B,C. Thus A is the right angle and
Q is the missing vertex. Write X for an extra point on the positive
open arc from B to C. In the normalized coordinate (X−A)/v the marked
triangle is 0,1,i and the missing point is 1+i.

At **every** fixed 0<t<1 there are two distinct such triangles.
They belong to disjoint classes defined by intersection parity on
the B-to-C arc. The following conclusions also hold with the constraint
on t replaced by membership of the directed chord AB in any given
[exact exchange carrier K](2026-12-15-c4-exchange-length.md).

* In the first class the specified arc has a genuine point X on the
  open segment AQ. More generally it blocks every path from Q to A
  whose interior is in the open normalized first quadrant.
* In the second class a single subarc of that arc lies beyond the
  line through Q parallel to BC, except at its endpoints. They lie
  on that line on opposite sides of Q. The subarc meets **every**
  outward ray from Q, including the two boundary rays. In particular
  there are separate contacts strictly beyond Q on the extensions of
  BQ and CQ.

Each class supports a connected family spanning any prescribed compact
interval of offsets in (0,1). All the triangles used are isotopic to
the straight triangle with its three marks fixed. At the extra contacts
we keep the fourth mark too. This strengthens the
[missing-vertex crossing test](2026-12-14-c4-missing-vertex-winding-crossing.md)
by forcing both classes independently of the sign selected by any
earlier triple construction. There is no assertion that the sign of
Q is determined by either class.

## 2. The marking and its stability

Call a contact **elegant** here if the positively oriented loop is
isotopic through Jordan embeddings to the indicated positively oriented
polygon, with the specified points fixed throughout. Reparametrize
at the marks if necessary. An increasing reparametrization fixing the
marks is isotopic to the identity by linear interpolation of increasing
lifts. For triangles the model is 0,1,i. For four points use the
model 0,1,X,i in normalized coordinates, in that order. It is a simple
positive polygon for X=r(1+i), r>0, including r=1/2 where a side is
subdivided. More generally the same holds on

    U = {x+iy : x>0 and y>0} ∪ {x+iy : x+y>1}.

Indeed if x≤0 and x+y>1 the segment from 1 to X meets the imaginary
axis above i, and the segment from X to i stays above the real axis.
The reflected case is identical. In the open quadrant the two pairs
of nonconsecutive sides are disjoint directly. The signed area is
(x+y)/2. The set U is star-shaped at 1+i. Forgetting the X mark of
an elegant contact gives an elegant triangle. Move the free vertex to
(1+i)/2 in U via 1+i.

We spell out why these restrictions are legitimate even for
nonisolated roots. In a continuous family of embeddings and continuous
choices of distinct ordered parameters, correct small motions of the
four image marks by homeomorphisms supported in disjoint disks. For
example use a translation times a bump with displacement times its
Lipschitz constant less than one. Correct the model polygon by the
same homeomorphisms. Along any short parameter path the two corrected
curves now give isotopies fixing the marks. Thus equivalence is
constant along the path. In the applications, the ambient parameters
of the curve family and of the ordered points have locally path
connected neighborhoods. Near a marked root the straight polygon of
the **actual** points stays simple and positive also off the equations.
This follows from positive separation of nonadjacent edges and the
absence of any reversing corner, including at a straight subdivision.
Hence elegance is locally constant in a neighborhood, and in particular
clopen on compact root sets. This argument requires no paths **in**
those root sets.

## 3. A square count on a single long gap

For a generic smooth embedded circle there is an odd number of
elegant square orbits. Here is the refinement of
[Hugelmeyer's smooth count, §2, Proposition 1][hugel] that we use.
Use a generic smooth isotopy to a noncircular ellipse. On the compact
mod-two cobordism of positive-order squares modulo cyclic shift, the
elegant part is clopen by §2. More explicitly, uniform local graphs
in the smooth isotopy exclude collapse, and distinct evaluations can
be independently perturbed in four disjoint parameter neighborhoods
for transversality relative to the ends. The free fourfold relabeling
is quotiented **before** counting the boundary. The ellipse has one
transverse square orbit, which is elegant. Indeed opposite pairs of
points on a centered ellipse with the same midpoint force that midpoint
to be zero for independent diagonals, by the two quadratic differences.
The two equal-radius conditions on orthogonal axes then agree only
at the bisecting directions, with simple angular difference for unequal
semiaxes. The midpoint equations have independent derivatives in the
two center coordinates and the common radius equation has nonzero
radial derivative. Radial interpolation about the center to the square
fixes its vertices. This proves the asserted parity.

Fix t₀ in (0,1). Use a generic smooth approximation close enough to γ
in the parametrized uniform topology. All its squares have the four
parameters in a single interval of arbitrarily small length. Otherwise
compactness and uniform convergence give a limiting square or complete
coincidence with noncoalescing parameters, both impossible. Choose
that length less than min(t₀,1−t₀). For positive-order squares precisely
one of the four rotations has its AB gap greater than t₀. None has
that gap equal to t₀.

For clarity, there are approximations connected to γ through embeddings
arbitrarily close to γ. Use a conformal disk map f with homeomorphic
boundary extension by Carathéodory. Write γ=f∘φ on the boundary.
Use f(ρφ(·)) with ρ approaching one from below and interpolate an
increasing lift of φ to a uniformly close smooth strictly increasing
lift (smooth by convolution and add a small identity weight). For
ρ<1 and a smooth diffeomorphism of the parameter circle this is a
smooth embedding. Finish with an arbitrarily small smooth generic
perturbation through embeddings. This preserves the specified
parametrization in the limit and supplies the continuous family for §2.

## 4. Two odd degrees and the projection to triples

Use the four parameters s,t,a,h on the positive ordered configuration,
with s modulo one and the other three strictly between zero and one.
In the following formulas C and X denote **actual** points on γ before
imposing any equations.

    C = γ(s+t+(1−t)a),       X = γ(s+t+(1−t)ah).
    F = (C−A)/v − i,        G = (X−A)/v − r(1+i).

Count the zeros of (F,G) in the four real variables (s,a,h,r) at
t=t₀, restricted to elegant four-point contacts. Use the two ranges
0<r<1 and 1<r<∞ separately. Both mod-two degrees are one.

To prove this, first work on the smooth approximation and let t vary
from t₀ toward one. Near t=1 there are no such roots. The three points
B,C,A would lie on a uniformly short smooth arc, on which all secants
are in a double cone too narrow to contain perpendicular directions.
This exclusion is needed only for each fixed smooth curve. Away from
that end, |v| has a positive minimum, so r is bounded above. As r
tends to zero the nonconsecutive marks A and X would merge while B
and C remain distinct from one another and from A. This is impossible
in the specified cyclic order by continuity of the inverse Jordan
parametrization. For positive finite r the four model points are
distinct, excluding every remaining gap face. On r=1 the only roots
are squares. Neither corner t=t₀, r=1 nor the upper truncation meets
these roots.

The compact elegant zero set in the resulting five-dimensional
domain has boundary degree sum zero modulo two. This is the usual
boundary property for four equations, obtained by excising the other
clopen pieces, perturbing transversely on the interior and the two
relevant faces, and counting the ends of a compact one-manifold.
The face r=1 has odd count by §3. The variables (s,t,a,h) there are
local coordinates on the ordered quadruples and division by v in the
two complex equations is invertible at a zero. Thus the degree at
t=t₀ is odd on either side of r=1. On returning to γ at this fixed
cut, the close family of §3 keeps all roots compact and away from
the square face. A square there would have gap t₀, ruled out uniformly
by compactness near γ. Homotopy invariance proves the assertion on γ.

**Two disjoint classes.** At an elegant genuine triangle define
p₋ and p₊ as the localized mod-two degrees of G in (h,r) on the two
ranges, counting only elegant four-point contacts. Then

    p₋ + p₊ = 1   in ℤ/2.

Indeed take the whole positive ray allowing r=1, and isotope the
triangle-marked curve to the straight triangle fixing 0,1,i. The
compact arc B to C stays away from A throughout, and B,C avoid the
ray. The ray meets the reference arc transversely just once at its
midpoint, an elegant contact. The whole-ray count is invariant even
when Q passes through the moving arc. On the original square-free
curve, Q is absent, so additivity gives the formula. Each partial
degree is locally constant on the actual triangle space by compact
isolation and stability. Here and below canonicity is only modulo two.

For completeness the four-variable degree equals the two-variable
degree of F on the elegant triangles with the corresponding p equal
to one. All four-point roots project to elegant triangles by §2.
Isolate the compact zero set of F at the cut and its clopen classes.
Near each base zero, compactness keeps the G roots off the fiber
boundary and separates the selected roots from the others. This
continues to hold in a neighborhood of the base zero even when F
is small and nonzero, by the actual-mark argument of §2. In these
neighborhoods the selected fiber degree stays constant. On their
union perturb F by a small regular approximation, with finitely
many simple zeros in the isolators and none escaping. Excision
about each such zero and freezing the fiber map there give the
product rule. Adding the products proves the equality, including
when the original zero sets were not discrete.

Thus each class has odd F degree for every offset. On a compact
offset interval the two classes are disjoint compact sets. Each
has a component spanning the interval. Otherwise a clopen partition
separates its two end fibers by compact quasicomponents. The degree
of each part is locally constant along the interval by excision,
and zero at its missing end, contradicting odd total degree.
Project to AB and use [the cylinder crossing argument][turns] with
end collars disjoint from K. This proves the two assertions on K.
One can also take Hausdorff limits of the spanning families as the
intervals exhaust (0,1), retaining s,t,a. The lift of the AB offset
cannot vanish on both collapsed ends, since it differs from t by a
constant integer on the connected limit. Thus **each** class carries
a relative obstruction, with all noncollapsed points still in that
class. This makes no assertion about a globally minimizing family.

## 5. What the selected arc actually does

For p₋=1 replace the probe going from A to Q by any path with those
endpoints and interior in the open first quadrant. Straight interpolation
preserves that condition. Actual B,C cannot be hit at an interior
probe parameter. The probe ends miss the tested arc, and the polygon
remains simple at every incidence by §2. Localized degree therefore
still forces an elegant contact. This includes a point strictly
between A and Q on the diagonal.

For p₊=1 use the compact portion of the normalized B-to-C arc in
x+y≥2, restricted to elegant four-mark configurations. It avoids Q,
and lies in U. Use coordinates

    b=x+y−2,      d=x−y,      θ=π (1+d/(|d|+b)).

The level d=0 here is precisely the outward ray beyond Q. Eliminating
r by its positive linear coordinate in G identifies the selected
degree with the mod-two degree of d on the open arc portions b>0.
Only finitely many components of that open set meet d=0. In fact the
selected zero set is compact inside it and its components are open
intervals, with elegance constant on each. Infinitely many contacts within
one interval are allowed. The endpoints of each
interval are on b=0 since B and C have b<0. Their d values are
nonzero. The one-dimensional degree on an interval is odd exactly
when these signs differ. At least one such closed subarc therefore
joins the two boundary rays, staying strictly beyond their line in
its interior.

[OuterArc.lean](../SquarePeg/OuterArc.lean) proves for arbitrary
compact metric parameter spaces with b≥0 and (d,b) avoiding (0,0)
that exp(iθ) has no real lift vanishing on b=0 exactly when one
component joins those two boundary rays. It proves that a single
such component meets every ray d=λb with b>0 and every real λ.
Apply this on the closed subarc just found. The actual parity input
and the selection of an interval are paper-level.

In particular λ=±1 gives contacts (1,1+u) and (1+w,1) with u,w>0.
At |v|=e their distances to Q are at least dist(Q,Γ), uniformly
positive on the compact square-free locus of such triangles.
Both contacts have distance from A strictly greater than √2 e.

## 6. A protected contact on an actual square edge

Changing the gap used for the count gives a different conclusion.
For every prescribed forward offset of **BX**, and separately for
BX in any exact carrier K, there is a genuine positive-order
configuration A,B,X,C satisfying

    C=A+iv,      X=B+irv,       0<r<1.

Thus X is on the open square edge BQ and the longer parallel chord
AC has its endpoints on either side of the parameter arc BX.
The reflected assertion has X on CQ with **XC** prescribed. Neither
statement requires the triangle to have a particular p label.

Here is the degree proof for BX. Use the same four genuine vertices
and equation F as in §4, with G replaced by (X−B)/v−ir. Use the
forward gap from B to X as the first gap t. Choose B as the first
parameter and subdivide the complementary arc X to B successively
at C and A, giving coordinates on the same ordered configuration
manifold. The model polygon 0,1,1+ir,i is simple and positive.
At fixed t₀ the actual length |BX| has a positive minimum. Therefore
r cannot approach zero, since |BX|=r|v| and |v| is bounded. Also
|v|≥|BX|. For smooth curves as t tends to one, X and B approach
each other and the complementary arc containing C,A shrinks. The
same narrow cone exclusion applies to A,B,C. All other partial
mergers are excluded by the model. At r=1 the elegant square orbit
has exactly one representative with the BX gap above the cut.
The boundary count and transfer to γ in §4 now give odd degree at
each cut. Use compact clopen continuation on the four-point roots
themselves to obtain a spanning continuum and the intersection with
K. For XC use X=C+rv, the gap XC and the same proof.

When BX belongs to K, |AC|=|AB|=e/r>e. In fact the difference
|AC|−e equals |Q−X|, bounded below by the minimum missing-vertex
clearance on genuine right-isosceles triples of leg at least e.
This minimum is positive by compactness and square exclusion. Thus
there is a strictly longer parallel chord even at the exchange
length. The existence of this extension on a spanning set does
not allow its iteration at the resulting AC chord. At the opposite
end of the BX sweep, r can tend to zero and X can merge with B
while A,B,C stay distinct. Fixing the AC gap instead leaves that
face in the count. It is both a parameter collision and a shape
endpoint, so the triangle count by itself does not compute its
contribution. Compare the
[finite-rank obstruction](2026-12-09-exact-completion-propagation-audit.md).

## 7. Limit of the argument

Both classes have the same prescribed offset or the same length e.
Their triangles can differ. The inward hit need not be the center.
The outward arc need not be a graph and can return radially without
any multiplicity bound. There is no reason yet that one of these
arcs on a minimizing family must pass through Q, or that the resulting
contacts carry a shorter essential right triangle. The local twist
examples in [the earlier action audit][twist] also caution against
deducing an area bound from marked isotopy. The hollow concentration
case remains open.

[hugel]: https://arxiv.org/pdf/2301.01340v1
[turns]: 2026-12-15-c4-lifted-side-turns.md
[twist]: 2026-12-02-hofer-floer-end-localization.md
