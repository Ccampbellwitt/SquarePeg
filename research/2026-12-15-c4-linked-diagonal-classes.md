# C4 · Alternating contacts in two nested diagonal classes

**Paper result under square exclusion.** Use the positive parametrization
and smooth approximations of the [actual sign count](2026-12-15-c4-actual-sign-parity.md).
Here we count a pair of different triangle equations on a row, keeping
the order of their starting parameters. This gives two results.

1. Both triangle classes can be prescribed through **all** sufficiently
   fine stages by nested bins, with one common limiting position and
   fixed winding vectors. The two orders are ABC and BQC with the
   notation below. They are exactly the restrictions of a forward
   square order. Each small gap row contains an alternating
   subsequence G,H,G,H or H,G,H,G in these classes.
2. In another selection we can require the two G contacts to have
   **opposite actual missing signs**, with the G class nested and
   both H contacts of one class at each stage. This second selection
   does not fix the H vector across stages.

For each conclusion and every compact interval of gaps in range,
there exists a compact connected family of such quartets over the
whole interval. In particular all four
contacts can be taken from one fixed curve at a common positive gap,
strictly ordered in both acute parameters. Neither conclusion puts
both right vertices on the curve for the same diagonal.

## 1. The two orders

Use the [diagonal chart](2026-12-15-c4-connected-diagonal-region.md)
with κ=i. Write

    B=γ(u),   C=γ(u+g),   0<g<d,
    A*=B+(1+i)(C−B)/2,   Q*=B+(1−i)(C−B)/2,
    G(u,g)=ρ(A*),         H(u,g)=ρ(Q*).

A G contact has its right vertex A=A* on the curve. Require its
linear order to be **A B C**. An H contact has right vertex Q=Q*
and we require **B Q C**. These are the unique short lifts when d
is sufficiently small, by uniform continuity and inverse continuity.
A simultaneous contact on a smooth approximation then has order
A B Q C. Geometrically these four vertices go counterclockwise.

Use the subdivisions of [§3 of the actual sign count](2026-12-15-c4-actual-sign-parity.md)
for each equation. A class specifies the order, the three arc winding
integers and a bin for the middle parameter, B for G and Q for H.
The list for each middle index is the interior disk list if it differs
from one, the exterior list otherwise. The angle at Q is right, so
the nonobtuse [support test](2026-12-15-c4-paired-level.md) applies.
For each stage choose d small enough that the tests exclude all
relevant cuts, uniformly also on sufficiently late approximations
with the prescribed moving cuts. The short spans at all roots are
then uniformly small compared with the chart margins used below.
As before, decrease these thresholds to zero as the mesh tends to
zero.

## 2. A count that sees a common diagonal

Fix a pair of classes I,J. At a positive gap define D(I,J) as the
mod-two degree of

    G(u,g)=0,   H(v,g)=0,   u<v,

localized to I and J respectively. Take a common interval lift for
the two bins with margins. For example, start with meshes below
1/32 of a period, cut in the middle of a longest remaining gap
between the two bins and require all short spans below 1/64. The
allowed u and v are within that span of their bins. The localized
roots are compact away from u=v by square exclusion and clopen in
the product of the two root families. In particular degree is
constant through all sufficiently small positive gaps. As in
[§5 of the region proof](2026-12-15-c4-connected-diagonal-region.md),
the unrestricted scalar degree of each class alone is zero. Moving
the cut past a group of G roots therefore changes D by their
degree times zero, and likewise for H. This also follows by
isolating roots on the two sides of both cuts and applying the
product rule. Thus the choice of lift does not affect D. The
reversed inequality gives the same parity. We may keep a parent
chart when subdividing the bins.

**Evaluation by smooth squares.** Fix one positive gap g₀ in range.
Use a sufficiently late generic smooth approximation. At g₀ there
are no simultaneous contacts and no selected roots near the chart
ends. The close embedding homotopy and fixed-cut comparison from
[§4 of the sign count](2026-12-15-c4-actual-sign-parity.md) preserve
the ordered count. At positive gap the class labels persist and any
escape through u=v would give a square on the original curve in the
limit. Moving the finitely many cuts on the approximation then
preserves every relevant class.

On this one smooth approximation let the gap decrease from g₀ until
there are no roots by the local graph property. Continue both classes
without recording the missing signs. The only extra face for the two
equations is u=v. Its contribution is precisely the number modulo two
of simultaneous squares of the selected classes below g₀. Indeed the
two residuals on this face are transverse at each square. Use smooth
local defining functions at the two right vertices. In the full
four-mark equations, the parameters of these two vertices eliminate
the two tangential equations by regularity of the embedding. The
remaining equations in (u,g) are the two normal conditions, with
invertible derivative by transversality of the square equations.
Local defining functions agreeing in sign can replace signed distance
by linear homotopy. The boundary degree formula follows by excision
and mod-two degree on the faces, as in the earlier count. No count
is taken on the collapsed face of the original Jordan curve.

Sum over I,J. Only finitely many labels occur at the fixed positive
cut. This finiteness also suffices for the comparison on the
approximation. Any additional pair of labels occurring only below
the cut there has empty upper face and hence even square count.
On the compact smooth truncated root sets only finitely many labels
occur in total. All approximating squares are clustered into spans
less than g₀ when the approximation is late enough. Each orbit with
the forward cyclic order contributes exactly once. Indeed cut at its
unique long gap and label the first vertex A. The only possible
success is then A B Q C. Every other cyclic order contributes zero.
This finite check is [linked_count](../SquarePeg/MiddleSquare.lean).
The forward orbits have odd parity by the smooth isotopy count in
[§2 of the sign proof](2026-12-15-c4-actual-sign-parity.md).
Consequently the sum of D(I,J) is odd.

**Refine both classes.** Choose an odd pair. At a common smaller
positive gap the count is additive over child pairs by excision.
Choose an odd child at each stage. Neither order nor either vector
changes. If the two closed bins of an odd pair were disjoint, then
at sufficiently small gap their root projections would be disjoint
and ordered in a suitable chart. The count would be zero or the
product of the two zero degrees. Thus the bins intersect at every
stage and converge to the same point. At a common endpoint we do
not identify the two possible limiting bin labels.

## 3. Alternation on actual connected families

At a fixed stage form the crossing word of I and J on the original
curve in their common chart. Use disjoint isolating intervals as in
[§7 of the region proof](2026-12-15-c4-connected-diagonal-region.md).
Each interval contains roots of just one of the two selected classes.
Its exponent is the sign change divided by two for its own residual.
Record also the actual sign of the other residual at its roots,
subdividing the isolators as needed. The two selected zero sets
cannot meet. For the edge assignments the sign at the beginning of
an interval always refers to the residual **of its own letter**.

In the reduced word ignore exponents and signs temporarily and
color letters by equation. Each color occurs evenly by the zero
scalar degrees. The number of G-before-H pairs is odd by D(I,J).
Indeed the ordered product degree counts exactly those pairs of
isolators modulo two. Deleting adjacent inverse letters changes
neither parity. Thus there is a four-letter alternating subsequence
in one direction or the other, by
[alternating_word](../SquarePeg/AlternatingWord.lean).

Restore the four distinct edges of the reduced path. The ordered
product degree on their edge assignments has absolute value one
by the deletion proof in §7 cited above. That argument applies
unchanged to two residuals because an inverse pair belongs to one
equation and hence traverses the same edge twice. The localized
degree on any clopen part is constant over a compact interval of
positive gaps in range. The [component argument](../SquarePeg/DegreeComponent.lean)
gives one compact connected ordered family covering that interval.
All four legs and all separations between starting parameters have
positive minima there. Every selected contact has a fixed missing
sign on the family. Alternation of the two selected classes alone
does not imply opposite signs since unselected zeros may intervene.

## 4. A second choice retaining opposite actual signs

Start instead with the [odd actual-sign class](2026-12-15-c4-actual-sign-parity.md),
keeping its order ABC or CBA and its nested bins. Use κ=i or −i
respectively so the genuine right vertex is always the G contact.
At sufficiently small positive **acute gap**, the scalar G degree
of this class is odd separately for the two missing signs. To
check the change of cut, compare on a late smooth approximation
both at the original positive span and at the desired positive
gap. When either cut decreases to its empty smooth end, the extra
face is the simultaneous square face for that class. For the scalar
degree use the portion of the G zero set on the prescribed side
of H=0, with boundary on H=0. Equivalently apply the boundary
degree formula to a small transverse perturbation preserving the
square intersections and the upper cut degrees. The square
transversality argument of §2 works for both κ. All approximating
squares lie below **both** cuts with the same order, vector and
moving middle bin tests, by clustering. Thus the counts agree
modulo two. This proof needs no comparison uniform down to zero
on the original curve.

Use a chart about this bin with fixed margins and choose the gap
small enough. Include the selected G class with both signs. Include
all H classes of **all three short orders** with middle bins meeting
a small enlargement of the G bin, using a sufficiently fine mesh.
Take the gap small enough that all H roots between any two selected
G roots are included, and include all representatives of each of
these H classes. This works since each root's three parameters
are uniformly close to its starting parameter. Use the reduced
word with full labels as above. It contains G letters of both signs
by the odd degrees.

Between two such surviving G letters of opposite sign the number
of H letters is odd. Before reduction this follows by the sign test
for H since no intervening H zero was omitted. Each cancelled pair
inside this interval removes zero or two H letters, and no cancelled
pair can straddle a surviving letter. Thus some one H class occurs
oddly between the two. Its total count is even by the scalar zero
degree. Another occurrence of the **same** H class lies outside.
This gives an alternating quartet with both G signs and both classes
retained on the connected family by the same edge argument. The
H class may vary with refinement. The two H signs may agree.

The first construction keeps two nested classes. The second keeps
opposite G signs. Neither proof identifies the two selections. All
diagonals still have distinct starting parameters at equal positive
gap. C4 and ROOT remain open.
