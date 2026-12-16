# C4 · A marked contact on the selected diagonal and its slit index

**Paper result.** On the hypothetical square-free Jordan curve one
can keep the two nested classes of [the ordered count, #230](2026-12-15-c4-linked-diagonal-classes.md)
on **one** diagonal at each sufficiently small prescribed acute
gap, with one change to the first triangle. Its right vertex A*
is replaced by an earlier genuine point X strictly between C and
A*. The other triangle BQC is exact. In particular the order is
X B Q C. Section 2 obtains the marked count directly. Sections
3–5 identify its degree on the original curve and give a separate
selection from [actual sign parity, #229](2026-12-15-c4-actual-sign-parity.md).
The slit calculation works without smooth approximations. Oddness
uses the earlier paper-level counts.

## 1. The mark and its domain

Start with a positive parametrization γ of period one. For
B=γ(b), C=γ(b+g), write

    v=C−B,      α=(1+i)/2,        β=(1−i)/2,
    A*=B+αv,    Q*=B+βv,          Z(t)=C+t(A*−C).

Use G=ρ(A*), H=ρ(Q*) with ρ positive on the left. We seek

    X=γ(b−s)=Z(t),       Q=γ(q)=Q*,       0<t<1.

Take 0<s<L with a small fixed L<1/8, then take g>0 sufficiently
small. For the forward order impose b<q<b+g. In the version allowing
all Q orders use a short interval about b instead. At each fixed g
these are four real equations in b,s,t,q. The marked order X B Q C
in the forward case follows from these inequalities. In units of v,
with B translated to zero, the four positions X,B,Q,C are

    1−t/2+it/2,    0,    (1−i)/2,    1.

In particular

    |X−B|²/|v|² = 1−t+t²/2,       |X−Q|²/|v|² = (1+t²)/2.

Neither X=B nor X=Q can occur. The angle XBC belongs to (0,45°]
for 0<t≤1. The span of the XBC arc tends uniformly to zero as
g goes to zero by continuity of γ and its inverse. More explicitly,
choose g so that |v| is smaller than the uniform separation at
parameter distances in [L/2,1/2]. Then any solution has s<L/2.
The same strict separation works on close approximations. The
face t=0 would give X=C with 0<s+g<1, which is impossible. The
face t=1 would give a square. Thus on every compact positive gap
interval in range the original roots are compactly separated from
all these faces, including t=0,1. If all Q orders are allowed,
uniform inverse continuity likewise excludes the ends of its
short interval.

On XBC use the order, three integer winding indices and middle
bin for B of a G class I in #230. The indices are computed on
the actual three points X,B,C by closing the opposite arcs with
straight chords. On BQC keep the H class J with its own indices and
middle bin for Q. These assignments are locally constant on the
roots, including at t=1 when squares are allowed. The winding
indices use noncollinearity, which holds for t>0. The exclusion
of bin cuts for I only requires the angle at B to be nonobtuse
and the short arc to be smaller than the supporting disk radius.
Both conditions hold by the preceding estimates after decreasing
the permitted gap at each fixed stage. Thus the [support test](2026-12-15-c4-paired-level.md#5-small-genuine-triangles-cannot-travel-across-a-fixed-arc)
and the moving cuts of [#229 §3](2026-12-15-c4-actual-sign-parity.md#3-coordinates-and-barriers)
apply to the marks as well. The second triangle is unchanged.

## 2. A direct count at the acute gap

At every sufficiently small positive g the mod-two degree of the
marked equations localized to I,J is D(I,J) of #230. In particular
it is odd for the nested pair chosen there. Even without restricting
the two classes, the count for X B Q C is odd.

Here is a direct proof using the same smooth inputs as [#230 §2](2026-12-15-c4-linked-diagonal-classes.md#2-a-count-that-sees-a-common-diagonal).
First fix the upper gap g. Transfer the degree at this cut to a
sufficiently late generic smooth approximation using a close
embedding homotopy, then move the support cuts. At the fixed
positive gap, compactness, the strict exclusions of §1 and
stability of the winding indices justify the transfer. On the
one smooth approximation decrease the gap, with the moving cuts
now fixed. The small end is empty by the local graph exclusion
for BQC. Uniformly small spans and the support tests keep the
labels clopen along this continuation. The face t=0 stays empty
at every positive gap by the parameter order. The only new face
is t=1. There the four equations in b,s,g,q are exactly the
square equations in the coordinates of the four parameters up to
an invertible linear change. Their zeros are transverse by choice
of the approximation. The mod-two boundary degree formula therefore
identifies the upper degree with the number of such square
incidences below that cut. This uses no transversality of the
marks on the rough curve.

For I,J the same incidences compute D(I,J). Without labels
each forward square orbit contributes exactly once by starting
after the unique long gap. No other order contributes. The
forward orbit parity is the smooth isotopy input of [#229 §2](2026-12-15-c4-actual-sign-parity.md#2-a-square-count-with-a-distinguished-middle-vertex).
As there, approximation is used at a fixed positive upper cut,
with no uniform comparison down to zero on the original curve.

On any compact positive gap interval in range, a single compact
connected set of marked solutions projects onto the whole
interval. Indeed the mod-two degree of each clopen part of
the total solution set is locally constant in the gap by
excision on fixed isolators. The [component projection argument](2026-12-15-c4-actual-sign-parity.md#5-physical-scale-and-connected-matched-tests)
applies. On that set the missing sign of G is fixed by square
exclusion. The same reasoning works for the odd counts below.

## 3. The incoming slit and the actual middle index

This section uses only the original Jordan curve. Work in a
short chart of b values, allowing either orientation. Let
E(s)=γ(b−s), 0≤s≤L. For z in a small disk about B, off E,
define ψ(z) to be a lift of arg(z−B) as follows. Choose a
continuous argument of E(L)−z in the disk. Continue the
argument of E(s)−z from L back to 0 and subtract 180°. The
outer argument may be chosen locally continuously with b.
The resulting branch is continuous off the entire incoming
arc, including when the arc returns many times into the disk.
Only differences of its values for a common B will be used.
Take the disk large enough to contain all Z(t) and small enough
to miss E(L), as permitted by §1.

Along an interior point of the slit its left bank value exceeds
its right bank value by 360°, with sides named in the orientation
of γ. For X=Z(t) on the incoming arc, put

    δ(t)=arg((Z(t)−B)/v) ∈ [0,45°].

For t>0 the left bank integer

    (ψ_left(X)−ψ(C)−δ(t))/360°

is the middle index n_B of XBC for the positive parametrization.
Here n_B uses the long positive arc C to X avoiding B followed
by X to C on the chord. If the parameter has been reversed,
but the original positive winding indices are retained, the
integer is 1−n_B. The right bank integer is one less in either
case.

To check the normalization, use an orientation-preserving
Schoenflies map from a circle traversed in the given orientation.
The difference of the physical and model arguments based at B
has a continuous single-valued lift on the punctured plane in
model coordinates, since the map has degree one about B.
It therefore adds the same endpoint differences to both bank
comparisons and to the long-arc argument change. On the model
circle the outgoing tangent points to the right after rotation,
and the incoming slit ends from the negative real direction.
The left side of the oriented curve approaches that slit from
the upper side in tangent coordinates. The left-bank increase
from the outgoing point agrees with the long-arc increase for
the positive circle. For the clockwise circle it exceeds the
long-arc increase by 360°. For example the argument at parameter
offset w in (0,1), measured from the outgoing tangent, is
180°w for the positive model and −180°w for the clockwise
model. This comparison can be made near B on a common local
germ, with the rest of the model circle outside that neighborhood.
The chord closing from X to C subtracts δ(t) in the physical
plane. Reversal negates the original long-arc loop winding,
giving the stated convention.

At A* off the incoming slit write

    N=(ψ(A*)−ψ(C)−45°)/360°.

For any integer k put χ=1 if N≥k and χ=0 otherwise. This
indicator extends locally constantly across every earlier
G contact whose left bank integer differs from k. Indeed its
values on the two banks there agree. At the selected integer k
it has value 1 on the left and 0 on the right, so its changes
detect precisely crossings of G in that middle class. Other
orders of the right vertex do not meet the slit. These local
descriptions use a smaller chart about each contact, disjoint
from the rest of the incoming arc by injectivity. They require
no tangent and no isolated crossing assumption.

## 4. How the marks detect the slit on the same diagonal

For fixed B,C with A* off the incoming arc, take the degree of

    (s,t) ↦ E(s)−Z(t),     0<s<L, 0<t<1.

It equals **N**. Traverse the rectangle counterclockwise.
The bottom, right and top changes together are ψ(A*)−ψ(C)
by the defining continuation from the outer edge. The left
edge adds −45°. This calculation includes all earlier contacts
on the open segment.

More precisely retain only marks with left bank integer k.
Their signed degree is

    χ(B,C) − 1_{0≥k}.                                      (1)

Use the same indicator along Z(t) with δ(t) replacing 45°.
It starts at 1_{0≥k}. At a contact with integer k it agrees
locally off the slit with the positive-side indicator. To
compute local degree, straighten Γ in an oriented Jordan chart.
An orientation-preserving change of chart on both points
preserves the winding of their difference on a boundary loop.
Indeed the ordered configuration space of two distinct points
of an open disk has fundamental group generated by a small
positive circuit of one point about the other, and both
difference windings send this generator to one. In the chart
E(s) runs to the left on the horizontal axis as s increases.
Eliminating its strictly decreasing coordinate gives the
scalar crossing degree of the height of Z(t) with positive sign.
Equivalently use local coordinates in which the difference is
of the form (−s−x(t),−y(t)), up to translating the first
coordinate. Both minus signs cancel.

For arbitrary contact sets partition the t interval into finitely
many isolating intervals with endpoints off the slit so that
each stretch meeting it has one integer label. This is possible
by compactness and local constancy on the contact set, since
the earlier parameter is unique and continuous there. Near
the selected contacts the indicator agrees with the side
indicator, uniformly on a neighborhood of that compact set.
Thus one can take the corresponding isolators in that
neighborhood. In a fixed chart the scalar degree on such an
interval is the difference of endpoint positive indicators.
Off these isolators χ has no change. Summation proves (1)
even for intervals of boundary coincidence.

At a support cut for the selected middle index the support
test of §1 excludes that index along the **whole** segment,
so χ has its initial value there. This also follows by the
locally constant extension if A* itself is an unselected contact.
There is no need for a smooth default assumption at a wild
middle point.

## 5. The two choices of labels

Here is an original-curve check of compatibility with the
ordered degree. At a fixed small positive gap vary b. For a
fixed I let W_I(b) be the mod-two degree of the mark equation
in §4 restricted to XBC in I. It is defined off the G roots
of I and locally constant there. It starts and ends at zero
outside the bin in a lifted chart with margins. Its jump across
any isolator for G roots of I equals their scalar G degree
modulo two. Indeed apply the boundary degree formula on the
isolator times the (s,t) rectangle, using the clopen I selection
through t=1. The only additional face is t=1, where eliminating
the earlier parameter gives the scalar G degree by the same
chart argument as in §4. Compactness excludes all other exits.

Consequently the marked degree over BQC in J is the sum of
the local H degrees weighted by W_I at their roots, modulo
two. To verify the product calculation, isolate the H roots of
J in finitely many intervals disjoint from G roots of I.
Freeze b in the mark equation by linear interpolation to an
interior value of each interval, leaving the H equation
unchanged. Throughout this homotopy use the labels at the
interpolated b for the mark alone. The clopen selection is
compact because the entire interval avoids the t=1 exits of I.
The two equations have independent b values during the
homotopy. They share the genuine diagonal at its original end.
Eliminating q in a Jordan chart gives the H factor.
This weighted sum counts the
ordered G-before-H pairs of [#230 §2](2026-12-15-c4-linked-diagonal-classes.md#2-a-count-that-sees-a-common-diagonal),
so it gives D(I,J) again. The same reasoning applies to unions
of labels with the middle support tests retained.

There are two useful specializations.

* **Both orders fixed (#230).** Start the ordered parity selection
  with only the middle indices at B and Q and their bins,
  grouping the other indices before choosing an odd pair. The
  support and refinement arguments are unchanged. At H roots in
  J, the weight W_I is now exactly the nondefault test (1) modulo
  two when b is in the B bin, and zero outside. Thus an odd
  family of genuine BQC triangles has nondefault slit indicator,
  and the earlier X can be retained on a connected cover. If the
  full original vectors are kept, §2 still gives the marked
  family. One cannot infer a nondefault indicator by forgetting
  labels of an already selected odd class, since the other
  classes can cancel it.

* **Both actual signs (#229).** Use the selected ABC class after
  reversal if required. Keep its B bin and vector, but allow all
  Q orders. At a sufficiently small fixed acute gap its scalar
  G degree for H>0 is odd by the [change of cut in #230 §4](2026-12-15-c4-linked-diagonal-classes.md#4-a-second-choice-retaining-opposite-actual-signs).
  Summing the jumps of W_I times the indicator of H>0 gives
  zero over the chart, because W_I vanishes at both ends.
  The jumps on the G roots of I give that odd count. The other
  jumps give precisely the marked degree over all H roots
  weighted by W_I, so it too is odd. The sum can be taken on
  finite disjoint isolators of the compact selected G and H
  root sets, which are disjoint by square exclusion. If the
  chart ends themselves are H roots, truncate where W_I is
  already zero. For an indicator selection, restart #229 with
  just the order, middle winding index and B bin. The two sign
  degrees are still separately odd for some such nested
  selection by additivity, followed by the same odd-child
  refinement. Use k=n_B or k=1−n_B as in §3. Reversal exchanges
  the names of the signs but preserves both parities. Here too
  (1) selects an odd H count and gives an earlier mark on a
  connected cover by nonzero fiber degree.

Even with full vectors, W_I is locally constant on H=0
because A* misses Γ there. Its value is zero at the B cuts by
the support test. The weighted sum shows that the selected H
roots with W_I=1 have odd degree. Thus the component projection
argument applies first to these H roots over a compact gap
interval and then to the selected X marks over that same
connected base. Distinctness of all four genuine points follows
from §1. No statement identifies the odd pair of #230 with
the actual-sign selection of #229.

**Varying the path to the missing point.** On each of those
same H diagonals the odd mark degree survives replacing Z(t)
by B+w(t)v, where w is a continuous path from 1 to α with

    Im w(t)>0,     Re w(t)≥0,     |w(t)|≤1     for 0<t≤1.

The straight homotopy from the original path stays in these
bounds. Thus XBC stays noncollinear at every mark, the angle
at B is at most 90°, and the same earlier-parameter and bin
exclusions apply. The endpoints do not change. This proves
the assertion by homotopy invariance. Over any compact
connected parameter space of such paths with continuous
evaluation, the product of that space with the chosen H
family is connected. The mark degree on each fiber is odd,
so one connected family of marked solutions covers this
product. The bound on |w| is used to keep the original span
and supporting disk estimates.

**A fifth point for the middle-index selection of #230.** On
its connected H family one has B Q C in that order and N≠0 by
(1). Run the incoming-arc degree of §4 instead on C to Q and
on Q to A*, both along straight segments. The two degrees
add to N. Indeed the two segment argument changes about B
are −45° and 90°, and Q is an outgoing point off the slit.
Equivalently the triangle C Q A* avoids B and gives a
homotopy of these paths relative to their endpoints. The
degrees are constant on the connected H family, since the
three endpoints are all off the incoming arc and the outer
cut at L still clears the whole triangle. At least one of
the two segments has nonzero degree on that entire family.
Over the marked family already carrying X, apply component
projection once more to this segment. It supplies an earlier
genuine point on either the open square edge CQ or the open
diagonal QA*, with the same choice throughout. It differs
from X since the segment interiors miss the open edge CA*.
No winding class is prescribed for this fifth point. This
corollary uses N≠0, which need not follow from the parity
of a single full-vector class.

## 6. Scope and the remaining step

The new point X is on the open missing edge. At fixed protected
gaps t stays away from 1. The slit counts changes of integer
along an edge or across a set of diagonals. It does not make
the two actual missing signs occur on a single connected set of
genuine noncollapsed G triangles. A test of any proposed further
step is whether it still works for a single earlier transverse
intersection in the middle of the edge, with no endpoint
contact. Such an intersection already gives unit slit degree.
One still needs to force the missing endpoint or derive a
contradiction from continuation of the selected marked families.
C4 and ROOT remain open.

**Review.** Euclid developed the slit and marked arguments.
Degree checked the bank convention and the clopen degree
calculation and suggested the path and fifth-point arguments. These are
paper calculations without new Lean verification.
