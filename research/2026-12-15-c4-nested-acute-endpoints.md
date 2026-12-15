# C4 · Nested diagonals at a common acute endpoint in both gap orders

**Paper theorem under square exclusion.** This uses the first
[linked diagonal count](2026-12-15-c4-linked-diagonal-classes.md)
of #230. It does not use the minimax family of #225 or assume that
its two returns can be identified. The new ingredient is to vary
the two gaps **independently** and count coincidences of one endpoint.
C4 and ROOT remain open.

## 1. What can be made simultaneous

Use one fixed positively parametrized square-free Jordan embedding
γ of period one. Write ρ for signed distance, positive inside, and put

    α=(1+i)/2,  β=(1−i)/2,
    B=γ(u), C=γ(u+g), A*=B+α(C−B), Q*=B+β(C−B),
    G(u,g)=ρ(A*), H(u,g)=ρ(Q*).

Use increasing acute parameters in a short lift. At a G contact we
require A=A* **before** B,C. At an H contact we require Q=Q*
**between** B,C. The right vertices are A and Q respectively. The
other completion is missing. A diagonal here means its ordered pair
of acute parameters. Its gap is the difference of these parameters.

There is a position z with the following property in **every**
neighborhood. Take the two linked classes I,J of #230 at a sufficiently
late stage there. They have fixed respective orders ABC and BQC,
fixed winding vectors and nested middle bins converging to z. One
can choose a direction, initial or terminal, such that **both** of
the following pairs occur.

| Larger gap | Smaller gap | Shared endpoint |
|---|---|---|
| G in I | H in J | both initial, or both terminal |
| H in J | G in I | the same direction as the first pair |

For every sufficiently small h>0 both smaller gaps can be prescribed
as h. Each larger gap is strictly greater than h. Thus the two acute
intervals in each pair are nested. For example, in the first row with
terminal sharing the actual parameter order is

    a < b_G < b_H < q < c,

where a and q are the right vertices' parameters. The first row
with terminal sharing always exists, even if the common direction
in the table is initial. Passing to a subsequence allows the common
direction to be fixed through refinement.

The two rows can be taken together in a compact connected family
over each compact interval of h in range. The shared positions in
the two rows are **different** when the smaller gaps agree. Their
relative order is fixed on that family. All legs, the two excesses
of the larger gaps over h, and the separation of the two shared
positions have strictly positive minima there. The four missing
signs are individually constant there. No prescribed relation between
the signs is asserted. The same conclusions about coverage and
connectedness hold for a compact rectangle of independently prescribed
small gaps, with the separation of shared positions asserted only on
the equal-gap part. Section 6 makes both inner
diagonals part of **one alternating quartet** at h. Section 7 gives
a physical scale version.

## 2. Starting degree and the effect of unequal gaps

Fix the stage and a common chart with margins as in #230. Work only
at gaps so small that the classes are isolated, all three parameters
are interior to the chart, and all root spans tend uniformly to zero
as the gap tends to zero. This holds separately for both classes by
compactness and inverse continuity. Each class can be subdivided by
its own later lists of supporting contacts, lowering its admissible
gap as needed. The **other** class need not be subdivided.

We use three facts proved on paper in
[the linked count](2026-12-15-c4-linked-diagonal-classes.md) and
[the scalar comparison](2026-12-15-c4-connected-diagonal-region.md#5-a-forced-second-family-of-the-complementary-triangles).

* At every sufficiently small fixed positive gap each class separately
  has scalar degree zero in the start variable, even after subdivision.
* At equal gaps the mod-two product degree restricted to u_G < u_H
  is one for I,J. Denote ordered degree by D. It is finitely additive
  on subdivisions of either class. A common positive cut below all
  the finitely many thresholds suffices. Reversing the inequality
  leaves the same parity because the unrestricted product is zero
  and equality would give a square.
* A cut of its own list excludes the middle parameter, even at the
  cut itself. In particular B is the **initial** endpoint of the
  G diagonal, and the H middle parameter is q, not an acute endpoint.

Use X for the class whose gap g will vary and Y for the other class
at gap h. The letters here represent either assignment of G and H.
Suppose D(X,Y)=1, allowing finite subdivisions and unions. Choose
a positive upper gap d in the range of X. For 0≤t≤1 set

    Δ=(u+t g)−(v+t h),

where u and v are the starts of X and Y. Suppose at g=d no selected
X root projects by u+t d into a closed interval containing all
selected v+t h. This is a **single interval** including the spaces
between the latter projections. At g=h the ordered degree on Δ<0
is one. At d it is zero. Indeed isolate the two groups of X roots
to the left and right. The selected product there is the left
group times the whole Y class, which has degree zero.

The resulting boundary degree is odd for the three equations

    X(u,g)=0,     Y(v,h)=0,     Δ=0,     h<g<d.                 (1)

Here h is fixed. For precision take the wedge h≤g≤d, Δ≤0 within
the chart and isolate the two root classes. There is no product
root on either corner with Δ=0 by square exclusion and the upper
separation. Chart ends and boundaries of isolators miss selected
roots. Apply the mod-two boundary degree formula for the first two
equations on this three-dimensional region. One can first isolate
on the compact positive slab, then perturb off the isolating
boundaries to smooth transverse equations on the three faces and
interior. The compact zero one-manifold has even boundary count.
On the sloping face eliminate u using Δ, whose u derivative is one.
This is the localized product degree with the additional equation Δ
by the product rule, hence also the degree of (1) for continuous
residuals. The argument only requires the **equal** gap slice to be
free of coincidences for all common projections. At unequal gaps
coincidences are precisely what is being counted.

At t=0 or 1 this is an actual common initial or terminal acute
vertex. For intermediate t it gives

    v−u = t(g−h),    (u+g)−(v+h) = (1−t)(g−h).

In particular a common fraction of both parameter intervals can
vary through a whole one-sided interval adjacent to the chosen
endpoint, by strict separation at the upper cut and compactness.
Only at the endpoint does this fraction itself give a shared vertex.

## 3. Finding an upper cut without assuming radial control

Here are the tests on one position p. All positions are interior
to a chart [l,R] of length less than a period, and the requested
upper bound r>0 is arbitrarily small with [p−r,p+r] in that chart.
A test succeeds if there is some gap in (0,r) with **no** contact
of the specified order at p in the specified endpoint role.

**G terminal always succeeds.** Let f(t)=|γ(p−t)−γ(p)|. Choose a
small a>0 so f(a) is below the positive minimum on [r,p−l].
Minimize f on [a,p−l]. At the minimizing t<r a G contact would
give an earlier point at distance |β|f(t)<f(t). This is impossible.
This is [terminal_germ](../SquarePeg/TerminalGerm.lean). Even
arbitrarily many radial returns are allowed.

**If H terminal fails, both initial tests succeed.** Set
x(s)=γ(p−s)−γ(p), y(s)=γ(p+s)−γ(p). Failure means every sufficiently
small s>0 has x(s')=αx(s) with 0<s'<s. If G initial also failed,
the same multiplier α would map the outgoing germ into the incoming
one. Both images contain initial pieces of the incoming germ by
connectedness, hence coincide somewhere off zero. The similarity
and γ are injective, a contradiction. See
[pin_overlap](../SquarePeg/PinOverlap.lean).

If H initial failed, each y(s) would have βy(s) on the same outgoing
arm strictly nearer in parameter. Denote the two induced maps by
T,S on a small closed parameter interval starting at zero. They are
continuous by the compact inverse, fix zero and preserve positivity.
On the parameter square minus the origin the secant x(u)−y(v) is
nonzero by injectivity. Lift its **doubled** argument, using the
contraction to the far corner. On the two positive axes the one-step
increments of this lift under (T,S) are constant by continuity.
Their exponentials are i and −i. Four steps multiply both physical
arms by −1/4, so the four-step increment of the doubled argument
has exponential one throughout the punctured square. It is constant
by connectedness. On the axes it equals four times the respective
one-step increments. Those increments would be equal, impossible.
[SpiralPins](../SquarePeg/SpiralPins.lean) supplies the lift and
derives the reparametrizations.

Thus at **each** p both orders have successful tests in at least one
common direction, with possibly different test gaps. This is
[acute_tests](../SquarePeg/AcuteTests.lean). We still have to make
the tests apply to the ordered counts, whose limiting positions
might at first appear unrelated.

## 4. Synchronizing two different sets of cuts

Write D₁,D₂ for the dense unions of the two refining lists in the
chart, extending each outside the chart by all exterior real points.
For x in the first list use Iₓ for the portion of I with b<x. For
y in the second use Jᵧ for the portion of J with q<y. These are
finite unions at an appropriate stage. Compute the binary counts

    P(x)=D(Iₓ,J),    Q(y)=D(I,Jᵧ),    F(x,y)=D(Iₓ,Jᵧ).

Here Q(y) is a count, distinct from the marked vertex Q. The two
marginals take both values since they go from zero to one across
the chart. Crucially,

    x<y  implies  F(x,y)=P(x),
    y<x  implies  F(x,y)=Q(y).

Indeed the omitted rectangle involves middle positions separated
by at least |x−y|. Take the common gap smaller if necessary. The
acute starts are then strictly ordered throughout that rectangle.
Its ordered degree is zero, either by emptiness or by the zero
scalar degrees. We need no equation when the cuts coincide.

A transition means a position with both values on the relevant
list in every neighborhood. There is a transition p of P and a
transition of Q, by density and connectedness. At **any** transition
of P we may keep J fixed as the larger-gap class and localize the
smaller I portion to an arbitrarily small interval about that
transition while retaining odd D. Take two first-list cuts there
with different counts and subtract. Likewise a transition of Q
allows I to stay fixed with J localized. These options generally
start with different positions.

If the H terminal test succeeds at p, use it there with J fixed.
The G terminal test always succeeds, so use it at a transition of Q
with I fixed. Otherwise the H and G initial tests both succeed at p.
Use the H initial test there. For the other comparison there are
two possibilities.

* If p is also a transition of Q, use the G initial test at p.
* Otherwise **some fixed** first-list cut x has a transition of
  F(x,·) at x on the second list. Indeed, if every such function
  were locally constant there, then on any open interval with Q
  constant on the second list, take a first-list cut x and choose
  second-list cuts y<x<y′ close enough to x inside the interval.
  The preceding relations give P(x)=F(x,y′)=F(x,y)=Q(y). Thus P
  would also be constant there. This contradicts the transition
  at p. Keep Iₓ fixed and shrink J around x. Choose one positive
  upper gap inside the range of the **fixed** cut x. All selected
  G starts are strictly below x with a uniform margin, by the
  middle cut exclusion and compactness. This supplies the G initial
  test for this restricted selection. Such an x is in the chart
  since F(x,·) changes there.

The two dense lists may be disjoint. The proof does not pass a
shrinking gap threshold to a positive limit. See
[CutSynchronization](../SquarePeg/CutSynchronization.lean) and
[nested_tests](../SquarePeg/AcuteTests.lean) for the formal
transition and endpoint alternatives.

## 5. Applying the tests to both comparisons

For each test just obtained, first **fix** its admissible upper gap
d and larger-gap selection X. The corresponding projected roots at
that gap are compact and miss the test position. They miss a closed
interval around it. Now choose the two cuts for the smaller class
strictly inside that interval with odd difference, using §4. All
its projections for sufficiently small h are strictly inside the
interval by uniform convergence to their respective middle positions.
Thus §2 applies uniformly for small h and for t in a fixed closed
one-sided neighborhood of the selected endpoint. In the split case
the larger class Iₓ has its own possibly smaller d. The order of
these choices is essential.

This gives odd degree in (1) for each row in the table. We can also
always run the first row at the terminal endpoint alone by using
any transition of Q. In each construction all labels stay within
the parent pair I,J.

For a compact rectangle of positive h values in range, also allowing
the two fractions to vary independently in their closed ranges,
multiply the two systems (1). The total degree on each fiber is odd.
All selected product roots form a compact set. They avoid every
gap face by §2 and stay in the chart with clopen root labels. For
any clopen part the local degree is constant over the base by excision
and continuation over a common isolator near each base point. It is
zero if a fiber is missed. Thus one compact connected component
projects onto the entire base by
[full_projection](../SquarePeg/DegreeComponent.lean). This works
also for the equal-gap diagonal of the base by applying the argument
on that base directly. For equal smaller gaps and equal fractions
the two inner diagonals cannot project to the same point. Otherwise
both acute endpoints agree and the complementary residuals vanish
there, a square. Compactness and connectedness now give the stated
separations and fixed signs. One can fix the signs and the order of
the inner diagonals on successively larger compact subintervals by
a finite subsequence choice, without identifying the components.

## 6. Both nestings on one alternating quartet

We can make the two **inner** diagonals members of a single ordered
alternating quartet from the same classes I,J at gap h. Together
with the two larger-gap contacts this gives **six distinct genuine
triangles** in one compact connected family. Merely taking a product
with an independent quartet would not give this conclusion.

Here are the details. For each row of the table, mark the smaller
class used in §5, which may be a subcollection of the full parent
class. At one of its roots (v,h) count the possible larger contacts
by the mod-two degree in g on h<g<d of

    X(v−t(g−h),g)=0

with the chosen larger labels. Use the common endpoint value t=0 or
t=1 for now. The substitution eliminates u in (1). This count is
locally constant on the selected smaller roots. At the lower limit
the residual cannot vanish by square exclusion. At the upper limit
the selected roots are absent by separation. Over compact positive
h ranges the larger selection is compact in the open interval
and clopen among roots by the fixed labels. Thus an isolator at
one smaller root works at all sufficiently close smaller roots by
excision, with moving ends still outside the isolator. Extend the
binary mark by zero on the rest of that parent class. This preserves
local constancy since the smaller selection is clopen. The same mark
works for every nearby fraction t allowed in §5 by homotopy.

For each parent class the scalar degree of its **marked** roots
on the row h is odd. This is the projection of (1) to v. To justify
the product rule even on a connected interval of smaller roots,
work on the compact smaller selection of §5. The larger selected
degree extends locally constantly to a neighborhood in v. Indeed
compactness preserves the two end exclusions there. Inside the
larger gap interval the class labels still refer to actual larger
roots and persist by the same clopen selection, even when v is no
longer a smaller root. Isolators can therefore be chosen locally.
Shrink the neighborhood to keep different marks separate.

Perturb the smaller scalar test by an arbitrarily small piecewise
linear approximation with finite simple zeros in its isolator.
Keep the larger equation fixed. The relevant smaller zeros stay
in the chosen neighborhood throughout the homotopy by compactness.
At each final simple zero a product neighborhood and freezing v in
the larger equation give its mark as the contribution. Summing gives
the asserted marked scalar degree. This argument does not assume
isolated zeros for the Jordan curve.

Use the [crossing word](2026-12-15-c4-connected-diagonal-region.md#7-keep-the-class-in-the-ordered-quartet)
of the two **full** parent classes on a row, with the mark and actual
missing sign in each letter. It remains constant after reduction on
the small gap range. Inverse cancellation preserves the marked parity
for each color, so the reduced word contains a marked G and a marked
H. Its unmarked color sequence has a four-letter alternating
subsequence by the original odd D(I,J) and the even totals. Any
prescribed marked G and marked H can be included in such a
subsequence. Insert one position at a time, keeping both positions
of the opposite color. For instance in G,H,G,H a new G can replace
the first G before the first H, replace the second G between the
two H positions, or be appended after the last H while dropping
the first G. Exchange colors or reverse the order for the other
cases. [MarkedAlternation](../SquarePeg/MarkedAlternation.lean)
checks this finite selection.

Take the four distinct tree edges of that subsequence. Their
ordered product degree has absolute value one as in
[§3 of the linked count](2026-12-15-c4-linked-diagonal-classes.md).
Attach one larger equation to each of the two designated marked
positions. Each contributes odd degree, so the joint six-contact
degree is odd by the same projection argument, now perturbing the
four smaller equations on an isolator of the ordered edge selection.
The root set over compact positive gap intervals stays away from
equalities of successive inner coordinates. The two larger equations
depend on their own marked positions and have independent larger
gap variables. The component argument of §5 now applies to this
joint system. It allows both nearby fractions to vary independently.
At the endpoint fractions both coincidences are genuine shared
vertices. On a common row the two outer triangles differ from every
inner triangle by gap. They differ from each other by the equation
for the right vertex on an increasing diagonal.

## 7. Physical scales

In (1) we can additionally vary the smaller gap h and impose a
sufficiently small positive target for the physical leg of the
**inner** triangle. Indeed choose an admissible upper h once.
The minimum leg at this gap over the closed coordinate range is
positive. At h tending to zero the legs vanish uniformly. For a
compact interval of targets between zero and this minimum, truncate
at a common small lower h and homotope the last equation to h minus
an interior constant. The signs on both truncations are strict.
The other faces are protected by §2. The resulting degree is odd.
The same product argument gives joint coverage for both inner
legs or for one leg and one gap. Equal physical legs alone need
not give equal gaps or separation of the two shared anchors.

Now use the four inner contacts of §6 with the two designated
positions. Keep their four distinct directed edge assignments in the reduced word. Each
assignment by itself has signed degree ±1 at every sufficiently
small fixed gap by cancellation of inverse traversals. Thus the
four assignments persist jointly even at independently prescribed
small leg lengths, without endpoint order. Carry along both larger
contacts by the projection argument of §6, since the marks hold
throughout the entire small positive gap range. There is also a physical
scale for which we can retain order. Put

    L(u,v) = diam γ([u,v]),       λ(u,v) = L(u,v) + ε(v−u)

for ε>0. On a compact positive target interval sufficiently low,
transport the ordered degree from gap to λ by linear interpolation
of the gauges. Use one gap variable per triangle. Truncate as above,
taking 0<ε≤1 and using as upper-edge bound the minimum of the fixed
positive upper gap and the minimum diameter on that entire gap row.
The latter is positive by injectivity.
At the gap end eliminating all four gap variables recovers the
ordered product degree of #230. At any time the gauge strictly
increases under proper interval inclusion. Equality of one endpoint
of two selected intervals would therefore force equality of both,
impossible by distinct edge assignments. Hence the ordered degree
persists. It gives a compact connected family spanning the target
interval for every such ε. The six triangles are still distinct.
Each larger interval properly contains its own inner interval,
so its gauge exceeds that of every inner interval.

Pass to zero ε in the compact protected space of labelled quartets,
including the target and ε as coordinates. There remains a connected
family covering the interval at **equal subarc diameter**, with both
endpoint orders weak and at least one strict inequality for each
pair. Include the two larger contacts in the compact space before
passing to the limit. They still exceed their respective inner gaps
and keep their shared endpoints. The two anchors can now agree,
since the inner gaps need not be equal. A diameter plateau can allow a larger
contact to coincide with a different inner triangle. For independent
leg targets the two additional contacts likewise need only exceed
their own inner gaps. [ArcGauge](../SquarePeg/ArcGauge.lean) verifies continuity of
the moving diameter, strict inclusion for the perturbed gauge and
the connected limit by clopen separation. There is no monotonicity
assumption on chord length.

For ordinary leg length, deform gap to leg by the same linear
interpolation. Keep the endpoint orders strict until a boundary
root occurs. If there is no such root for any interpolation time
and any target in the compact interval, the ordered degree and
connected coverage persist at equal leg. Otherwise two consecutive
inner diagonals of **opposite** types share an endpoint. They cannot
share both. At equality of the interpolated gauges the shorter
interval must have at least as long a chord, strictly longer before
the final time. This is the inequality in
[reversed_order](../SquarePeg/ArcGauge.lean). This argument concerns
the first boundary of the ordered region and requires no continuous
selection of a root.

## 8. Remaining obstruction

At each shared vertex the two complementary tests now use diagonals
on the same parameter side of that vertex. Both nestings occur
with the same direction and the same parent labels. However the
opposite nesting occurs at another vertex when the smaller gaps
agree. The boundary calculation cannot simply interpolate from
one nesting to the other inside a single family of genuine contacts.
In particular the opposite signs of the independent selection in
#230 cannot be imported into (1). Nor does the subarc diameter
control the chord from below uniformly as the localization shrinks.
A protected common second endpoint or a contradiction to concentration
is still needed.
