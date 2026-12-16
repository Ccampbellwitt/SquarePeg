# Six distinguished triangle families below the exchange length

Assume a positively parametrized square-free Jordan curve. Write e
for the exact exchange length and use the closed pair cylinder
and [separation theorem](2026-12-15-c4-exchange-length.md). The
components U₀ and U₁ of {|chord|<e} containing the closed end circles
at gap 0 and 1 are distinct, relatively clopen in this open subset
and contain whole end collars. Indeed the cylinder is locally
path connected, the level carrier separates its ends, and the end
circles are compact. No assertion that there are just two components
is needed.

Use a genuine elegant triangle Q,C,B in positive cyclic order, B−Q =
i(C−Q), with leg L=|C−Q|, and normalize to Q=0,C=1,B=i. The missing
point A*=1+i is off Γ. Use [the elegant slit](2026-12-16-c4-elegant-slit.md)
and the [signed proper-line bound](2026-12-16-c4-ordered-marks.md).
A mark W on the arc C to B is inward if W=t(1+i), 0<t<1, and
outward if t>1. Retain only marks elegant relative to Q,C,W,B.
Use p for the mod-two degree of the inward equation on this arc.
The outward parity is 1−p by the full-ray identity. These weights
are locally constant on the genuine elegant parents. For L≤e,

    |CW|=|WB|=L sqrt((1−t)²+t²)<L

for every inward mark. Therefore split the inward degree into
weights pᵢⱼ, i,j∈{0,1}, by membership (C,W)∈Uᵢ, (W,B)∈Uⱼ.
Other components may be ignored. Each weight is locally constant
on the parent space through L=e by compact isolation. Explicitly
the original fiber variables are the open C-to-B arc parameter
and t. At any fixed nonzero triangle the potential collisions at
t=0 or t=1 are excluded by the order and square exclusion,
respectively. The same holds across compact positive slabs. The
strict distance bound thus keeps the chamber tests clopen there,
also at e.

**Claim.** At every 0<L<e there are at least six distinct elegant
parents, with the following labels. The middle two slots in the
table are the chambers for (Q,C) and (B,Q), respectively.

    name      QC   BQ    p     (p₀₀,p₁₀,p₀₁,p₁₁)
    QC-in      1    0    1         (1,0,0,0)
    CW-in      0    0    1         (0,1,0,0)
    WB-in      0    0    1         (0,0,1,0)
    BQ-in      0    1    1         (1,0,0,0)
    QC-out     1    0    0         (0,0,0,0)
    BQ-out     0    1    0         (0,0,0,0)

Each selection has odd mod-two degree in the three parent
parameters for the two triangle equations and |CQ|−L. Each
therefore has a compact connected family covering any prescribed
compact subinterval of (0,e). On those families the indicated
odd marks can also be retained on connected covers. At L=e the
conclusion without the two leg chambers still gives at least four
distinct parents with three different inward patterns and one
outward pattern.

## Initial counts on a tiny physical cut

First consider the four-variable marked equation on Q,C,W,B
in this positive cyclic order. These are the two real triangle
equations, and the two coordinates saying that the actual W equals
Q+t(1+i)(C−Q), with t one additional variable in (0,1).
Select elegant marks. In the open chamber write d₁,d₂,d₃,d₄ for
the successive forward gaps QC,CW,WB,BQ, summing to one.

At a fixed dⱼ=d₀ with 1/2<d₀<1 the marked degree is odd for
each j. To check compactness, any limiting configuration with a
collision has either L→0 and all four parameters coalescing,
or W approaching Q at t=0. In the latter case the two arcs
between W and Q contain C and B separately, so inverse continuity
also forces collapse. A noncollapsed t=1 would give a square.
At collapse exactly one limiting gap is 1, incompatible with
the cut. The same compactness works on all sufficiently close
embedding homotopies at the cut.

Pass as in the elegant slit proof to one sufficiently late smooth
generic approximation at that fixed cut. In dⱼ≥d₀ the only
extra face is t=1. Total collapse for this smooth curve cannot
occur by the local graph exclusion for the right triangle, and
the same partial-collision checks apply. At t=1 the four real
equations are transverse square equations in the four vertex
parameters. Each elegant square orbit contributes exactly once
for the specified j, since all four parameters cluster in an arc
of length less than 1−d₀, and exactly one cyclic labeling puts
the unique long gap in that slot. The marked isotopy restriction
is clopen through this face, and its smooth orbit count is odd.
Boundary degree thus gives the asserted oddness, with transfer
only at fixed d₀. The same argument **without W** gives zero
degree of the elegant triangle alone on any cut placing one of
its three gaps at d₀. In that three-variable argument there is
no square face and smooth local graph exclusion ends the continuation.

For sufficiently small positive ℓ replace the gap cut by L=ℓ
inside the part dⱼ>d₀. Indeed on roots at dⱼ=d₀ the continuous
function L has positive minimum if the cut is nonempty. Take
ℓ strictly smaller. The compact part with dⱼ≥d₀ and L≥ℓ
has just these two disjoint faces. Boundary degree gives the
same parity on both. One precise model for this boundary rule
adjoins two nonnegative variables u,v and two equations
dⱼ−d₀−u=0, L−ℓ−v=0, in a compact isolator with no roots on
the other boundaries. Apply the mod-two boundary formula on the
faces u=0 and v=0 and eliminate the remaining slack variable.
This applies also to the parent triangle counts. No statement
about a homotopy of cuts valid on the whole chamber is needed.

All marked roots at tiny leg have exactly one long gap. This
follows by uniform inverse continuity, since all normalized
distances of the four vertices are bounded. For a parent with
QC or BQ long, all inward marks preserve that gap because the new
point is inserted in the complementary short arc.
Consequently p=p₀₀ there. For a parent with CB long, each inward
mark either has CW long or WB long, corresponding to the earlier
or later arm. In particular the respective mod-two weights are
p₁₀ and p₀₁. They cannot both be odd. Indeed choose a point
of Γ farthest from Q. It lies on the long C-to-B arc away from
both clusters of hits and has a proper exterior radial ray missing
the normalized square. Apply the ordered-marks bound to each
half of the arc, reflecting across QA* and reversing orientation
for the second application. With the same traversal C toward B
the two signed counts are each 0 or 1 because reflection and
reversal of the tested arc both negate the determinant. Their sum is
the full signed inward count. This count is at most one, because
the full lift of the C-to-B arc is a proper simple line in the
universal covering plane and the lifted diagonal crosses it with
net count at most one, truncating just beyond Q. The eligible
sheet is exactly the elegant sheet by the ordered-ray argument.
Thus the two nonzero patterns over the long CB face are disjoint.

To pass from marked to parent counts apply the fiber degree
calculation of the elegant slit proof. At the cut L=ℓ each
marked count is the parent degree weighted by the mod-two
mark degree in that slot. The parent variables are Q,C,B and
the fiber variables are the fourth parameter on C-to-B and t.
Compactness protects the fiber boundaries and membership in
the chosen long gap. Near each parent root isolates persist
by continuity and openness of the mark labels. Perturb just
the parent equations slightly to have finitely many regular
zeros there, use the product rule with the fiber frozen near
each such zero, and sum. Therefore each of the four inward
rows has odd parent degree. Since the entire QC-long and
BQ-long triangle counts vanish, subtraction gives the two odd
outward rows. At tiny ℓ the chamber memberships in the table
are precisely those long-gap tests, by the two end collars.

## Continuation and its limit

The parent roots with ℓ in any compact positive slab ending at e
are compact and noncollapsed. On slabs strictly below e all table
labels are clopen, including the two leg chambers. Hence the six
degrees persist by homotopy invariance. Apply clopen component
projection to each odd count over such a slab. The inward or
outward marks can be retained by a second projection over that
connected base. The outward ray can be truncated uniformly on
the slab by boundedness of the curve and the positive minimum
leg. At e take Hausdorff limits of the six marked families over
[δ,e−ε] as ε decreases to zero. Every limit still covers [δ,e]
and preserves all the mark parities, because the two distances
of an inward mark from C and B are strictly below e. The legs
themselves now have length e, so the two leg chamber labels may
be lost. The four asserted surviving patterns remain distinct.

In particular a connected parent family joining the tiny CW
and WB types must have a leg strictly above e. More precisely
its marks must encounter a boundary of one of their chambers,
since otherwise their degrees would be locally constant. At
such a boundary an inward mark has |CW|=|WB|=e, so L>e.
This is an obstruction to exchanging the two flags on a family
of small maximum leg. It does not yet contradict square exclusion.

## Beyond the threshold and possible collisions

In fact CW-in and WB-in each persist to a common length strictly
greater than e if one forgets the leg chambers. On the entire
parent space in a positive slab containing e, all inward marks
satisfy |CW|=|WB|<e after shrinking the upper endpoint to e+η
for some η>0. Otherwise compactness gives a limiting inward mark
at e violating strictness. Combine this with the original tests
for L<e. Now impose just the p and pᵢⱼ columns of the CW-in or
WB-in row. On the tiny physical cut each of these tests by itself
selects precisely its original row. Its odd degree therefore
persists across e to e+η, as do the component and mark projections.

For each fixed parity p, take the two sets of QC and BQ parents
of that parity in the table, restricting to e/2≤L<e. If their
closures meet at e then a single triangle witnesses

    (Q,C), (B,Q) ∈ closure(U₀) ∩ closure(U₁).

Both pairs must belong to **every** exact exchange carrier K.
In fact, off K a sufficiently small connected open neighborhood
of such a pair would meet both components. Its union with U₀
and U₁ would give a connected sweep joining the ends and avoiding
K, impossible. Exchange gives (C,Q),(Q,B) as well. Thus the
overlap forces two perpendicular chords of length e from Q,
unavoidable simultaneously by any choice of exact carrier.
A regular C¹ neighborhood at Q would rule out the overlap.
One chord would have a nonzero derivative of squared length
in the Q variable. For this chord the continuous distance
function near the pair is strictly monotone in that variable,
uniformly in the other endpoint. Hence its strict sublevel is
locally a continuous subgraph (or epigraph), which cannot have
the pair in the closure of two distinct sublevel components.

If neither parity has such an overlap, the six closures give
six distinct parents at e. This does not assert separate
continuation of those four leg-labelled rows past e, since a limiting
point could also be approached by a parent outside the table.

## Oriented matching with the mark retained

At sufficiently small ℓ consider the compact inward elegant marked
zero space over L≥ℓ. The four disjoint end sets at L=ℓ are labelled
QC,CW,WB,BQ by the long gap. Form a graph on these four labels, joining
two when a single connected component meets both ends. This graph
is either connected or exactly one of the two matchings

    CW—WB and QC—BQ,     or     CW—QC and WB—BQ.

In particular there is either a component joining CW and WB,
or a component connecting CW to a leg slot and one connecting WB
to a leg slot. The latter two leg slots need not be different.
Each indicated transition forces both corresponding directed
chords to meet any given exact carrier on that same component
as their gaps pass between opposite collars. In a CW—WB transition
both hits occur with L>e. In a transition between a leg slot
and a mark slot, one hit occurs at L=e and another at L>e,
necessarily at different parents. For instance in a CW—QC
transition (C,W) and (C,Q) both meet K by exchange. Throughout
the component the directed gaps obey g(C,W)<g(C,Q), while the
physical distances obey |CW|<|CQ|. This comparison is not a claim
of monotonicity along the component.

To prove the matching orient the free chamber by the four cyclic
parameters in the order Q,C,W,B and then t. Use the same ordered
four residual coordinates on every cut and append the scalar cut
equation last with the same sign. The **integer** degrees at the
four tiny ends are

    a, −a, a, −a

for the same odd integer a. Indeed use the oriented boundary
identity in the tiny-cut proof. Transfer from the cut dⱼ=d₀
to the physical cut has a fixed sign independent of j because the
two outward normals correspond to decreasing dⱼ and decreasing
L on their respective faces. The cut comparison with a single
late smooth approximant is likewise oriented, now with decreasing
dⱼ and increasing t as the outward tests. All these signs are
common to the four calculations. On the t=1 face the linear map
from four complex image coordinates to the two complex residuals
is surjective and complex-linear. Its kernel (the square equations
including constant configurations) is invariant under cyclic
permutation. Thus the induced change on the two complex residuals
has positive real determinant. The cyclic change of the four
**real parameters** has determinant −1. The signed contributions
of each square orbit therefore alternate when the long gap is
placed in consecutive slots. This proves the formula without
assigning an integer sign to an unlabelled square orbit.

For any clopen subset of the compact marked zero space, the
sum of its four localized signed end degrees is zero, by the
oriented boundary identity on an isolator. There is no top face
after taking a physical upper cutoff greater than the diameter.
Consequently every nonempty proper collection of the four labels
having nonzero degree sum is joined to its complement by some
component. Otherwise compact quasicomponents would give a clopen
partition separating the two collections. Accordingly each graph component
has sum zero. As all four degrees are nonzero, the only disconnected
possibilities are the two indicated matchings. Signed contributions of different components
at one slot can cancel, so the connected case alone does not give
a perfect matching.
