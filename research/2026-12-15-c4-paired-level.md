# C4-G · Two marks on one parent triangle

December 15, 2026. C4 and ROOT remain open.

The [full-circle transfer in K111][K111] produces a connected family of
marks with no real lift of the mark phase. There is a stronger conclusion.
**One connected family of ordered pairs of marks on the same parent
runs from offset zero to offset one.** In particular it attains the
[exchange distance](2026-12-15-c4-exchange-length.md) of the fixed
Jordan curve. No radial order or bound on returns is needed.

**Parent collapse can be excluded on a whole connected family of
separated mark pairs.** The positive lower bounds on the parent leg
and on the distance between the marks are independent of the subcritical
threshold d. The proof uses distance-ratio extensions of the two cut
labels. Its main geometric step, a bound on the travel of connected
families of small inscribed triangles, holds on any Jordan curve.
A separated pair of marks need not contain the missing square vertex.

## 1. Two simultaneous zeros

Let T be connected, Y compact connected and nonempty, and s a continuous
involution of Y. If a continuous real w on T × Y is strictly negative
on one whole fiber and strictly positive on another, then

    w(t,y) = w(t,s y) = 0

for some t,y. Otherwise normalize the nowhere vanishing complex function

    w(t,y) + w(t,s y) + i (w(t,y) − w(t,s y))

to a circle map F. Exchange inverts F. Existence of a continuous real
argument odd under exchange is locally constant in t. Indeed the ratio
of sufficiently close slices avoids the negative real ray uniformly by
compactness of Y. Its principal argument is odd and can be added or
subtracted. The positive slice has such an argument. On the negative
slice any odd argument must vanish somewhere by connectedness, impossible.

[OddLift](../SquarePeg/OddLift.lean) and
[PairLevel](../SquarePeg/PairLevel.lean) verify this, including the
application to every compact connected exchange-invariant family in
the ordered chord band. Pull w back by the endpoint projection and
subtract the desired level. For an embedded circle γ, one positive e
works for every such scalar sweep, since there is an entire exchange
family at distance e. The two zeros are over a **common** t. This
proof alone makes no assertion about their connected components.

## 2. A connected sweep of pairs

Now T is compact connected metric, with a continuous function
W on T × S¹ and a,b in T such that W(a,·) < c < W(b,·).
Write E(r) = exp(2πir). There is a compact connected family P of
triples (t,x,r) in T × S¹ × [0,1], meeting both r=0 and r=1, with

    y = x E(r),       W(t,x) = W(t,y) = c.

Here x,y are absolute circle coordinates. This is a paper theorem
with the following Lean steps.

**Equal heights.** Two continuous real functions f,g on [0,1] with a
common minimum at 0 and a common maximum at 1 have a compact connected
set of equal-height pairs (s,t) joining (0,0) to (1,1). To see this,
suppose a clopen partition of the equality set separated those corners.
Take a continuous function u on the square equal to 0 and 1 on the
two pieces. Paste exp(iπu) on f≤g to exp(−iπu) on f≥g. They agree at
equality. A lift starting at zero, available by contraction of the
square, would end at π along the left and top edges and at −π along
the bottom and right edges. See [EqualHeight](../SquarePeg/EqualHeight.lean).

**From a loop to pairs.** On an annulus with height coordinate in
[0,1], take a loop with angular winding one. Cut it at a minimum and
maximum of height and run both arcs from low to high. For constant
height use any two distinct parameter cuts. Choose angular lifts in
turns agreeing initially. Order the arcs so their final difference is
one. On the connected equal-height family their difference runs from
zero to one. Trim to one compact connected crossing in the closed
strip of differences [0,1]. Indeed if no component joined the strip
faces, separate those faces by a clopen partition in the strip and
adjoin the two closed outer portions to get a disconnection.
[StripCrossing](../SquarePeg/StripCrossing.lean) verifies the trimming,
and [paired_arc_sweep](../SquarePeg/MarkSweep.lean) verifies the
combined conclusion from the two height functions and angular lifts.
Neither the heights nor the difference need be monotone.

**Approximation and return to T.** For each n take a finite 1/n-chain
from a to b. Such chains exist because the reachable set is clopen.
Use its successive entries as equally spaced row labels of a triangulated annulus,
with angular mesh at most 1/n and triangles confined to a single
row interval and angular cell. Sample W−c at vertices, perturb by
less than 1/n to avoid vertex zeros, keeping the end signs, and
interpolate affinely. The zero set consists of disjoint simple
polygonal loops in the interior. There are finitely many since
each triangle has at most one segment, with two incident segments
at each crossed edge and no vertex zeros. At least one loop is
essential. A generic path across the annulus changes sign an odd
number of times, and meets each disk-bounding loop evenly. A simple
essential loop has winding ±1 by the Jordan curve theorem in the
planar annulus. Orient it positively and apply the preceding step.

For each resulting pair replace its common height by the same lower
row label in T, assigning a row height its own label. Keep the first
angle and the real difference r. The two residuals tend uniformly to
zero by uniform continuity of W, since the sample labels in a cell
are at most 1/n apart. Take closures and a Hausdorff convergent
subsequence in the fixed compact product. Both end offsets survive.
Rounding need not be continuous. For fixed n the unrounded pair set
is connected, hence admits arbitrarily fine chains between any two
points. With height steps smaller than one row interval and other
steps at most 1/n, rounded steps in the maximum metric are at most
1/n. The closures therefore admit chains of steps at most 3/n. A
disconnected limit would separate the late sets between two open
neighborhoods a fixed positive distance apart, which is impossible.
This proves the assertion without inserting paths into T.

## 3. What survives on this very family

The two projections (t,x) and (t,y) of P intersect at the end offsets,
so their union S is compact connected in the level. Let β be any
continuous circle-valued function of t. A lift of the mark divided by
β on S would give, by subtraction, a real lift of y/x on P vanishing
where x=y. In turns it differs from r by a constant integer, impossible
at the two ends. This is [pair_essential](../SquarePeg/MarkSweep.lean).
Hence the union meets every continuous section of the mark circle,
since a missing ratio 1 gives a real branch.

The projection of P into the ordered band meets every carrier avoiding
the ends by [sweep_meets_carrier](../SquarePeg/ExchangeChord.lean).
In particular some pair has physical distance e. This holds for the
same S carrying the winding. The section hit and the distance hit can
be at different parents. At the e hit at least one mark has distance
at least e/2 from any given anchor.

## 4. Application to the minimum leg

Use the [minimum essential triangle scale][minimum] in **leg units**
M, on one hypothetical square-free Jordan curve Γ. We assume the
paper input that an essential family exists. As in [K106–K111][K111],
work with a compact connected family T of genuine triangles including
collapse, A,B ∈ Γ, C=A+J(B−A) ∈ Γ, J a fixed quarter turn. Keep the
forward offset u from A to B with both ends attained and L=|B−A|≤M.
Write α for the circle coordinate on Γ. For M/√2 ≤ d < M let D_d
consist of ordered chords (U,V) in the closed band of length ≤d with

    U+J(V−U) ∈ Γ   or   V+J(V−U) ∈ Γ.

Both ends belong. Off collapse square exclusion makes the choice
unique. On the compact physical image the third vertex is continuous
by gluing on the two closed pieces. The relative leg lift below M
from [the minimum argument][minimum] gives a lift of α(V)/α(U) zero
at equality, using opposite signs for the two choices of right angle.
Consequently no component of D_d meets both ends. Partition it into
two clopen pieces D⁰_d,D¹_d containing the corresponding ends. In
a fixed compatible band metric use

    w_d(q) = dist(q,D⁰_d) / (dist(q,D⁰_d) + dist(q,D¹_d)).

This choice of extension matters in Section 5. Subtract the forward
offset of q to obtain a continuous φ_d(U,V) on Γ², zero on the
diagonal since the two end values agree after subtraction. Take

    W_d(t,X) = u + φ_d(A,X) − φ_d(B,X),     c = 1/2.

Identify X with its circle coordinate when using Section 2. The two
collapsed slices give 0 and 1, and there are no collapsed parents
on the level. As in K111, on the level the two chords AX and BX cannot
both belong to D_d, since W_d is congruent modulo one to the difference
of their w_d values. This excludes the midpoint of BC. At X=B,
W_d=w_d(A,B), forcing L>d. Sections 2–3 give a **single connected
pair sweep** P_d with these restrictions on both marks. It reaches
L>d and reaches mark distance e. Compactness gives a positive minimum
L on each P_d, potentially depending on d.

## 5. Small genuine triangles cannot travel across a fixed arc

Here Γ can be any Jordan curve. A family means a connected set of
ordered, noncollapsed right-isosceles triangles inscribed in Γ. For
every η>0 there is a cutoff λ>0 such that on any family with legs
at most λ each vertex projection lies in a parameter arc of length
less than η. No path in the family is required.

For sufficiently small legs the three parameters lie in a common
short arc, by uniform continuity of the inverse parametrization.
There is a unique gap larger than half a turn. Starting just after
that gap, write the three vertices in local order as U,P,V. The
order is locally constant. Let f be the long positive arc from V
to U, and g the short arc from V to U through P, both parametrized
on the unit interval by linear interpolation of the appropriate
parameter offsets. Translate P to zero. Write v=V−P and w=U−P.
The straight segment h from v to w avoids zero since v,w are
nonzero with nonnegative dot product.

Use the winding about zero of f followed by the reverse of h.
It is locally constant on this ordered family. In detail, the arcs
depend continuously on the triangle, by the gap description, and
the loop stays clear of zero at each triangle. Uniformly close loops
are homotopic by straight interpolation off zero. Equivalently, the
quotient of the unit directions on f and h has value 1 at both
endpoints. It has a real lift zero on both endpoints exactly when
the winding is zero, by subtracting arguments of the two paths.
This binary distinction suffices.

**Test at a supporting disk.** Take an open disk of center P+c and
radius R=|c|>0 disjoint from Γ. Suppose the short arc after translation
lies in the open ball of radius R about zero. The winding just defined
equals the winding of Γ about P+c, as follows.

* The long arc avoids the segment from zero to c, since it misses zero
  and the remaining points lie in the open supporting disk.
* The closing chord even avoids the entire ray toward c. If
  av+bw=rc with nonnegative coefficients, a+b=1 and r≥0, then
  |v−c|≥|c| gives 2 v·c≤|v|². Dot the equation with v to obtain
  2a≤r, using v·w≥0. Likewise 2b≤r. Hence r≥1, impossible since
  |v|,|w|<R.
* Move the reference point to c. There replace the closing chord by
  the short arc using straight interpolation, which stays inside the
  open ball about zero of radius R. This gives exactly the original
  curve as a loop.

[SupportRay](../SquarePeg/SupportRay.lean) verifies the inequalities.
[SupportWinding](../SquarePeg/SupportWinding.lean) proves the transfer
for the quotient of directions and agreement on whether winding
vanishes at the two support tests on any preconnected family. The application of Jordan winding
to the two genuine arcs is a paper step.

**Finite barriers.** Both interior and exterior tangencies are dense
on Γ. Approach any boundary point from the chosen domain and take
a nearest point of Γ. These nearest points converge to the specified
point, and the open distance disks lie in the chosen domain. Choose
finite sets of each kind with parameter gaps less than η/3. Make
λ small enough that every short arc has parameter length less than
η/3 and physical diameter less than the minimum of the finitely
many radii. The latter is possible by uniform continuity in both
directions. Take η<1/2 without loss of generality.

At a middle vertex in the interior set the test gives nonzero
winding. At one in the exterior set it gives zero. Connectedness
therefore excludes an entire one of the two finite sets from the
middle projection. That projection lies in a single complementary
interval, and adding the short arc bounds gives the claim for all
vertices. In fact there is a **finite relatively clopen partition**
of the whole genuine small-triangle space with this control. Partition
first by local order and zero versus nonzero winding, then by the open
interval of the avoided finite set containing the middle vertex.
The partition need not extend to collapsed triangles.

## 6. Uniform protection on the actual marked level

Fix the hypothetical square-free curve and the tests of Section 4.
For every anchor a∈Γ, some mark Z fails **both** directed contact
tests for (a,Z) even without any length bound. Otherwise, at a point
farthest from a the candidate Z+J(Z−a) multiplies the radius by √2,
so a+J(Z−a) must be genuine. Repeat at the same maximum radius to get
four square vertices. See [AnchorRotation](../SquarePeg/AnchorRotation.lean)
and the full-turn consequence [square_of_fixed_pair](../SquarePeg/MarkSweep.lean).

The two candidate points depend continuously on a,Z. Choose finitely
many open neighborhoods U_i covering Γ and nontrivial closed parameter
arcs G_i so both tests fail on the product of the closure of U_i
with G_i. These products avoid equality. Choose the neighborhoods
and arcs small enough to have positive clearance, and take a Lebesgue
number of the cover in parameter coordinates.

**Uniformly omitted arcs.** For all sufficiently small positive
parent lengths, A∈U_i implies W_d(t,X)≠1/2 throughout G_i, uniformly
in d and in the partitions of Section 4. Indeed the band points AX
on this compact product have positive distance from the full closed
test set, hence from both partition pieces. For B close to A the BX
points are uniformly close to the AX points in the band. Both
distance functions are 1-Lipschitz and their sum is bounded away
from zero here. Thus w_d(A,X)−w_d(B,X) tends uniformly to zero,
as does the difference of the two forward offsets. Consequently
W_d−u tends uniformly to zero, and the distance of u to {0,1} tends
uniformly to zero. This argument makes no equicontinuity assertion
near a chord satisfying a contact test.

Fix ℓ>0 so this omission and the finite partition in Section 5 apply
for 0<L≤2ℓ, with the first projection of each part contained in one
U_i. Assign such an i to each part. There is ε>0 with 4ε less than
the length of every G_i and ε<1/4. On **every** connected crossing
of ε≤r≤1−ε in P_d from one face to the other, some parent has
L>2ℓ. Otherwise the crossing would use a single part, and both
marks would avoid the same G_i. In a common coordinate interval of
length at most 1−4ε their real difference would differ from r by
a constant integer. At the two faces the only possible integers
are different. This is impossible.

By compactness and injectivity, separation of the two physical marks
has a positive minimum on this angular strip. This already excludes
total loss of the separated pairs, without taking d to a limit.

**A connected family with both lower bounds everywhere.** For each i
take a continuous nondecreasing lift F_i on the real line increasing
by 1 per turn, constant across the complement of G_i and affine across
G_i, extended by integer translation. At a genuine parent in part i
put F_t=F_i for L≤ℓ. Interpolate linearly between F_i and the identity
as L increases from ℓ to 2ℓ. Use the identity above that. This is a
continuous family on genuine parents, since the partition is relatively
clopen and at 2ℓ every formula gives the identity. There is a common
Lipschitz bound H≥1 independent of d. On P_d set

    r′ = F_t(s+r) − F_t(s),      x = E(s).

The difference is independent of the chosen lift s, continuous, in
[0,1], and preserves the values at r=0,1. For L≤ℓ it is either 0
or 1 since both marks are outside G_i.

At fixed d take compact connected crossings of 1/j ≤ r′ ≤ 1−1/j
for j≥3. They stay in L>ℓ. A Hausdorff limit inside P_d gives
one compact connected family K_d with L≥ℓ and r′ spanning [0,1].
Thus the **modified** pair (E(F_t(s)),E(F_t(s+r))) meets every
carrier avoiding the ends. Now trim K_d to a crossing of r′
between 1/4 and 3/4. The whole resulting connected family has

    L > ℓ,       r ≥ 1/(4H),       1−r ≥ 1/(4H).

The offset bounds follow by applying the Lipschitz estimate to
both complementary intervals. In particular |X−Y| has a uniform
positive lower bound there. The full variation of r′ on the family
also survives Hausdorff limits as d increases to M since F_t is
fixed on the compact protected region. The modified offset can vary
through changes of parent. It need not equal the original offset.
In particular we have not put the original distance e or the
B return on this last crossing.

**Where a B return can be lost.** Either K_d has an original mark
equal to B, forcing L>d, or an entire end fiber of K_d has L=ℓ
and the marks strictly straddle B in the complementary interval of
G_i. Indeed if B never occurs, let h_X,h_Y in (0,1) be the continuous
forward offsets from B. The integer h_Y−h_X−r is constant on K_d,
either 0 or −1. If it is 0, at every r′=1 point one has r<1, so
the complementary interval from Y to X has positive length and is
flattened. This requires L=ℓ, and B is strictly inside that interval
since h_X<h_Y. If the integer is −1, at every r′=0 point one has
r>0 and the flattened interval from X to Y contains B strictly.
Both marks miss G_i there, as required. This accounts for a new
endpoint in modified coordinates without identifying it with an
actual coincidence.

## 7. Remaining implication

The two separated marks lie on Γ over a common genuine triangle.
Each fails at least one of the two directed shorter-contact tests
from Section 4, with length included in the test. They may include
known triangle vertices. The scalar level does not identify either
mark with Q=B+J(B−A). Passing to a limit preserves the lower bounds
but can lose strict failure of contact tests. The remaining step is
to use the actual geometry to obtain fourth contact or a strictly
smaller essential triangle family. No regularity of the rapidly
returning arcs, radial graph or uniform multiplicity bound is assumed.

[K111]: https://github.com/Ccampbellwitt/SquarePeg/blob/a18dcdd7daac3b03a16f00db486c3096292d3cc6/research/2026-12-15-c4-paired-angular-transfer.md
[minimum]: 2026-12-14-c4-minimal-essential-triple-scale.md
