# C4-G · Equal legs on a critical family and the limits of a local proof

December 15, 2026. We use the notation of [K105–K112](2026-12-15-c4-paired-angular-transfer.md).
Only the compact separation statement K113 is formalized here.
K114–K115 are paper arguments, with [exact arithmetic checks](../tests/test_critical_returns.py)
for the polygon. C4 and ROOT remain open.

## K113. Two equal lengths with different labels

Let T be a compact connected metric space, with continuous real functions L,f.
Suppose f takes only 0 and 1 on L≤d and attains both there. Some component
of L≥d contains points with (L,f)=(d,0) and (d,1).

Indeed, otherwise separate the two closed sets of these points by a clopen
partition of L≥d. Label the two parts 0 and 1 accordingly, and use f on
L≤d. These functions agree on L=d and give a nonconstant continuous binary
function on T. This contradicts connectedness. See
[matched_level](../SquarePeg/AngularTransfer.lean).

On the K111 family put f=w(A,B). The actual third vertex C ensures the
binary property on L≤d, and the two collapsed ends have opposite values.
Thus for **every** permitted d there are two genuine triangles at exactly
that leg length, on a single connected family H of parents with L≥d.
Their AB chords belong to different components of the full shorter contact
set. On H the missing point Q has constant interior/exterior sign under
square exclusion. A Hausdorff subsequence as d increases to M gives a
connected subset of L=M containing limits of both labels. The two limits
need not be distinct.

For a fixed d use a signed boundary offset s from B to the mark X. The
K111 function W₀ equals f at s=0. At the two chosen triangles it stays on
opposite sides of 1/2 for all |s|≤δ with δ sufficiently small. Applying
level_crossing on H times this rescaled interval gives a connected
crossing of W₀=1/2 between the two sides of B. By compactness it can be
kept in L>d since no point at s=0 on L=d has W₀=1/2. This argument alone
does not put that crossing in the particular component carrying the full
winding in K111.

## K114. An entire minimizing family can avoid squares

Let Γ consist of the upper and lower graphs y=±H(|x|), where H is affine
between the knots

    (0,3/4), (1/2,1), (5/6,5/6), (1,1/2), (5/2,0).

This is a centrally symmetric Jordan polygon. Its radial bearing about
the origin is a positive circle parameter since H(x)/x strictly decreases
on the positive half. We will use this parameter for all offsets.

**Lower bound.** Any connected family spanning the ends of the ordered leg
band has an antipodal bearing pair, hence a leg from A to B=−A. More
generally, on any collection of shorter triangles missing this bearing
value, the principal argument of the leg phase is continuous and zero
at collapse. It suffices to check either anchor and either rotation.
Reordering the endpoints, reflecting and using central symmetry reduce
the check to A=(x,H(|x|)) with C=A+i(B−A).

For |x|≥1/2 the squared radius is at least 5/4. On the two middle edges
it equals 5/4 plus respectively (5/4)(|x|−1/2)² and 5(|x|−1)².
On the final edge it increases from 5/4. For |x|<1/2 put y=H(|x|).
Then C=(x+2y,y−2x). For x≥0 it is above the roof by 5(1−2x)/12.
For x<0 its abscissa is 3/2 and its height exceeds 3/4.
So no leg of length below √5 through the origin has any one of the
four perpendicular completions. This bounds the maximum from below
even when the allowed anchor and side can change.

**Attainment.** Linearly interpolate the three abscissae in successive rows.

| x | b | c |
|---|---|---|
| 0 | −19/16 | 19/16 |
| 1/6 | −1 | 3/2 |
| 2/9 | −5/6 | 23/12 |
| 1/2 | −1/2 | 5/2 |
| 5/6 | −1/42 | 17/7 |
| 27/32 | 0 | 77/32 |
| 1 | 1/2 | 5/2 |
| 5/4 | 5/6 | 5/2 |
| 10/7 | 1 | 16/7 |
| 5/2 | 5/2 | 5/2 |

Take A=(x,H(x)), B=(b,−H(|b|)), C=(c,−H(c)). Each point remains
on one edge per interval. The linear equation C=A+i(B−A) holds at every
row and hence throughout. For genuine parents b<x<c gives the positive
order A,B,C. The squared leg is convex on each interval. Its row values are

    361/128, 113/36, 5165/1296, 5, 5785/1764, 3229/1024, 5/2, 125/72, 45/49, 0.

Only the fourth row achieves 5 on this half. The missing vertex Q=B+C−A
has height below −1 through x=1. Afterwards its abscissa lies in [1,5/2]
and its height is below (Q.x−5/2)/3 until total collapse. All these
inequalities are affine between rows. Hence every genuine Q is exterior.

Reflect across the vertical axis and swap B,C to obtain the other half.
The two halves agree at x=0. On the displayed half the last gap vector
is (1,0,0) because B and C approach the right tip on the lower arc and A
on the upper arc. On the other half it is (0,0,1). Thus the union spans,
has only leg collapses and achieves the global minimum M=√5. On its
physical image the forward AB offset would differ from any normalized
lift by a fixed integer, impossible at the two ends.

**An inward mark survives as well.** Put u=x−b and v=c−x here. The table gives
v≥u>0 before collapse. The diagonal from A to Q has vector (v−u,−u−v).
Its abscissa stays in [x,c), hence between b and c. Over this interval
the lower graph has slopes at least −1/2. The signed height of the moving
point above the graph decreases strictly, starts positive and ends negative.
There is exactly one intersection in the open diagonal, on the B-to-C arc.
Uniqueness and compactness give a continuous mark on genuine parents.
Reflection gives the other half and the marks agree at the join.
This uses only geometric incidence, without assuming a marked isotopy theorem.

## K115. A unique critical B return on the full marked level

Fix M/√2≤d<M. Compactness and the lower bound give an open interval
about bearing offset 1/2 disjoint from every admissible leg of length ≤d,
even allowing both rotations and both anchors. Take w to be a symmetric
piecewise linear ramp in this interval, 0 before it and 1 after it, with
w=1/2 exactly at its center. The proof of K111 uses square exclusion to
obtain a switch. Here we have constructed one directly, so its level
transfer applies even though Γ has squares elsewhere.

At X=B we need w(A,B)=1/2. By the lower bound only the two peaks can
qualify. The displayed peak has

    A=(1/2,1), B=(−1/2,−1), C=(5/2,0), Q=(3/2,−2).

Its AB leg is antipodal. After reflecting and exchanging B,C the AB leg
is no longer antipodal. Thus the full level has exactly one B return
and every component carrying the absolute mark winding contains it.
For small signed bearing offset s from B near the peak, W₀ equals the
ramp at r(A,B)+s, since its degree-one extension vanishes near 0.
Consequently the level is locally s=1/2−r(A,B). Both sides occur since
the continuous AB offset runs from 0 to 1 and takes 1/2 only once.
In particular the adjacent length-d points have opposite labels for d
sufficiently close to M. Neither a common limiting parent nor a
continuous inward mark forces the missing corner.

The four points (±5/6,±5/6) form a square elsewhere on Γ. This is an
obstruction to arguments using only one minimizing family, including
its windings, both flanks and all shorter-chord exclusions. It is not a
counterexample to square peg. The next step needs simultaneous information
from genuinely different families on the same hypothetical square-free curve.
