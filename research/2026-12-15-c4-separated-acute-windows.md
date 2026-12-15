# C4-G · Complementary acute tests on a square-free arc

**Local obstruction with an exact finite check.** One simple compact arc
containing no square supports the [complementary tests of §8](2026-12-15-c4-complementary-acute.md) at arbitrarily
small scales, even with strict tests in both diagonal variables. The
chosen diagonal lengths can have unbounded ratio. All genuine vertices
of the tests belong to the arc. Missing signs are measured using a single
Jordan closure, for which square exclusion is **not** claimed. This
distinction leaves C4 and ROOT open.

## One block

Fix any real L ≥ 2. Define the points in order

    p₀ = (−10,0),   p₁ = (10,0),      p₂ = (100,−1),
    p₃ = (100,101), p₄ = (100L,−100L−1),
    p₅ = (100L,1),  p₆ = (100L+1,1).

Use edges 1 through 4 from pⱼ to pⱼ₊₁, with edge 0 extended
horizontally to the left from p₁ and edge 5 horizontally to the right
from p₅. The two outer points just specify supporting lines. The path
is simple by its nondecreasing horizontal coordinate and the disjoint
vertical pieces.

### Exact exclusion of squares

A nondegenerate square uses at least three edges. Indeed, if assigned
to just two, each must contain two corners. Opposite pairs on the two
diagonals would require an intersection interior to both pieces.
Adjacent pairs require parallel edges. The verticals overlap in height
by only 2 against separation at least 100. The horizontals have disjoint
horizontal projections. The other two slopes are distinct and nonzero.

Write R for positive quarter rotation. Order the square counterclockwise
with vertices O + Rⁱd. Assign each vertex to a containing edge cᵢ
(allow either at a junction). By changing the starting vertex use the
lexicographically least cyclic rotation of c. For each assignment form
a four-by-four matrix A and right hand side b. With j=cᵢ and
n=R(pⱼ₊₁−pⱼ), their rows are

    Aᵢ = (nᵀ, nᵀ Rⁱ),     bᵢ = n·pⱼ.

Membership on the supporting lines gives A(O,d)ᵀ=b. Let D=det A and
let (u,v) be the four replacement determinants obtained by replacing
one column at a time with b. By multilinearity, u=DO and v=Dd for
any solution, including when D vanishes. Thus qᵢ=u+Rⁱv is D times
the proposed vertex.

The accompanying standard-library file [test_acute_arc.py](../tests/test_acute_arc.py) checks
all 270 assignments in integer polynomials in X=L−2. Run
`python tests/test_acute_arc.py` from the repository root. A positive
certificate means positive constant term and every coefficient
nonnegative, hence strict positivity for the whole real range X ≥ 0.
For every assignment the program finds an i with one of these certificates.

* On edge 0 the polynomial D(qᵢ−Dp₁)ₓ is positive, or on edge 5
  D(Dp₅−qᵢ)ₓ is positive. Either contradicts the required ray
  inequality multiplied by D².
* On a finite edge take the vertical coordinate for vertical edges,
  horizontal otherwise. The chosen coordinates of qᵢ−Dpⱼ and
  qᵢ−Dpⱼ₊₁ have the same strict sign, certified after a common
  sign choice. This excludes every convex combination of the endpoints.

The output gives 140 ray exclusions and 130 finite-segment exclusions
in the program's search order. No division, sampling of L, determinant
nonvanishing assumption or floating-point tolerance is used. This is
a reproducible computational part of the proof.

## The tests

Use left-positive signs on a closure with the upper region above the
initial horizontal edge inside, as constructed below. In block coordinates
take P=(p,0), |p|≤1/20. For each of

    (k,σ) = (100,+1), (100L,−1)

vary the right vertex V=(k,u), |u|≤1/10. Then

    W = P+(1+σi)(V−P) = (k−σu, u+σ(k−p)),
    M = P+σi(V−P)     = (p−σu, σ(k−p)).

The entire W window meets the path only along the upward vertical
through k. Indeed the heights are within 0.15 of σk and the descending
connector at these heights is horizontally distant from k by at least
0.8(L−1)/(L+1+0.02)>0.26. West is locally left of the vertical.
Thus W strictly crosses at u=0. The missing point lies strictly above
the initial horizontal for σ=+1 and strictly below for σ=−1. Its
horizontal coordinate has magnitude ≤0.15, so these signs hold
throughout the test windows.

Instead move W=(k,σk+t), |t|≤1/10, on its vertical edge. The other
two points are now

    V = (k+(p+σt)/2, (t+σp)/2),
    M = ((p−σt)/2, σk+(t−σp)/2).

The V window meets only its upward vertical. For k=100 the adjacent
sloping edge ends at height −1 and within horizontal distance 0.1
of k has height below −0.9. The descending connector at heights near
zero is more than 0.1 from either vertical by the same slope estimate.
The horizontal ray at height 1 also misses the window. Therefore the
crossing at t=−σp is strict, with M retaining the same sign as before.
There is also a strict reverse crossing as p varies with any fixed
|t|≤1/40. Both tests have explicit continuous simultaneous roots over
the full p interval, so their paired graph is compact and connected.
Both V and W follow P. The two diagonal lengths are √2(k−p), with
ratio L at p=0, and the W windows are disjoint. Traversal reversal
interchanges left and right and preserves opposition of the signs.

## A single arc with shrinking tests

Take n ≥ 1, Lₙ=n+2, xₙ=−2⁻ⁿ, sₙ=2⁻ⁿ/(10000 Lₙ), y₁=0 and
yₙ₊₁=yₙ+sₙ. Place block n by multiplying by sₙ and translating by
(xₙ,yₙ). Retain p₁ through p₅ in each block and connect successive
ones horizontally, since the outgoing and next incoming heights agree.
Start at the first transformed p₀ and include the limit point (0,lim yₙ).
The p intervals and all the above windows fit, since the closest
adjacent block is much farther away horizontally than the block width.
Parametrizing successive finite pieces on consecutive intervals of
length 2⁻ⁿ gives a continuous injection including the limit, by shrinking
diameters, strict horizontal separation of blocks and simplicity within
each. Hence the result is a compact simple arc.

A square's horizontal and vertical projection lengths coincide by
quarter rotation. Let J be its closed horizontal projection. Count
the intervals

    [xₙ+10sₙ, xₙ+100Lₙsₙ]

meeting J. With none, all vertices lie on one horizontal segment.
With just one, they belong to the corresponding block with its two
rays. Either case is impossible. With at least two, let n be the
first. The width is at least (1/2−1/100)2⁻ⁿ. All vertices are on
the incoming horizontal of block n or in the remaining tail.
Their heights differ from the respective block heights by at most
(100Lⱼ+1)sⱼ ≤ 0.011·2⁻ⁿ for j≥n, and the cumulative height drift
is at most ∑ⱼ≥ₙ sⱼ < 0.001·2⁻ⁿ. Thus the vertical span is less than
0.03·2⁻ⁿ, a contradiction.

For the sign convention, extend rightwards horizontally from the limit
point to x=1, go up to height 2, left to x=−1, down to height 0 and
right to the starting point. This gives a simple positively oriented
closure. At every missing-point abscissa the only boundary heights
are the corresponding incoming horizontal and height 2, so the
claimed signs follow by vertical separation. The closure misses all
test windows. All genuine test vertices approach the limit point
as n increases. In particular a common accumulation parameter,
opposite orientations, opposite missing signs and strict crossings
in both diagonal variables still permit separate diagonal endpoints
on a square-free arc. A global argument may use additional constraints
from excluding squares on the entire closed curve.
