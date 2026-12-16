# C4 · A reversed-axis Jordan germ with no local square

**Paper result.** A single point with strict reversed axes, common
lifted angular drift and both long sign passages need not have any
square in a neighborhood on the curve. This applies even with
infinitely many turns on each arm. The example extends the local
scope of the [finite spiral test](2026-12-09-spiral-outer-cap-square.md)
in a different parameter regime. It says nothing against a square
using the rest of the Jordan curve. C4 remains open.

## 1. The example

Measure phases modulo 2π and put

    T(z) = arg z + k log|z|,     z ≠ 0,     k > 0.

Take the two arcs for 0 < t ≤ 1

    F(t) = t exp(−ik log t),     E(t) = exp(iδ) F(t),

with common endpoint 0 at t=0. They have phases 0 and δ.
Choose k log√2 and δ both within π/16 of π. Outside a countable
set of k, and then outside a countable set of δ for each such k,
the entire union including 0 contains no nondegenerate square.

Orient E inward and F outward. Join F(1) to E(1) on the unit circle
by increasing angle from 0 to δ. This is a Jordan curve by applying
the homeomorphism z ↦ z exp(−ik log|z|), extended by 0, to a closed
sector boundary. The map preserves orientation by varying k from
zero. Inside the punctured open unit disk the left region has phase
in (0,δ).

Use α=(1+i)/2, β=(1−i)/2. Multiplication by these numbers adds
π/4−k log√2 and −π/4−k log√2 respectively to the phase.
Thus αE and βF are strictly left and βE and αF strictly right
away from zero. Both first-hit angle lifts increase by k log√2
from radius r to r/√2. The [strict samples](2026-12-16-c4-first-hit-length.md),
[long contacts](2026-12-16-c4-long-contact.md) and [strict passages](2026-12-16-c4-long-crossing.md) apply to both
predictions at every sufficiently small radius. Those positive
results allow arbitrary radial returns. The special case of
strictly increasing radii already obstructs a general inference
to a common diagonal. Indeed if the acute endpoints have moduli
at most r, both predictions have modulus at most √2 r, so the
outer connector cannot supply a missing vertex for r < 1/√2.

## 2. One arm

A square with a vertex at zero is excluded at once. Its opposite
vertex X would require αX and βX on the union, contrary to the
strict axis conditions.

For four nonzero vertices on a single arm divide by the vector
from the square center to its first vertex, ordering positively.
The normalized vertices z_j=m+i^j, j=0,1,2,3, have common phase c
because T is additive under multiplication. Their radii are
pairwise distinct since equal radius and phase would give equal
vertices. We show that only countably many k can occur.

First suppose |m|≠1. Use local real lifts of the four equations
T(z_j)=c in the four real unknowns m,k,c. Multiply each differential
by q_j=|z_j|². The resulting rows act by

    Im((1+ik) dm conj(z_j)) + (q_j log q_j / 2) dk − q_j dc.

The two m columns span the evaluations of real linear forms on
z_j. Together with the c column they span all affine forms there
because q_j=2 Re(conj(m) z_j)+1−|m|². These have dimension three
and zero alternating sum. The k column has nonzero alternating sum.
Indeed q₀+q₂=q₁+q₃, and for positive pairs of fixed sum the sum
of x log x strictly increases with the absolute difference by
strict convexity. The two differences cannot have equal magnitude
by pairwise distinctness. Thus the derivative is invertible and
each solution is isolated. Second countability gives countably
many solutions, taking c modulo 2π.
[SpiralRank](../SquarePeg/SpiralRank.lean) proves the strict logarithmic
inequality and the trivial kernel of these four real rows from the
displayed coefficients. Differentiation and the countability
arguments are on paper.

For |m|=1 write m=exp(iθ) and take any open interval between
successive angles where some z_j vanishes. On this interval

    z_j = 2 cos((θ−jπ/2)/2) exp(i(θ+jπ/2)/2).

All lifted argument differences are constant modulo 2π. Relabel
so z_a vanishes at the left endpoint, and choose two other indices
b,d. Equality of phases forces

    k log|z_a/z_b| = C,     k log|z_d/z_b| = D

for a countable list of constant pairs with D≠0 by distinct radii.
For each pair, D log|z_a/z_b| − C log|z_d/z_b| is real analytic
and unbounded at the left endpoint. Its zeros are isolated and
each eligible θ determines k. This finishes the one-arm exclusion.

## 3. Two arms

Fix k>0. We use a countability observation for two nonconstant
Möbius functions P,Q of one complex variable z. Suppose the
rational function (P′/P)/(Q′/Q) is nonconstant. Then

    T(P(z)) = T(Q(z)) = 0

has at most countably many solutions away from zeros and poles.
Indeed the real differentials are the imaginary parts of
(1+ik)(P′/P) dz and (1+ik)(Q′/Q) dz. Thus solutions are isolated
except where the rational ratio is real. In the coordinate w=P(z)
that exceptional set is contained in the zero set of a nonzero
real polynomial in Re w, Im w, by clearing denominators and the
open mapping theorem. On w=exp((1−ik)t), t real, the polynomial
cannot vanish identically. Writing it in w and conj(w) gives a
nontrivial finite sum of exponentials with distinct exponents
a+b−ik(a−b) for distinct monomials w^a conj(w)^b. Their linear
independence follows by differentiation and the Vandermonde
determinant. This parametrizes the whole phase-zero locus, and
the exceptional solutions are countable by real analyticity.

If a diagonal meets both arms, divide by its E vertex so the
diagonal is 1,z with T(z)=−δ. Each remaining vertex has phase
either 0 or T(z). Apply the observation with

    P(z) = (α+βz)/z^j,     Q(z) = (β+αz)/z^l,     j,l ∈ {0,1}.

Their zeros −i and i are distinct and neither is a pole of the
other, so the logarithmic derivative ratio is nonconstant.
Each eligible z determines δ modulo 2π.

Otherwise one diagonal lies on E and the other on F. Normalize
the E diagonal to 1,z. Now T(z)=0 and both other vertices have
phase −δ. Apply the observation with

    P(z) = z,     Q(z) = (α+βz)/(β+αz).

Again the zeros and poles give a nonconstant ratio. Each eligible
z determines δ from the phase of α+βz. The two cases remove only
countably many δ, proving the claim.

## 4. Opposite strict tests on a single arm

Throughout the parameter range of §1, every fixed terminal F(R) with
0 < R < 1/√2 has an H crossing with G strictly positive followed in
increasing gap order by a G crossing with H strictly negative. Both
starts lie on F. This realizes the first alternative of the
[strict lists](2026-12-15-c4-record-labels.md#1-local-theorem-and-consequence)
at arbitrarily small scales even for the square-free choices of §§2–3.

Take the start F(R exp(−θ/k)). Divide by F(R), which has phase zero,
and write z = exp((i−1/k)θ), a = |z|. The two normalized predictions
are α+βz for G and β+αz for H. Before normalization their moduli
are below one. For j = 1, −1 respectively the phases lift to

    L_j = j(π/4 − arctan(a cos θ / (1+j a sin θ)))
          + (k/2) log((1+a²+2j a sin θ)/2).

Indeed the normalized point is ((1+ji)/2)(1−ji z) and 1−ji z has
positive real part. Differentiating and using
(1+ik)(i−1/k) = −(k+1/k) gives

    dL_j/dθ = j(k+1/k) Re z / |1−ji z|².

Here are outward bounds for θ = nπ/20.

    n      L₁/π              L₋₁/π
    2      ( .36, .43)       (−.59,−.49)
    5      ( .72, .84)       (−1.93,−1.65)
    37     (−1.36,−1.14)     (−.39,−.26)
    39     (−.87,−.68)       (−.69,−.53)

For reproducibility, bound k by [8.49,9.64]. At each listed angle
both a²+2j a sin θ and a cos θ/(1+j a sin θ) increase with a,
since a > |sin θ| and cos θ > 0. Use the two endpoint values of
a and bound the outside factor k independently. The displayed
rounding can be checked using 3.1415926 < π < 3.1415927, reducing
angles modulo 2π to [−π/4,π/4] for sine and cosine. Use Taylor
polynomials through degree 16 for sine, cosine and exp(−θ/k)
with error below 10⁻¹³. For the logarithm of x use twice the
atanh series at (x−1)/(x+1), and for arctan y use π/4 plus
the arctan series at (y−1)/(y+1). Both series arguments have
modulus below .6, so truncating through degree 39 costs less
than 10⁻⁹ by geometric summation.
[An exact rational check](../tests/test_spiral_bounds.py) verifies all
eight intervals, including the starting bounds on k and the errors of
the rational approximations. It uses Machin’s identity for π and
the atanh expansion for log 2.

On [2π/20,5π/20] the first phase increases inside (0,δ) and
the second goes from outside to inside modulo 2π. On
[37π/20,39π/20] the second decreases outside (0,δ) modulo 2π
and the first goes from inside to outside. This proves both
strict tests. The same computation also works with a fixed
initial point F(R) for R sufficiently small, by moving the
terminal to F(R exp(θ/k)) and normalizing by that terminal.

## 5. A general obstruction from central symmetry

Suppose a Jordan curve has a neighborhood of 0 on the curve
containing no nondegenerate square. Use arbitrary incoming and
outgoing arms E,F parametrized away from 0, and write

    G(u,v) = ρ(βE(u)+αF(v)),     H(u,v) = ρ(αE(u)+βF(v))

for signed distance ρ positive on the left. Assume G≤0≤H on
both axes. On a sufficiently small closed parameter rectangle
with its origin removed, G+iH never vanishes. Indeed all four
points are close enough to 0 that any of them on the curve belong
to the given neighborhood, and the two acute endpoints differ.
The punctured rectangle retracts radially onto its two outer
edges and admits a continuous argument lift θ in quarter turns.

On each axis θ lies in a single interval [4j+1,4j+2]. **If these
axis indices differ**, there are opposite strict tests on every
sufficiently small fixed terminal F(v), and likewise on every
sufficiently small fixed initial E(u), within any prescribed
smaller rectangle. Indeed fix a positive u₀ in that rectangle.
For v small the values at (0,v) and (u₀,v) straddle both
4j+3 and 4j+4 strictly, taking j the smaller index and using
continuity at (u₀,0). These levels give a G crossing with H
negative and an H crossing with G positive. Trim to successive
passages across disjoint small closed bands around the levels,
stopping at the first far edge and starting at the last preceding
near edge of each band. This ensures the strict missing signs on
the full intervals. Interchanging the roles of the axes gives
the other assertion. In particular exclusion of opposite tests
requires equality of the two indices.

**Central symmetry forces different indices.** Suppose the
two arms agree after a half-turn and reparametrization, so
E(t)=−F(t) on a common interval. The half-turn preserves planar
orientation and reverses the local curve orientation, hence
interchanges its local sides. In a sufficiently small disk
ρ(−z)=−ρ(z). To check this, choose a symmetric compact subarc
about 0 and a ball about 0 missing the rest of the curve.
In a ball of less than half that radius every nearest point
belongs to the symmetric subarc since 0 itself competes.
The side assignment follows in a Jordan chart by shrinking
again so both a point and its image are in the chart, using
the two local sides of the arc through 0.

Consequently G(v,u)=−H(u,v) and H(v,u)=−G(u,v) in a small
parameter square. On its positive diagonal the G prediction is
iF(t). It never meets the curve because its negative would also
be on the curve, giving a square. It lies strictly on the left.
Indeed if it lay on the right, the rotated outgoing path would
first reach every sufficiently small circle of radius r in
direction fᵣ+90°, where fᵣ is the first outgoing direction.
This lies strictly inside the left semicircle from fᵣ to
fᵣ+180°, contrary to the
[first-hit cap argument](2026-12-15-c4-straddling-diagonals.md#2-two-first-hits-and-the-side-of-a-cap).
No radial monotonicity is needed.

Normalize θ(t,t)=−1/2. The symmetry gives
θ(v,u)=−1−θ(u,v) by continuity and connectedness, since the
identity holds modulo four and is exact on the diagonal.
An index j on one axis therefore gives −1−j on the other.
They cannot coincide. This proves the asserted opposite tests
under weak axis inequalities and local square exclusion alone
for centrally symmetric germs.
