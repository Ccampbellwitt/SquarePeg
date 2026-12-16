# A local odd actual-sign count with strict reversed axes

A combined odd degree as in the [actual-sign count](2026-12-15-c4-actual-sign-parity.md) (§§1–4) is compatible
locally with the strict reversed axes and absence of any square on the two
[spiral arms](2026-12-16-c4-spiral-test.md). This uses the same arms with a wider choice of relative
phase. It says nothing about whether a completed Jordan curve can lack
squares involving its other points.

Take k log √2 = σπ with σ = ±1 and δ = 4π/5, or as a comparison take either sign and δ = π. Write

    γ(s) = |s| exp(i(δ [s<0] − k log |s|)),  γ(0)=0

for −1 ≤ s ≤ 1 and join γ(1) to γ(−1) by the increasing unit-circle
arc. Rescale the parameter by a constant if needed. Inside the open disk,
a nonzero point is left exactly when T(z) = arg z + k log|z| lies in
(0,δ) modulo 2π. Adding π/4 − k log √2 or −π/4 − k log √2 to
the two arm phases shows both incident axis inequalities are strictly
reversed, also for nearby choices. For sufficiently short fixed parameter
span in the arms, the following table counts all middle-vertex roots near the pivot.

|σ|δ|order|A,C different arms (−,+)|A,C same arm (−,+)|
|---|---|---|---|---|
|−|4π/5|ABC|13,3|6,0|
|−|4π/5|CBA|25,3|5,1|
|+|4π/5|ABC|13,3|2,2|
|+|4π/5|CBA|22,4|2,2|
|−|π|ABC|9,9|4,2|
|−|π|CBA|9,9|2,4|
|+|π|ABC|11,7|2,2|
|+|π|CBA|7,11|2,2|

Signs refer to Q, positive inside the sector after undoing the spiral.
All these roots are transverse with Q off the curve. In particular for
4π/5 the sum over orders and all winding vectors is odd for each sign,
and for π each order is separately odd for each sign. The counts use
[integer interval checks](../tests/test_spiral_degrees.py). In particular
there is **no square anywhere on the two unbounded arms** at any
of these four specific parameters.

Indeed choose the earliest vertex A of a putative square. List
its two neighbors B,C in increasing parameter order. If
C=A+i(B−A) the middle test is ABC. Otherwise reflect by
z ↦ exp(iδ) conj z. This sends γ_{k,δ}(s) to γ_{−k,δ}(−s),
changes the handedness and produces a CBA test at the other pitch.
In each case the missing Q would be on an arm. The normalization
below transports that very point to span one. The four enumerations
rule this out without any genericity argument.
[SpiralSection](../SquarePeg/SpiralSection.lean) verifies dilation,
reflection, cycling to an earliest parameter and this reduction.
The interval bounds that supply its two `MiddleFree` hypotheses
are separate from Lean. Compactness and transversality below
also give the conclusion for all sufficiently nearby parameters.

For δ=4π/5 and negative pitch the full vector (0,0,0) in ABC already realizes
the overlap in [the two-slit test, §6](2026-12-16-c4-two-slits.md#6-comparison-to-an-actual-sign-bin). It has 17 negative
and 3 positive roots. Of these 4 negative and 1 positive have B,C on
opposite arms. The only other ABC vector is (1,−1,0), with two
negative roots. In particular the middle index zero retains the same
two odd sign counts, and fits d=−1 (since the first-hit increment is
−180° at this pitch) in the early G table. The pivot is isolated. Every other
point on the open arms is smooth with local graph exclusion, and the
pivot itself has no supporting disk since either arm meets every ray
arbitrarily close to it.

## Reduction and transversality

Extend the arms to real parameters for calculation. Positive parameter
dilation by λ multiplies all points by λ exp(−ik log λ), of phase zero.
Thus fix span one, with earliest and latest parameters s,s+1. The order
assigns these two to A,C or C,A. Then

    B=(1+i)A−iC,   Q=B+C−A.

Find B on the arms at a parameter strictly between those of A,C.
Normalize by the complex dilation putting the larger endpoint radius at
one. Let g be the parameter sign of that endpoint, h=1 if the other
endpoint is on the same arm and h=−1 otherwise. The normalized parameters
are g and gha, with a=2^(−t/2), t≥0. The normalized endpoint positions
are w and wz, where

    w=exp(iδ [g<0]),   z=a exp(i(σπt+gδ [h<0])).

Set (u,v)=(1+i,−i) when the larger endpoint is A (ABC with g<0 or
CBA with g>0), and (−i,1+i) otherwise. Write x=w(u+vz). For each
candidate sign j=±1 of the B parameter we require

    T(x)=δ [j<0]  (mod 2π),    ha < gj |x| < 1.                 (1)

This last strict inequality expresses the full middle requirement,
including the case where endpoints lie on a common arm. Q is then
x+w(z−1) for larger A, or x+w(1−z) for larger C. When t=0 and
h=1 the endpoints coincide and the root is discarded. The certificate
below excludes any admissible root at t=0 with h=−1, so no tie is
double counted. A root with B=0 is impossible by strict axis exclusion
(or x=0 requires C=(1−i)A). An endpoint at zero corresponds to a=0.

There are no omitted roots for t≥16 or a=0. Indeed a≤1/256.
For larger A we have |x|≥√2−a>1. Otherwise x differs from −iw
by at most √2/256. The phase differs from T(w)−π/2 by less than
1/10, by |log(1+ζ)|≤|ζ|/(1−|ζ|) for |ζ|≤√2/256 and |k|<10.
This cannot give either of the arm phases. All these bounds are strict.

Along each nonzero branch of x,

    dT(x)/dt = −σπ(k+1/k) Im(vz conj(u)) / |u+vz|²,

by (1+ik)(iσπ−σπ/k)=−σπ(k+1/k). The certificate checks a nonzero
derivative at every counted root. For span one the ratio of endpoint
radii varies with nonzero derivative in s on each branch, since the
parameters are s,s+1. Thus t does too. Positive dilations preserve T,
and the B curve has nonvanishing derivative and constant phase near
each counted B. It follows that the two-variable equation for B in
the span-one coordinates of #229 is transverse. In particular simple
counts compute mod-two degrees.

## Winding vectors and signed degrees

Compute in the same normalization with the outer connecting arc
also dilated. For a nonzero arm point U with parameter sign j_U put

    θ_U = δ [j_U<0] − k log|U|.

This lifts the polar angle on both arms through the outer connector,
which increases it by δ. For fixed U in the open arms, one has a
continuous lift of arg(V−U) on the curve minus U which for unequal
radii is within π/2 of

    base(U,V) = θ_V                if |V|>|U|,
                θ_U + j_U π       if |V|<|U|.

Indeed each inequality defines a unique half-plane branch there by
positive projection, also through the pivot for smaller radii. At
the equal-radius point on the other arm the branches agree. For
j_U=1 the connecting angle is θ_U+δ/2+π/2, and for j_U=−1 it
is θ_U−δ/2−π/2. These lie within π/2 of both prescriptions.

For ABC and cyclic (U,V,W)=(A,B,C),(B,C,A),(C,A,B), the positive
arc avoiding U goes from V to W. The winding around U closed by
the return chord is the nearest integer to

    (base(U,W) − base(U,V) − ω_U)/(2π),

where ω_A=π/2 and ω_B=ω_C=π/4. Indeed the endpoint errors sum
in absolute value to less than π, and ω_U is the principal angle
from V−U to W−U. For CBA negate the expression. All counted
triangles have distinct vertex radii, checked before applying the rule.

The signed local degree of C−A−i(B−A) in coordinates (s,b), where
b is the middle parameter, is

    j g h sign Im(vz conj(u)).

In fact the equation is −i times the actual middle point minus
the prediction, with the factor −i applied to the entire difference.
Its Jacobian has the sign of det(γ′(b),prediction′(s)), namely
j times the sign of the phase derivative in s, because the gradient
of T is a positive multiple of the left normal for increasing radius.
The sign of dt/ds is −gh by the parameter ratio, and the derivative
above gives the formula. For δ=4π/5 and negative pitch the (0,0,0) ABC
vector gives (+1,−1) on the (negative,positive) parts. Both other
vector-order pairs have signed degree zero on each part.

## Exact certificate

In [spiral_intervals.py](../tests/spiral_intervals.py), all intervals are rational with outward rounding on
the grid 1/10²⁰. The odd series estimates atan and atanh by degree 41
with a geometric tail. Machin's formula gives π and 2 atanh(1/3)
gives log 2. Logs of positive endpoints use powers of two and the
same atanh expansion. For the radius reduce the exponent by eight
before degree 21 Taylor approximation and three squarings. For cis
remove a multiple of π/2 at the midpoint, apply degree 21 Taylor
(the cosine term of degree 21 is zero), and allow the interval
radius by the derivative bound one. The code checks reduced ranges
and the error bound 1/22! < 10^(-20).

The test recursively subdivides 0≤t≤16 separately in each branch
and j. It computes the real and imaginary parts of

    Y=x exp(i((k/2)log|x|² − δ [j<0])).

Ignore a cell where Re Y<0 or Im Y misses zero. With Re Y>0 and
the phase derivative of strict sign, arg Y in (−π/2,π/2) is strictly monotone.
The endpoint signs therefore certify zero or one root. The special
endpoint at t=0 on the same arm, j=g, is already a known trivial root
and the same monotonicity certifies uniqueness on that cell. For one
root use strict interval comparisons throughout the cell to decide the
middle condition by squared radii, then to check Q. For 0<δ≤π the
left test at Q is sin T(Q)>0 and sin(T(Q)−δ)<0. Either strictly
opposite inequality certifies the right side. A cell failing a check
is subdivided, with an assertion failure if unresolved at the depth
limit. Successful termination therefore accounts for every valid root,
without any floating-point evaluations. The three result indices are
order (ABC,CBA), endpoint type (different,same), and sign (−,+).
The second return value is keyed by order and winding vector. Its
three successive pairs give raw counts, signed degrees, and counts
straddling the pivot in B,C, all in the same sign order.

## Local persistence and winding vectors

For k,δ near any of the four choices, and also along decreasing |k| down to zero,
unit-span roots are confined to bounded parameters. Indeed on either
arm the tangent angle varies by at most |k| log(1+1/R) on any unit
interval of minimum radius R>0. For R uniformly large this is <π/4.
Secants in increasing order lie in this same angular cone by integration,
excluding the π/4 angle at the middle B. On bounded parameter sets
injectivity excludes a limit with the middle point at an endpoint.
Thus the unit-span roots over this family are compact. Scaling back
to any sufficiently small fixed span puts all the vertices and Q in
the open disk, and puts every root in any prescribed pivot interval.
For a fixed pivot interval with closure in the parameter arms' interior,
taking span small ensures all triples with middle there lie on the arms.
Local persistence now follows by transversality, strict missing signs
and compactness. The comparison for δ>π can use the open sector
directly. An outer completion plays no role in the local roots.

On these examples every triangle up to positive dilation is represented
exactly once on the unit-span section. Replacing span by a small fixed
acute gap merely rescales each triangle uniquely, since that gap is
strictly positive and scales linearly. Transversality persists because the
dilation direction lies in the kernel of the three-variable triangle
differential, and is transverse to either section. This transfers the
straddling parity and actual signs to the acute-gap version.

The three arc windings of #229 are locally constant on the genuine
triangle family, even at squares. Fix a sufficiently small span and
homotope k down to zero on the completed sector curves. Every unsigned
selection by order and vector is a compact clopen root selection in
this pivot interval, with no boundary roots by the preceding argument.
At k=0 there are no middle triangles. On a single ray the middle
angle is π. For different rays the angle is at least min(δ,2π−δ).
For δ=π use collinearity. For B away from the origin apply the
angle sum to B, the origin and the endpoint on the other arm,
using that the endpoint on B’s own arm is farther out than B. Thus the degree summed over missing signs is
zero for each order and vector. At the parameters with strict missing
signs each odd order therefore has some full vector giving odd degree
for **both** signs. The same vector works at all sufficiently small
spans by compact continuation over each closed span range. On summing
over winding labels, the 4π/5 example already has the combined odd
count on a single isolated pivot.

The [signed window calculation](2026-12-16-c4-window-jump.md)
turns the combined degree into a local jump of −1 at δ=4π/5.
The [global diagonal calculation](2026-12-16-c4-diagonal-word.md)
shows why the same local data cannot be the only contributions
on a hypothetical square-free Jordan curve.
