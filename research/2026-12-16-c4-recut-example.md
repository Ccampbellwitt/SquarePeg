# Genuine local recut cycles with one positive side sign

This example tests the canonical phase argument of the [recut
calculation](2026-12-16-c4-ray-cycle.md). It has a genuine square, so it makes no claim against square
existence. It shows why the curve order, actual embedding, three
negative and one positive canonical side signs, two strict diagonal
signs, and odd local positive-source count on an isolated recut
cycle are insufficient by themselves to contradict its winding.

## 1. A loop with an exact antipodal carrier

Set e=6/5, d=1/10, and choose δ>0. Make an arch above the horizontal
axis from (d,0) to (−d,0) through a unit square centered at O=(0,1).
For sign pairs (a,b) in the order

    (1,−1), (1,1), (−1,1), (−1,−1)

use the segments

    O + (a,b)/2 + t(−2b,a),    −1/100 ≤ t ≤ 1/100.

Join their consecutive ends and the two arch endpoints by straight
segments, in the indicated order. This is a simple arch. The outside
vertical segments have x=±.52, the top horizontal one has y=1.51,
and the initial and final connectors lie below y=.49 apart from
their upper endpoints, in opposite half-planes. Its width is 1.04.

Traverse this arch, then the path A, then the identical arch
translated by (e,0), then the path B, where for 0≤θ≤π

    A=(e/2−(e/2+d)cos θ,−(e+δ)sin θ),
    B=(e/2+(e/2−d)cos θ,−δ sin θ).

The two arches are disjoint and the lower half-ellipses are
strictly nested, with the prescribed endpoints. This gives a
positive Jordan curve. For example its rightmost vertical side
runs upward. Parametrize the two arches identically and the two
lower arcs identically in θ, with the second half of the whole
period consisting of the translated arch and B. Corresponding
positions half a period apart have distance e, since B−A is
e(cos θ,sin θ). The gap-half circle is therefore an exact
carrier K of length e. In fact this is the exchange length by
intersection of exchange-invariant continua. Take f=gap−1/2.

## 2. A transverse square and four excess sectors

The four segment midpoints form the unit square above, in positive
order. Their circumradius is R=1/√2. Denote their unit radial
vectors by w_j=(a,b)/√2 in the indicated order, identifying the
plane with the complex numbers. Take the following parameter
space P of four weights p_j. They are nonnegative with sum one
and supported on two cyclically consecutive positions. P is a
circle made from the four edges between the coordinate vertices.

For r just below R find a center Z, an angle φ near zero and
a number t>0 so that all four points

    V_j=Z+(r+t p_j) exp(iφ) w_j

lie on the corresponding segments. The equations are the four
normal projections of V_j−O−(a,b)/2 against (a,2b), indexed by j.
At (Z,φ,t,r)=(O,0,0,R) the columns for Z and φ are

    a,    2b,    ab/2.

They are independent and all sum to zero. The t column has entries
3 p_j/√2, with positive sum. Hence the system has invertible
derivative in the four unknowns at every p. The implicit function
theorem on a uniform neighborhood by compactness gives unique
nearby solutions continuous in p and r. The r column has entries
3/√2, so t_r=−4 at R by summing the rows. Thus t is strictly
positive for r below and sufficiently close to R. All vertices
remain in the interiors of the four segments.

Put h=√2 r. Then e/√2<h<e. The vertices form orthogonal rays
of minimum radius r and with at most two consecutive excesses.
Each open sector has two consecutive minimal vertices. They
form the directed base of the ray-cycle normalization, the
other two points lying on its outward orthogonal rays. At each
sector end three radii are minimal and the two available bases
are exactly the two recut choices. Thus the construction gives
a circle of genuine configurations in that quotient. A direct
check of elegance is available by deforming the convex four-mark
polygon to the positively oriented curve in this example.
The top and vertical joins coincide with, or can first be moved
to, the corresponding polygon sides by sweeping the small
outer caps. More explicitly, the subarc between each consecutive
pair among the first three sides lies in the exterior half-plane
of its chord, and its cap is disjoint from the other arcs and
their caps. These caps lie in the respective strips x≥.48,
y≥1.48, x≤−.48, and meet only at common marked endpoints when
trimmed by the neighboring chord. This follows from convexity
of the upper chain and proximity to the four midpoints. After
straightening them, the return arc from the last to the first
mark and the closing chord bound a Jordan disk missing the
other sides in its interior. Indeed that arc stays below the
bottom chord near the first arch and runs outside the other
sides, while vertical upward rays at the top marks escape.
Straighten in this disk fixing the marks. Equivalently all
these checks can be made at the exact square and continued
by local stability of the comparison.

The excess phase has degree ±1. Up to a constant unit factor
and a choice of starting index, it is the normalization of

    (p₀−p₂) − i(p₁−p₃),

which traces the diamond once. Replacing the starting index by
the fixed canonical index only rotates or reverses this phase.
The choice is fixed since all four physical parameters remain
in the first half period. Their positive forward diagonal gaps
are strictly below one half when the endpoints are taken in
the displayed increasing order. All four sides stay strictly
shorter than e and both diagonals strictly longer. Exactly
one directed side has positive f, namely the return from the
last to the first vertex. Each directed side is the base at
exactly one outgoing recut, so precisely one such source is
positive.

The contacts also give a local degree count. At a sector endpoint the excess is concentrated
at one vertex. On that face the variables Z,φ,t above give
a nonsingular system of four real equations on the four vertex
lines. They parametrize the regular shape manifold for fixed
h near this recut, with the excess parameter a positive constant
multiple of the normalized excess. In the ray-cycle equations
one may solve the two complex residuals for the two nonbase
vertices and then the length equation for the radial coordinate
of the base vector. This gives the same manifold, so the
intersection is transverse and each face contact has signed
degree ±1. Uniform local uniqueness for all p makes the circle
isolated in the quotient at this h. Indeed nearby eligible
shapes recover p by normalizing their four excesses, whose
sum is positive there, and the center and angle are continuous
near the displayed family. The isolated component therefore
has odd positive-source degree. No statement is made about the
sum over other components of this curve or about continuing
this isolated component up to e.

## 3. Check on the smooth two-harmonic example

For small ε>0 take γ(z)=z+εz² on the unit circle. This is a
positive smooth Jordan curve by factorization of the difference,
and the half-period gap gives the exact carrier with e=2. Relative
to the point ε, polar coordinates are given by

    γ(exp(it))−ε = exp(it)(1+2i ε sin t).

The polar argument θ=t+arctan(2 ε sin t) has positive derivative.
The radial function in this variable is

    H(θ)=1+2 ε² sin² θ+O(ε³)

with error also in C¹, by smooth inversion on the compact circle.
Look for an axis-parallel square centered at ε+q with q real,
and vertices q+R(a+ib)/√2 relative to ε. Reflection reduces
the radial membership equations to the two upper vertices.
At ε=0, q=0, R=1, their Jacobian columns for q,R are a/√2
and 1. The implicit function theorem and the radial expansion
give R=1+ε²+O(ε³), q=O(ε³). In particular R>1.

For the full four-point membership equations take as defining
function the radius about ε minus H of the polar argument.
Its derivatives at this square in the center variables have
entries a/√2+O(ε²), b/√2+O(ε²). The angle column for rotation
about the square center has entries −2 ε² ab+O(ε³), since
the centering correction q is of order ε³. After division by
ε² that column is independent of the two center columns in
the limit, and their common left null vector tends to a positive
multiple of (1,1,1,1). The individual radial derivatives are
1+O(ε²). Consequently the same implicit construction works
with r just below R and still above one. The resulting h lies
strictly between √2 and 2. All marks are elegant by convexity
for small ε, and the excess phase again winds once. Here all
four forward side gaps are below one half. Thus this second
example has no positive-source contribution on the local loop.
