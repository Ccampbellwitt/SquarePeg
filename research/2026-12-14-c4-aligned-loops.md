# C4-G · Aligned incidence blocks loops with boundary winding

Paper-level consequences of the hypotheses in
[aligned incidence](2026-12-14-c4-aligned-incidence.md).
These use an essential compact connected family of genuine triples
on the same Jordan curve. They do not establish a contradiction or
resolve C4.

## 1. The actual relation

Let Ω be the Jordan interior, α a positive boundary coordinate, and K
the fixed-handedness continuum with B−H = κ i(H−A), κ = ±1.
Write Z for the nonempty collapse locus. The phase F = α(H)/α(A)
has no continuous real lift vanishing on Z. We take lifts in turns
with exponential e(u) = exp(2πiu). For p in Ω put
β_p(Y) = (Y−p)/|Y−p|. Let D consist of pairs (b,p) in Γ × Ω for
which some z in K satisfies

    B(z) = b,    Φ(z,p) = β_p(H(z))/β_p(A(z)) = exp(−κ3πi/4) = ξ.

This is relatively closed by compactness of K. By §2 of the
[connected incidence proof](2026-12-14-c4-connected-leg-incidence-sweep.md)
there is a jointly continuous real h(z,p) with Φ = F e(h) and
h = 0 on Z × Ω. Indeed take the difference at H and A of a joint
lift of β_p/α, which exists by contracting the center inside Ω.

## 2. Signed sheets for loops with arbitrary backtracking

**Every loop in the complement of D has degree zero on the Γ factor.**
Write such a loop as (b(u),p(u)) for u on the oriented parameter circle.
Its compact image permits a small uniform perturbation of b alone
preserving avoidance. Approximate a real lift of α(b(u)) on one period
by a piecewise linear function with the same endpoint increment n and
no constant pieces, by interpolation and a small perturbation of
the internal knots. Extend by increment n and project back by α inverse.
The new b has the same degree n. Subdivide so each linear piece spans
less than one turn.

Let a be the real argument in turns on the circle minus ξ normalized
by a(1)=0. On the compact set of pairs (z,u) with B(z)=b(u), set

    f(z,u) = a(Φ(z,p(u))) − h(z,p(u)).

Avoidance makes this continuous. It vanishes at collapsed triples and
e(f(z,u)) = F(z). For a boundary value B(z) away from the finitely many
vertex values, sum f over its inverse sheets u, each weighted by the
sign of the slope of the piece containing u. At a vertex count a
through-going sheet once with its common sign, and a local maximum
or minimum with weight zero. Use the same convention at the period
cut and count distinct preimages separately.

The sum S(z) is continuous. Around each through-going preimage the
local inverse is continuous. At a fold there are either two nearby
preimages with opposite signs or none, and their contributions tend
to zero by continuity of f on the matching set. Compactness of the
parameter circle excludes additional sheets away from these finitely
many neighborhoods. The signed number is n, by the circle degree
formula at regular values and the same cancellation at vertices.
Consequently e(S)=Fⁿ and S vanishes on Z. If n is nonzero,
e(S/n)/F takes values in the finite group of |n|-th roots of unity.
Connectedness of K and its value 1 on Z force this quotient to equal
1 everywhere, contradicting the hypothesis.

In particular α(b) lifts on each open component of the complement,
by the covering-space lifting criterion (the ambient space is locally
path connected). In the cover ℝ × Ω no component of the lifted
complement meets any nontrivial integer translate of itself. This
does not give a single b for which all p are forbidden.

## 3. Fixed displacements on collars

Let J map the closed unit disk homeomorphically onto the closed
Jordan domain with J on the unit circle equal to α inverse. Such
a chart follows by Schoenflies and a radial extension of a boundary
reparametrization. Fix any angular shift v in turns and use

    p(b,r) = J(r e(v) α(b)),    0 ≤ r < 1.

At each fixed r this loop indexed by b has degree one in the boundary
coordinate and so meets D. More strongly, for any compact connected
set of parameters (r,v) with r<1 the phase Φ(z,p(B(z),r)) using
those shifts has the same relative class as F on every slice,
since its correction h is continuous and zero at collapse. By the connected localization theorem one connected compact set of exact
witnesses covers that entire parameter set. This gives no continuous
choice of witness.

For **Euclidean distance** take 0 ≤ r₀ < r₁ < 1 with v fixed.
For every continuous function d(b)>0 satisfying

    |b−p(b,r₁)| < d(b) < |b−p(b,r₀)|    for every b,

there is an aligned pair with |b−p(b,r)| = d(b) somewhere in this
collar. Indeed the connected set of witnesses covering [r₀,r₁]
has both signs of |B−p(B,r)|−d(B). In particular for v=0 and
r₀=0 every constant distance strictly between zero and
dist(J(0),Γ) works by taking r₁ sufficiently close to 1 using
uniform continuity. No radial monotonicity of the chart is required.
For a nonzero shift there need not be such a bracketing for an
arbitrarily small fixed distance.

## 4. Metric exclusion test

The preceding arguments are topological. To see the geometric
restriction, write x=|A−p|, y=|H−p|, s=|B−p|, t=x/s and
u=(A−p)/x at an aligned pair. Then H−p=yξu, and
(1+κi)ξ=−κi√2 gives

    B−p = −κi(x+√2 y)u,    s=x+√2 y,
    |A−B|²=s²+x²,         0<t<1.

In particular s ≥ (1+√2)dist(p,Γ). At a minimum of maximal
diagonal M_* there is also s²+dist(p,Γ)² ≤ M_*². A loop of
nonzero boundary degree avoiding all such actual configurations
would contradict §2. For example it would suffice that at each
point at least one of these necessary inequalities fails strictly.
No existence of such a loop is asserted. At constant distances
s tending to zero the witnesses can collapse since |A−B| ≤ √2 s.

## 5. A boundary limit retaining the real fourth-point side

There is a connected compact family of tuples (z,v,t) in
K × [0,1] × [0,1] projecting onto the full v interval. Put
Y = J(e(v)α(B)). On this family

    A = Y + κ i t (B−Y),
    H = Y + (1−κ i)(1−t)(B−Y)/2,
    Q = Y + (1+κ i)(1+t)(B−Y)/2,

where Q = A+B−H. Indeed these formulas with p in place of Y follow
from §4. For each fixed r<1 use §3 on the full closed shift interval
and append the continuous t coordinate. Take a subsequential Hausdorff
limit as r increases to 1, using compactness of the ambient product.
Connectedness, surjectivity onto the interval and the equations persist
by compactness and continuity.

At v strictly between 0 and 1, B differs from Y. The point Y lies on
the circle of diameter AB by the first equation, allowing Y=A at
t=0 and Y=H at t=1. Thus this need not supply four distinct contacts.
For square-free Γ the point Q remains off Γ at these levels, since
|A−B| ≥ |B−Y| > 0. Any fixed interior or exterior label on the
noncollapsed triples is retained. On each closed shift interval
strictly inside (0,1), compactness gives strictly positive clearance.

At v=0 and v=1 the formulas force collapse, and conversely collapse
requires B=Y. Project the limiting family to the tuples (z,Y).
On this projection α(Y)/α(B) has no real lift zero at collapse.
Otherwise pull the lift back to the connected limiting family and
subtract v. This continuous integer would equal 0 at one end and
−1 at the other. This is a relative obstruction for the new pair
B,Y. It does not establish the original obstruction for A,H on
this projection, or produce a smaller essential square triple.
