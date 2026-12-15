# C4-G · A single cusp branch can obstruct every avoiding loop

This is a paper-level test of the [aligned loop argument](2026-12-14-c4-aligned-loops.md).
There are genuine Jordan domains where even a *liftable interval* of exact
three-contact configurations with the missing vertex strictly exterior
blocks every loop of nonzero boundary degree. The branch uses points
only on a square-free proper subarc. The rest of the Jordan curve can
have squares. This is an obstruction to a local avoidance argument,
not a counterexample to the conjecture or to the implication from an
essential family in the aligned loop argument.

## A variable-width cusp

Let L > 0 and let f on [0,L] be strictly increasing with f(0)=0 and
Lipschitz constant k < 1. Take the Jordan interior

    Ω = {(x,y) : 0 < x < L, −f(x) < y < 0}.

Its boundary consists of two graphs and the vertical closing interval.
One can use f(x)=mx for 0 < m < 1, or f(x)=mx²/L with 0 < m < 1/2.
The latter has a common tangent at the tip. Multiplying f by arbitrarily
small positive factors preserves the hypotheses.

The two graphs together form a square-free simple arc. Three vertices
on one graph would give perpendicular chords within a strict slope
cone, which is impossible. For two vertices per graph, opposite pairs
would likewise give perpendicular diagonals. Adjacent pairs would give
parallel opposite edges, but one would be horizontal while the chord of
the lower graph has strictly negative slope. A contact at the common
tip can be assigned to either graph.

For 0 ≤ X ≤ L put D=f(X) and take

    A=(X,−D),    H=(X,0),    B=(X−D,0),    Q=(X−D,−D).

Then B−H=i(H−A), and Q=A+B−H. For X>0 we have 0<X−D<X,
so strict increase puts Q strictly outside the closed domain. These
triples form a compact interval K with a single collapse at X=0.
Their relative phase α(H)/α(A) lifts on the interval with value zero
at that endpoint. The maximum diagonal is √2 f(L), at least 2√2
times the inradius since Ω lies in a horizontal strip of width f(L).

The two winding vectors of [the missing-vertex test](2026-12-14-c4-missing-vertex-winding-crossing.md)
are zero on this branch. Indeed interpolate f to a linear function
mx with 0<m<1. At fixed X>0 all triples stay genuine and nondegenerate,
and Q remains exterior. The arc-plus-chord loops vary continuously
and avoid their respective anchors. For the linear domain the loops
are contained in the closed convex triangle, so all Q indices vanish.
The loop opposite A retraces a horizontal segment. The loop opposite
B lies strictly to its right. The loop opposite H lies in the closed
half-plane y≤0, avoiding H on its bounding line, so also has index zero.

The extra contact on the open diagonal HQ is explicit. Its horizontal
coordinate x solves x+f(x)=X, so it lies strictly between X−D and X
and is unique by strict increase. The square center O=(X−D/2,−D/2)
is strictly interior because f(X−D/2)≥D−kD/2>D/2. The other shorter
completion T=A+H−O=(X+D/2,−D/2) is genuine only at the unique X>0
with X+D/2=L. Thus even the extra crossing does not provide shorter
completion on a nontrivial interval of this blocking branch.

## The exact obstruction in the product

For κ=+1 use the aligned target exp(−3πi/4). For a point b=(u,0)
on the upper boundary and p=(u+l,−r) in Ω with l>r, put

    t=(l−r)/(l+r),       D=(l²+r²)/(l+r)=l−tr=r+tl.

Then 0<t<1 and 0<D<l. With complex notation the aligned formulas give

    b+(1−it)(p−b)       = (u+D,−D),
    b+(1−it)(p−b)/(1−i) = (u+D,0).

In particular if D=f(u+D), these are the actual A,H of K at X=u+D,
and B=b. Directly, H−p=r(−t+i), A−p=−t(r+il). Their argument
difference is −3π/4, as also follows from the aligned formulas.

Now take any path (b,p) in the boundary times Ω for which b traverses
the entire upper side from u=0 to u=L, allowing arbitrary backtracking
on that side. At the start l>r since r<f(l)<l. At the finish l<0.
Stop at the first equality l=r. Throughout this initial portion
l≥r>0 and u+D≤u+l<L, so the continuous scalar

    D−f(u+D)

is defined. Initially it is positive because f(D)<D. At the stop
D=l=r, and it is negative because r<f(u+l). Thus at some earlier
time there is exact equality with 0<t<1, giving a member of K with
the prescribed incidence. This uses no restriction on how p moves
inside Ω.

Every loop with nonzero degree in the boundary factor contains such
a traversal, reversing the loop if necessary. Indeed continue a lift
of the boundary parameter over repeated periods in the positive
direction of degree, using a coordinate increasing from left to right
on the upper side. Between a lift of the left endpoint and the next
right endpoint take the last departure before first arrival. This
proves the claimed obstruction. Reflection gives the opposite
handedness. In particular even exact control of the domain thickness
and a thin two-graph collar cannot in general supply an avoiding loop
for a prescribed exterior branch. The proof applies to any family
containing this interval, regardless of its other configurations.

At the tip itself angular exclusion does work for sufficiently small k.
For k<1 every direction from the tip to another boundary point lies
between −arctan k and 0, a sector narrower than π/4, while a genuine
square triple requires angle π/4 at B. The obstruction above occurs
during the transition away from the tip. It is missed by testing
the tip alone.

## A farthest-point tie with two distinct returns

Take L=1, f(x)=mx with 0<m<√2−1. Set u=(1+m²)/2,
X=u/(1−m)<1 and s=mX. Then V=B=(u,0), Q=(u,−s) and
√2s<u. The two farthest boundary points from V are precisely
(0,0) and (1,−m), both at distance u. The third vertex has distance
1−u<u, and squared distance is strictly convex on each edge.
In the open disk of radius u about V, the entire section of the
line y=−mx is the open lower edge between those two farthest points.
Within the closed exterior intersected with this disk, that section
is locally adjacent only to the side y+mx≤0, because the triangle
interior occupies its upper side locally. Thus the portion y+mx>0
is relatively open and closed, separating V from Q.

The straight segment VQ returns to the boundary at (u,−mu). The
minor arc VQ of the candidate square's circumcircle has center
(u+s/2,−s/2) and radius s/√2. Its interior lies at 0<x<u and
−s<y<0. Along it y decreases from 0 to −s and |dx/dy|≤1, so
y+mx decreases strictly from mu to mu−s<0. Its unique return is
therefore another point of the open lower edge, distinct from the
straight return. For either return the two boundary routes from V
contain the two respective farthest points. Both returns occur on
the same square-free two-graph subarc. This demonstrates the local
geometry of a tie, without asserting a nonzero relative class for
the missing edge.

The vertical closure matters. For general f the terminal triple at
X=L continues with H=(L,0), A=(L,−v), B=(L−v,0) as v decreases
from f(L). The fourth point (L−v,−v) becomes genuine at the unique
solution v=f(L−v) in (0,f(L)), by strict monotonicity and opposite
endpoint signs. This gives an explicit square on the closed curve.

## Scope for winding and caps

This cusp has no forced high winding. In particular it does not
realize the [nested caps](2026-12-13-nested-caps.md) around a common
flank endpoint. For a linear wedge the boundary is polygonal, and
for the quadratic choice each straight ray from a point off the
curve meets the quadratic graph at most twice. Choosing a generic
ray avoids coincident straight edges, so the angular range on any
subarc is bounded independently of the width parameter. The aligned
test uses the actual two graph contacts and says nothing about whether
such a whole interval belongs to a critical essential K on the
hypothetical fixed square-free curve.

Conversely [folded affine returns](2026-12-12-folded-return.md) can
provide arbitrarily many local reversals on a square-free arc, but the
folds stay outside the hollow disk at their specified center. At that
center they do not provide returns to a base circle of radius smaller
than the inner radius. In the [shared-tip scaling](2026-12-12-connected-return.md)
with inner radius R and winding W of order R⁻², the base W⁻³ is of
order R⁶, strictly smaller. Those models also do not specify the
Jordan interior through which p must move. The two obstructions
cannot simply be combined. What remains is to exploit the actual
global winding and essentiality constraints to exclude blocking
branches on the same curve or to force shorter completion throughout
an essential crossing. C4 and ROOT remain open.
