# C4 • Two angle lifts and separating chords

Paper proofs after pass 52, based on f2cbedb. No new Lean verification.
The angle lifts exist. The new constraint on predicted corners does not
establish existence of a square.

## 1. TwoLifts from a winding-one point

Use turns, with e(t) = exp(2πit) and b(v) = v/|v| for v nonzero.
Let γ be continuous, one-periodic and injective modulo one, with image Γ.
Assume O off Γ has winding one. Write I and E for the open interior and
exterior. By Jordan separation and winding, both are connected, both
have boundary Γ, and the winding is 1 on I and 0 on E. An elementary
alternative proof of these particular facts is below.

We construct exactly the fields of [TwoLifts](../SquarePeg/LiftRedundancy.lean).
By [pass 43](../SquarePeg/RhoAlphaConstruction.lean), take
α(X) = b(X−O)e(g(X)) on the closed exterior. Indeed t minus a continuous
argument in turns of γ(t)−O is periodic, hence descends to Γ and extends
to a continuous real g on the plane by Tietze. Thus α(γ(t)) = e(t).

**Transport rule.** Suppose a circle-valued f(W,t) is continuous on a
closed side times the parameter circle except W = γ(t). Suppose its
degree in t vanishes off Γ. Given a continuous real lift at one
parameter a for W ≠ γ(a), transport it to t along a circle arc.
Off Γ the result is independent of path because a full turn contributes
zero. At W on Γ use a path missing the unique forbidden parameter.
This punctured parameter circle is an interval, so transport is again
unique. This defines a continuous lift everywhere except the diagonal
and W = γ(a). Indeed at each allowed pair fix one compact clear path,
then allow the last endpoint to move along a short additional arc.
The entire path stays clear for nearby W. A finite subdivision into
local argument charts gives continuous transport by summing argument
increments. This proof works even at a nonsmooth boundary point.

Use two distinct anchors. The lifts differ by a single integer on
the connected open side times the circle. Shift one by that integer.
By density they agree everywhere on their overlap, and the two
relative open domains cover the deleted product. Parameters can be
replaced by boundary points since γ induces a homeomorphism.

* **χ.** Take f(X,t) = b(γ(t)−X)/α(X) on the closed exterior.
  Its degree in t is zero on E. From O take the first hits A of Γ on
  two opposite rays. Each open segment OA is in I. At γ(a) = A use
  Arg((A−X)/(O−X))/(2π) + 1/2 − g(X). The ratio avoids the nonpositive
  real axis since X cannot be in the open segment or equal either end.
  The half turn converts b(O−X) to b(X−O).
* **ψ.** Take f(Z,t) = b(Z−γ(t))e(−t) on the closed interior.
  Its degree is 1−1 = 0 on I. Choose leftmost and rightmost points
  A of Γ. The closed interior lies between those vertical supports
  since points strictly beyond either have a ray to infinity.
  On the left use Arg(Z−A)/(2π) − a, and on the right use
  1/2 + Arg(A−Z)/(2π) − a. Both principal arguments have nonzero
  inputs in the closed right half-plane. Transport gives ψ(γ(t),Z).

Extend values arbitrarily outside the specified domains. Even a
different continuous calibrated α' on the closed exterior works.
Extend α'/α by 1 over the closed interior. The two prescriptions agree
on Γ, so this is a continuous map on the plane and has a real lift h.
Replace χ by χ−h(X). The boundary value of α is unchanged for ψ.

Consequently the pass 44 equivalence gives ChartData on paper. The
integer alignment of ψ with χ is supplied by that equivalence. This
also gives LocalWindingSign by [pass 48](../SquarePeg/SignIdentification.lean).
For [split-lobe](../SquarePeg/SplitLobeChart.lean) take O = P by winding_P.
The construction needs neither an exterior collar nor a triangulated
interior contraction. It supplies neither NoExtra nor a joining family.

### Optional separation proof under the winding-one hypothesis

Let U be any bounded component of the complement. Its boundary lies on
Γ by local connectedness of the open complement. For p in U, b(X−p)
cannot have a real lift on ∂U. Otherwise extend that lift by Tietze
and use its exponential on the closure of U and b(X−p) off U. This
would extend a degree-one map on a large circle over its disk. Thus
∂U = Γ (a proper closed subset lies in a punctured Jordan curve,
where the lift exists), and the winding m at p is nonzero.

For q in another component with winding n, the function
b(X−p)^n / b(X−q)^m has degree zero on Γ. Extend a real lift from Γ
and paste its exponential across U as above, leaving a map on the
plane minus q. Its degrees around a large circle and a small circle
about q must agree, so n−m = −m. Hence n = 0. There is a bounded
component containing O, and it is the only bounded one. There is only
one unbounded component since the exterior of a large disk is connected.
Finally the complement of the closure of E is bounded, contains O and
has boundary contained in Γ. The same first pasting argument applied
to this open set forces its boundary to contain all Γ. Thus Γ lies in
the closure of E too. This proves the facts used above without a
Schoenflies assumption.

## 2. Integer labels force short interior crosscuts

Let P,Q be distinct interior points outside a closed disk D, and
K any connected subset of I containing P and Q. K need not be
compact or path connected. Choose continuous real arguments on D
for P−W and Q−W and let F(W) be their difference in turns.
Define on Γ ∩ D

    d(W) = ψ(W,P) − ψ(W,Q) − F(W).

This is a continuous integer because the two α factors cancel.
For distinct A = γ(a), B = γ(b) on Γ ∩ D, put

    h(Z) = ψ(A,Z) + a − ψ(B,Z) − b.

The terms a and b restore the boundary phases divided out by the
chart. They cancel in h(P) − h(Q), but the half-integer test requires
them. For Z off [A,B] put L(Z) = Arg((Z−A)/(Z−B))/(2π), in (−1/2,1/2).
On I off the segment, h−L is integer valued. Crucially,

    (h(P) − L(P)) − (h(Q) − L(Q)) = d(A) − d(B).

Indeed F(A)−F(B) = L(P)−L(Q) as real numbers. For either fixed
target the vectors from D to it lie in an open half-plane by strict
separation, so the argument difference has absolute value less than
half a turn. There is no hidden branch integer.

The open interval between h(P) and h(Q) therefore contains exactly
|d(A)−d(B)| half-integers. Each is attained on K by connectedness,
and a half-integer requires Z strictly between A and B. On each
interior interval of that segment h is constant by continuity.
Consequently distinct levels require distinct interior intervals.
For the resulting witnesses Z_j, sorting along the chord gives

    2 Σ dist(Z_j,Γ) ≤ |A−B|.

Indeed the open intervals centered there of radii dist(Z_j,Γ) stay
in their respective interior intervals. This uses Euclidean clearance,
independent of positive rescaling of a sector height.

**Shortest cuts.** For every integer k from min d through max d − 1,
choose closest A,B in the compact sets d ≤ k and d ≥ k+1 respectively.
Their distance δ_k is positive. No point of Γ lies strictly between
them, since such a point belongs to one class and shortens the pair.
By the previous paragraph K meets (A,B), hence this entire open chord
is interior. Its single level forces d(A) = k, d(B) = k+1. Every
connected interior set joining P,Q meets it. In particular it is
a crosscut separating P from Q in I. The lens inside D of the two
open radius-δ_k balls about A,B misses Γ by the same shortening
argument and lies in I by convexity and the midpoint.

Different thresholds give disjoint open chords. For k < l denote the
lower and upper endpoints A_k,B_k and A_l,B_l. A transverse interior
crossing gives by strict triangle inequalities through the crossing

    |A_k−A_l| + |B_k−B_l| < δ_k + δ_l,

impossible since the first pair straddles k and the second l.
Collinear overlap would put a boundary point in an open interior
chord or make the two endpoint label pairs identical.

## 3. Application to the actual parent family

Use the [gap notation](../SquarePeg/GapWinding.lean) of a UnitPair.
D is the closed unit disk, P = 1+i, Q = P R, and γ(r) = R, γ(c) = i,
γ(d) = 0. Both targets have modulus √2. Write K for the image of T
under Z = γ(x)+γ(y)−γ(z). By [parentLocus](../SquarePeg/ParentPath.lean)
and the two wall parents it is connected, interior, and contains P,Q.
Indeed for each positive prediction Z the given calibrated ψ(γ(t),Z)
lifts b(Z−γ(t))e(−t) periodically. Thus the winding at Z is one,
so Z is geometrically interior. We may use Section 1 with O = P.

By [phi_eq_psi_sub_add_int](../SquarePeg/PhaseHeightChart.lean)
the phase difference at R and i is n = φ(r)−φ(c), a nonzero integer.
Equivalently the phase and our ψ difference have equal exponential
and differ by a constant integer on the parameter line. On D each
target subtends angle at most 2 asin(1/√2) = π/2, hence F varies by
at most half a turn. F(R)−F(i) is integral, hence zero. Thus

    d(R) − d(i) = n.

For each of the |n| intervening thresholds, zero belongs to one
class, and one of R,i to the other. Thus δ_k ≤ min(1, |R−i|).
There are at least |n| disjoint open crosscuts as above. For EACH
there is a genuine triple in T whose prediction Z is on it, with

    dist(Z,Γ) ≤ δ_k/2,     |Z| < 1,
    √2 leg = |Z−γ(z)| < 1 + |γ(z)|.

The last identity is the diagonal formula for the right isosceles
parent. In particular a wall hit has leg < 1/√2. A hit with leg ≥ 1
has pivot displacement > √2−1. Neither conclusion assumes a path
in T. Separately, applying the packing inequality directly to R,i
bounds the infimum clearance on K by |R−i|/(2|n|).

**Behavior near an end of the cut.** For Z = (1−t)A+tB on a
minimizing chord of length δ, the lens argument gives

    dist(Z,Γ) ≥ min(tδ,(1−t)δ,1−|Z|) ≥ δ² t(1−t)/2.

Indeed |Z|² ≤ 1−δ²t(1−t) by the squared convex combination identity,
and the open ball of the first radius lies inside the lens. Thus
clearance can vanish only at an end, with a linear lower bound
in the distance to that end for each fixed cut. Conversely on a
square-free curve, as predictions approach either end along this cut,
the legs must tend to zero. Otherwise a subsequence of vertices
converges by compactness to a nondegenerate square with that end as
its fourth vertex. The three vertices must therefore converge to
the same end. This argument does not ensure such a sequence exists.

**Remaining gap.** A small positive upper bound does not supply a
sequence with clearance tending to zero at positive leg. The hits
need not be on the pivot wall, nor on a single pivot side. A next
test is to restrict to preimages of a shortest cut and study whether
a sequence approaching either end can have all three vertices
collapse there. A uniform positive leg on such a sequence would
give a square by compactness of Γ and the diagonal formula.
No implication to PhaseHeightCompatibility, C4 or ROOT is claimed.

## 4. Exact polygon test

[The script](split-lobe-crosscut.py) uses the pass 51 vertices and
integer arithmetic in Z[√3]. Normalize d(0)=0. The disk branch for
each target uses the cut from the target radially outwards. A positive
crossing adds one to its branch counter. The script counts crossings
with a half-open vertex convention. None occur on any edge retained
for the disk. The disk pieces have labels 0 and −1 with R and i in
different classes. Projection certificates bound all 36 opposing
pairs below by (√3−1)/2. Equality occurs at vertex 1 and the midpoint
of edge 8 (zero-based). Thus every connected interior joining set in
this example reaches clearance at most (√3−1)/4. This tests the
geometric lemma only. As recorded in pass 52 the example lacks the
required parent joining and NoExtra.

Review covered anchor signs, transport at the deleted diagonal,
separation by winding, the integer count and the shortest-chord
argument. Lead, Euclid, Degree and Turn ran, with Connector checks
combined with Degree and Scale and Cusp checks combined with Turn.
No separate Gauss, Erdős or Ramanujan run. The proof and exact script
have not been certified in Lean.
