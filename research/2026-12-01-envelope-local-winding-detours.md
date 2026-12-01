# Anchored envelopes: arc winding, geometric separators, and intrinsic detours

Status: paper-level conditional deductions from Hugelmeyer's essential boundary-anchored path; supporting finite algebra in Lean. No proof of the general conjecture or novelty claim.

## 1. Published input and exact scope

Hugelmeyer, *Inscribed squares and relation avoiding paths*, arXiv:2301.01340v1, https://arxiv.org/html/2301.01340v1, proof of Theorem 1 (in particular the construction before the exterior push), constructs an essential path through the ordered-pair cylinder for a square-free counterclockwise Jordan curve. Use a continuous pair (u(t),delta(t)) with 0<delta<2pi, with delta tending to 0 and 2pi at the respective ends (reverse time if necessary). Put a=gamma(u), b=gamma(u+delta), w=b-a, c=a+Jw, d=b+Jw. The anchored points are on the boundary; the completed points are strictly interior. This is stronger than the unanchored exterior-path definition. We take this published topological input as a hypothesis; it is not formalized here.

The boundary arc A is the oriented forward arc from a to b; B is its complement. Close each by the reverse chord to obtain loops. Both completed vertices avoid these loops (they avoid the boundary and have distance L=|w|>0 from the line of the chord). Their integer winding indices k_c,k_d on A are constant along the path by homotopy invariance with moving reference points; on B they are 1-k_c,1-k_d. Small parameter arcs and their chords have uniformly vanishing diameters at the respective ends by uniform continuity. These indices are independent of the smoothness of gamma. No identification with the parities of every unanchored envelope in Hugelmeyer's Lemma 2 is asserted.

## 2. Opposite-ray and maximal-square separators

Fix an interior p. The lifted boundary argument about p satisfies theta(u+2pi)=theta(u)+2pi. Its periodic part is uniformly continuous. The argument difference theta(u+delta)-theta(u) tends to 0 and 2pi at the two ends, so some configuration has difference pi. Its chord contains p: a=p-se, b=p+te, with s,t>0 and e unit. If r=dist(p,boundary), then s,t>=r and L>=2r. Completed vertices have squared distance at least 5r² from p; since they are interior, the maximal boundary distance R satisfies R>sqrt(5)r. This is a sufficient annular criterion by contradiction, not claimed stronger than known annular results.

For K=conv(gamma), the square and the half of B(p,r) on the other side of the chord lie in K and have disjoint interiors. The completed vertices are interior to K, so area(K)>(4+pi/2)r². Inradius is attained in the compact closure, at an interior point. Thus the reverse non-strict inequality with inradius suffices for existence.

Let S_K be the maximum side length of a square contained in K (compactness). If 2r>=S_K, the anchored configuration would have L=S_K. Translating toward the completed vertices makes all four vertices interior to K: a,b move a short fraction of the way toward c,d by convexity, and c,d remain interior by openness. A slight dilation around the center then gives a larger square in K, contradiction. This recovers the convex case and gives a sufficient condition for certain nonconvex domains. The same argument works for a fixed orientation e with maximum S_K(e), if some p has the sum of first boundary distances on opposite rays at least S_K(e) for every e. Actual endpoints may be beyond those first hits. No analogous enlargement inside a nonconvex domain is assumed.

## 3. Winding-carrying arcs and scale-free hull criteria

A point with nonzero winding about a compact loop belongs to the interior of its convex hull: points outside or on the hull boundary have winding zero, since an avoiding ray to infinity exists (the point is not on the loop). The chord contributes nothing beyond the hull of the arc. Each completed vertex lies at diagonal distance sqrt(2)L from one anchored endpoint. A shrinking arc with nonzero index about either completed vertex therefore has diameter >sqrt(2)L, hull area >L²/2, and hull perimeter >(2+sqrt(2))L. The strict inequalities follow from the completed point lying strictly inside the hull, using monotonicity of area and perimeter of compact convex planar sets; a strict enlargement of the triangle with nonempty interior increases each. In particular if every sufficiently short parameter arc obeys at least one of the opposite weak inequalities, no essential path can exist. If one tail carries both vertices with nonzero index, its hull contains the full square and extends strictly beyond it: area>L² and perimeter>4L.

Distinguish two statements: unequal indices k_c != k_d imply separation on both complementary loops. If neither tail carries both indices nonzero, the pair must be (0,1) or (1,0). These are not equivalent; unequal indices can still have a common nonzero tail. If k_c=k_d, one complementary tail has both indices odd. A tail carrying nonzero index about a vertex accumulates only at points with arbitrarily small violating arcs. Its accumulation set is nonempty, compact and connected (nested closures of continuous tails). If the exceptional set is totally disconnected, that tail converges to a single point.

## 4. Cross-time chord sweeping

At time t0 on a winding-carrying collapsing tail choose an interior completed point q with nonzero winding. Orient time toward this end. The winding of the later arc/chord loop about fixed q eventually vanishes: its diameter tends to zero and it lies arbitrarily close to the boundary. Homotopy invariance forces a crossing, necessarily on a future chord since q is interior. Its length is at least 2 dist(q,gamma). The same argument works for the whole open disk of radius r=dist(q,gamma) about q: the disk avoids the initial loop because the arc is boundary and the chord is at distance L>=r. Every point of that disk belongs to some future chord. This gives a swept-union area lower bound pi*r² but not a positive uniform cost across scales.

Local spiral and polygon examples discussed in the conversations were not independently reproduced for this PR; they are not relied upon as counterexamples. Local crossing constraints alone are not asserted to prove noncollapse.

## 5. Unequal indices force intrinsic separation

Normalize a=(0,0), b=(L,0), c=(0,L), d=(L,L). If k_c != k_d, every continuous interior path from c to d crosses [a,b], because otherwise it avoids the closed arc loop and winding would be constant. The crossing is (x,0) with 0<x<L. The sum of Euclidean distances to the crossing is >=sqrt(5)L (reflect the second endpoint across the base and use the triangle inequality). At least one of the two distances is >=sqrt(5)L/2. Thus intrinsic length distance is >=sqrt(5)L and every connecting path has diameter >=sqrt(5)L/2. A local path-length ratio strictly below sqrt(5) at even one configuration rules out unequal indices on the entire essential path. In conjunction with the hull area <=L² on all sufficiently short arcs, this forces square existence. A ratio bound on all pairs in a neighborhood is useful only if both completed vertices and the connecting paths satisfy the required condition.

## 6. Quasihyperbolic strengthening

Let k_Omega(c,d) be the infimum of integrals |dz|/dist(z,boundary) over rectifiable interior paths. On the first portion up to a crossing, dist(z,boundary)<=|z-a|. Lifting the polar angle about a, the length in logarithmic polar coordinates is at least sqrt(log(L/x)^2+pi²/4): the endpoint arguments differ by pi/2 modulo 2pi. Apply the analogous estimate about b to the second portion, with x replaced by L-x. The Euclidean triangle inequality for the two vectors (log(L/x),pi/2) and (log(L/(L-x)),pi/2), plus x(L-x)<=L²/4, yields

    k_Omega(c,d) >= sqrt(pi²+log(4)²) = approximately 3.43384.

For the curvature -1 hyperbolic metric of a simply connected proper plane domain the Koebe quarter theorem gives density >= 1/(2 dist(z,boundary)), so d_hyp>=k_Omega/2. Via a Riemann map phi, writing zeta=phi^-1(c), eta=phi^-1(d), the disk distance formula d_hyp=2 atanh(rho) gives

    rho=|(zeta-eta)/(1-conj(zeta)*eta)|
        >= tanh(sqrt(pi²+log(4)²)/4) (approximately 0.6954).

These are paper-level analytic estimates. Use the exact threshold rather than rounding in a theorem. An essential path with even one configuration strictly below the threshold must have equal arc indices. The threshold is not known to be achieved or crossed universally. Finite conformal energy alone does not bound intrinsic detour ratios: an inward cusp attached to the upper edge of a rectangle forces points on opposite sides to detour below its tip even with finite area and rectifiable boundary. This is not an envelope example.

## 7. Earlier area-transfer observations, audited

For smooth boundary anchoring, the completed maps C=(I-J)gamma(u)+J gamma(v), D=-J gamma(u)+(I+J)gamma(v) have equal signed Jacobians, namely dot(gamma'(u),gamma'(v))-det(gamma'(u),gamma'(v)). For any differentiable moving square the difference of vertex area forms alpha(c)-alpha(d) equals alpha(a)-alpha(b), where alpha(z)=det(z,dz)/2. This follows from cancellation det(Jw,dw)+det(w,Jdw)=0. Thus for smooth anchored boundary paths the integrated difference depends only on the lifted endpoints; periods cancel on closed configuration paths. A local replacement enclosing a disk K on which both completions are diffeomorphisms of the same orientation and with disjoint images transfers one unit of winding from C(K) to D(K) or vice versa. Their areas agree. For integer winding N the corresponding excess functional integral (N-1)_+ changes by minus area of C(K) with N>=2 plus area of D(K) with N>=1 when transfer is C to D. This proves a local improvement criterion, not a global path-replacement or minimization theorem. No area integral convergence for arbitrary continuous curves follows.

## 8. Formalization and open questions

The Lean file supplies algebraic Jacobian and area-form equality, integer index case splits and parity, radial and maximal-side inequalities, future chord clearance, Euclidean detour and logarithmic crossing budgets. Winding invariance, existence of an essential path, convex hull enlargement, intrinsic metric estimates and conformal transfer remain paper-level. Need to show a universal essential-path separator or eliminate both common-winding and unequal-index scenarios using further geometric/topological information. General Toeplitz conjecture remains open.
