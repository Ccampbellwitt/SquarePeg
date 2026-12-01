# Moving contact domains and weighted opposite-vertex winding

## 1. Scope and theorem

This paper-level extension of PR135 replaces a fixed rectangular spatial box by a possibly irregular moving open domain in the periodic parameter cylinder. It also permits a geometric index certificate computed only near the two-contact zero set, rather than requiring avoidance of the two marked boundary points throughout the entire square family. No universal extraction from arbitrary concentrating Jordan winding is asserted.

Use the oriented parameter manifold M=R² x (R/Z), with spatial coordinates x,y and positive time coordinate t. Let W be an open subset of M. Suppose a continuous family of nondegenerate Euclidean squares P,Q,O,S (in cyclic order) is defined on W, with P always on a Jordan curve Gamma. Let g=(g1,g2):W->R² be continuous, with g1=0 implying Q in Gamma and g2=0 implying S in Gamma. Assume the common zero set Z is compact in W. Denote by O the continuous opposite-vertex map.

For distinct p,q in Gamma, assume O(Z) avoids p,q. Choose any relatively compact open neighborhood V of Z with closure in W and with O avoiding p,q throughout its closure. Such a neighborhood exists by compactness and continuity. Define
 R(z)=((z-p)/|z-p|)*conj((z-q)/|z-q|)
and the continuous map
 T=(g,R composed with O): V -> R² x S¹.
Its preimage of (0,1) is compact in V. Define the integer obstruction
 I(p,q)=deg(T,V,(0,1)),
using the ordinary oriented-manifold degree with target orientation given by the spatial coordinates followed by positive circle angle.

If I(p,q)!=0, then the original unperturbed family contains an exact nondegenerate square. The obstruction is independent of the isolating neighborhood V, by excision. In particular it is defined without the rectangular face signs of PR135 and without a continuous selection of contact solutions. The degree in this theorem is the standard topological degree for maps between oriented manifolds of the same dimension with compact target preimage; it can be defined by local coordinate degrees and additivity. We use its usual excision, homotopy invariance, and signed regular-preimage properties.

The hypothesis O(Z) avoids p,q is not an extra difficulty in a contradiction argument: if O at a two-contact zero is p or q, all four vertices are already on Gamma. Avoidance on all of W is not required.

## 2. Why the obstruction vanishes in a square-free family

Suppose no square exists in W. Then O(Z) avoids the whole curve Gamma. Shrink V further so its compact closure has O image disjoint from Gamma. This is possible because the compact image of Z has positive distance from the closed curve. It does not change I by excision.

As in PR135, R has a continuous real lift B on the complement of Gamma: choose a path a on Gamma from q to p and lift the homotopy
 ((z-a(s))/|z-a(s)|)*conj((z-q)/|z-q|)
starting with real lift zero at s=0. Thus R(O)=exp(2*pi*i*B(O)) on V and its closure. Homotope T to the map (g,-1) by replacing the second coordinate by
 exp(2*pi*i*((1-s)*B(O)+s/2)), 0<=s<=1.
The first coordinate does not change. Since Z lies in the interior of V, no target preimage can escape across its boundary. The homotopy therefore preserves the degree at (0,1). The terminal map misses (0,1), so its degree is zero. Consequently I=0, proving the theorem by contradiction. This argument applies to any compact zero set, even one that is not locally connected.

## 3. Moving spatial degree and regularized zero loops

For each t in the time circle, put W_t={x:(x,t) in W}. The spatial Brouwer degree
 d(t)=deg(g(.,t),W_t,0)
is well defined with compact zeros; equivalently excise to any bounded spatial open set containing all the zeros in that slice and compactly contained in W_t. If a slice has no zeros its degree is zero. The integer d(t) is constant on the time circle. Indeed at each t0 a bounded isolating spatial open set with compact closure in W_t0 containing all slice zeros is available by compactness; its closure remains in W_t for nearby t. All slice zeros at nearby times remain in that set, since otherwise compactness of Z would give a limiting zero outside the isolator. Homotopy invariance and excision give local constancy. Write d for the common integer.

For a geometric interpretation of I, choose a sufficiently small smooth approximation of g on a neighborhood of the compact closure of V and then a sufficiently small regular value of that approximation. Subtract the regular value and call the resulting smooth map g_tilde. This construction is possible by smoothing continuous functions in charts with a partition of unity (or periodic mollification on a compact neighborhood in the lifted cylinder), and Sard's theorem. It can be made arbitrarily uniformly close to g on that compact neighborhood. Since g has no zeros on the compact boundary of V, its norm there has positive minimum. Choose the approximation error smaller than that minimum, so the straight homotopy of g to g_tilde remains nonzero there. In particular the regularized zero set stays compact in V. Furthermore for every chosen open neighborhood of Z inside V, the minimum of |g| on the compact complement of that neighborhood in closure V is positive; sufficiently small perturbation confines its zeros to that neighborhood.

By the regular value theorem the set g_tilde^(-1)(0) in V is a smooth compact one-dimensional manifold without boundary, hence a finite union of oriented circles L_j. Orient the zero manifold by the convention that two positive normal directions mapped by Dg_tilde to a positively oriented basis of R², followed by a positive tangent, give the orientation of M. We use these orientations for all winding indices; loops may project with either positive or negative time winding.

The total winding of the time projections equals d. To see this, choose a time regular for the projections of all these finitely many circles, by Sard's theorem in dimension one; it may also be a time not in their image if the projection degree vanishes. The signed sum of their transverse intersections with that time slice is the sum of the time-projection degrees. At each intersection the sign of the time projection is the sign of the spatial determinant of Dg_tilde. This follows by taking spatial coordinate vectors as normal preimages and comparing orientations; invertibility of that spatial derivative is equivalent to transversality with the time slice. Hence the signed sum equals the slice Brouwer degree of g_tilde on V_t, which equals that of g on V_t by the zero-free homotopy boundary. The latter is d by excision. Thus
 sum_j wind_t(L_j)=d.                                       (2)

The degree I has the formula
 I(p,q)=sum_j [ind_(O composed with L_j)(p)-ind_(O composed with L_j)(q)].  (3)
Here O is still the original continuous opposite map, not a perturbation of the geometric square family. To justify (3), first homotope the g coordinate to g_tilde, preserving degree by the boundary gap. The map R(O) is continuous on a neighborhood of closure V. Smoothly approximate it there as an S¹-valued map: approximate its two real components and normalize, which is possible for a sufficiently small error. The shortest-arc homotopy to this approximation preserves the degree and the winding along each L_j. Choose a common circle value regular for the restrictions of the approximated map to all the L_j, by Sard, and compute the target degree at that value. The target may move from 1 to this value along a circle path without boundary preimages because g_tilde is nonzero on the boundary. At each regular target preimage the local degree of the full three-coordinate map is the sign of the circle derivative along the oriented zero manifold, by the normal-first orientation convention. Summing gives the sum of the circle degrees on the L_j. These are unchanged by the approximation, and for R(O) they are the index differences in (3) by the product rule for argument changes. This also proves independence of (3) from the chosen sufficiently small smooth regularization, since the left side is the original continuous degree.

In a square-free family the regularized loops can be confined to an arbitrarily small neighborhood of Z on which O avoids Gamma; then each loop individually has constant winding index about points of Gamma by connectedness. Thus (3) also gives a direct geometric interpretation of the zero obstruction proved in Section 2. The regularized zeros themselves need not have Q,S on Gamma. They are solely a means of computing a degree of the original contact system, not approximate squares claimed to be exact.

## 4. A reference loop only near the zero set

Suppose d!=0. Let O_*:R/Z->C minus {p,q} be a continuous reference loop. Assume there is a neighborhood V as above on which the map O is homotopic in the twice-punctured plane to the reference map (x,t)->O_*(t). The homotopy need not be defined on all of W and may vary with spatial parameters. Then
 I(p,q)=d*m,
 m=ind_(O_*)(p)-ind_(O_*)(q).
Indeed for every oriented regularized loop L_j contained in V, the opposite loop is homotopic to O_* composed with its time projection. Its index difference therefore equals m times the time-projection winding. Summing and using (2)-(3) proves the identity. Alternatively this product follows directly from the degree of the product map (g,R(O_*)).

Thus if d and m are both nonzero, an exact square occurs. It is enough to certify the reference homotopy on a small neighborhood of the original zero set. For instance if O on Z satisfies
 |O(x,t)-O_*(t)| < min(dist(p,O_* image),dist(q,O_* image)),
then compactness and continuity make the same strict bound hold on a sufficiently small neighborhood of Z; straight interpolation gives the homotopy there. If O_* is a simple loop separating p and q, its index difference is +1 or -1. This version of the certificate permits O to hit the two marked points at other, non-contact configurations, unlike the stronger full-box avoidance condition in PR135.

## 5. Direct inside/outside contact variant

Take g1 and g2 to be signed distances of Q and S to Gamma. One may choose a moving domain W by isolating a particular set of adjacent-contact configurations, as long as its joint zeros are compact within W and the square family never degenerates there. The degree d can then be computed on a single time slice by a signed regularized zero count or a boundary winding calculation of the spatial residual map; it need not arise from rectangular face signs.

For example, if one time slice contains a single isolated two-contact solution with nonzero local Brouwer degree, and its whole compact continuation is isolated inside W with no other zeros in that slice, then d is that local degree. The continuation may branch, merge, or fail to be a graph. The invariant I still applies. This is a sufficient setup, not a claim that arbitrary Jordan curves necessarily possess such an isolated compact nondegenerate family. In particular one must prove that zeros do not accumulate at a missing boundary of W or at collapsed squares.

The theorem does not require d!=0 when I is computed directly by (3): different oriented loops with canceling time windings can in principle have noncanceling opposite-index differences. Conversely d!=0 alone does not imply I!=0. This distinction is essential for the general extraction problem.

## 6. Remaining gap

This replaces a fixed rectangular continuation box by an isolating neighborhood of compact nondegenerate two-contact solutions, and replaces a uniform phase shift by a computable oriented index obstruction. It removes the need to construct a globally compatible exact-membership phase field. However, paired winding and alternating contacts do not yet establish the existence of an isolated compact moving contact zero set with nonzero I. In particular a sequence of approximate adjacent contacts approaching v=0 is not such a set; excluding that collapse remains an explicit hypothesis. Nor does an arbitrary winding loop for the opposite vertex at non-contact configurations imply a nonzero weighted degree on the actual contact set.

The next geometric target is a compact isolated continuation with nonzero signed two-contact degree and a separating reference opposite loop controlled only near its zeros, or a direct computation of (3) using the original connecting arcs. All square claims above are conditional and on the original unperturbed family.

Lean additions in ArcDistortion.lean verify finite integer index-difference sums, cancellation, reference factorization and the nonzero product obstruction. Oriented-manifold degree, regularization, transversality, and the geometric extraction are not formalized. The paper proof needs independent mathematical review. No solution of the general Square Peg Conjecture or literature-priority claim is made.
