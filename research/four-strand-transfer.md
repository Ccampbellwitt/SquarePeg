# Four-strand obstruction and a robust square transfer certificate

## 1. Thin corridors do not guarantee one vertex on each turn

For a square P,Q,R,S in geometric cyclic order and any polar center z, opposite squared radii balance:
 |P-z|²+|R-z|²=|Q-z|²+|S-z|².
Indeed, let C be the common diagonal midpoint. Opposite squared radius sums equal 2|C-z|² plus half the corresponding squared diagonal length; these lengths agree.

Fix arbitrarily small delta>0. Take four complete spiral traversals about z with squared radii lying within delta/16 of 1, 1+delta, 1+2delta, 1+4delta, respectively. For instance on each traversal let the squared radius increase affinely from its band's center minus delta/16 to its center plus delta/16 as the angle runs from 0 to 2pi. The four arcs are embedded, disjoint, and can be joined in increasing radial order along the initial ray by straight radial segments to form a single embedded arc. The radial bands are disjoint, so connectors do not meet any earlier arc except at their intended endpoints. The entire collection is confined to an annulus of width tending to zero with delta.

For each of the three opposite-pair partitions, the corresponding sums of band centers differ by at least delta; the actual squared radii introduce error at most 4(delta/16)=delta/4. Thus no square can have exactly one vertex on each of the four traversals, in any vertex order. This example does not rule out squares using multiple vertices of one traversal, using connectors, or otherwise lying on the entire arc. It refutes only the inference from thin ordered corridors to a one-per-strand square.

## 2. A robust four-crosscut certificate

Fix a nondegenerate reference square (p0,p1,p2,p3) in counterclockwise geometric order. Write J for counterclockwise quarter turn. On four arbitrary planar points define the *linear oriented square detector*
 T(P,Q,R,S)=(S-P-J(Q-P), R-Q-J(Q-P)).
It is a linear map from R^8 to R^4, and its zeros are counterclockwise squares or total collisions.

Choose a unit direction v_i at each reference corner and let L:R^4->R^4 be T applied to the ordered four displacement vectors t_i v_i. Assume L is invertible. Write C=||L^{-1}||_{infinity->infinity}, the largest absolute row sum in fixed Euclidean coordinates.

Suppose four continuous subarcs gamma_i:[-1,1]->R² satisfy
 gamma_i(t)=p_i+lambda_i(t)v_i+e_i(t),
 |lambda_i(t)|<=h, lambda_i(-1)=-h, lambda_i(1)=h, ||e_i(t)||_2<=eps,
where h>0 and 4C eps<h. Assume the four neighborhoods of radius h+eps around the reference corners are pairwise disjoint (for example the reference side exceeds 2(h+eps)). It is not necessary for the longitudinal parameter functions to be monotone or the arcs to be differentiable. Geometrically it suffices that the arcs cross opposite longitudinal ends of their respective thin rectangles while staying inside them.

On [-1,1]^4 put
 H(t)=L^{-1} T(gamma_0(t0),gamma_1(t1),gamma_2(t2),gamma_3(t3)).
Since the reference square is a zero and T is linear,
 H(t)=(lambda_0(t0),...,lambda_3(t3))+L^{-1} T(e_0(t0),...,e_3(t3)).
Each component of T(e) is a sum/difference of four scalar coordinates of the errors, so has absolute value at most 4eps. Consequently the error in every component of H is <=4C eps<h. On the face t_i=-1 the ith component is negative, and on t_i=1 it is positive. Poincare–Miranda gives a zero in the interior. Equivalently, H is boundary-zero-free homotopic to h*t through straight interpolation (the corresponding face signs persist), so its mod-2 degree is one. Invertibility of L gives a zero of T. The disjoint neighborhoods prevent collision, hence give an exact square with one vertex on each arc.

In the explicit model where v0,v1,v2 are horizontal and v3 vertical, L maps (p,q,r,s) to (-p,s-q+p,r-q,p-q). Its inverse sends (a,b,c,d) to (-a,-a-d,c-a-d,b-d), with row-sum norm 3. Thus eps<h/12 suffices in this example. This illustrates the certificate, not a claim that winding corridors possess these directions.

## 3. Transfer and remaining obligation

If four crosscuts satisfying this certificate belong to a real traversal or to neighboring real strands, the resulting square uses no artificial closing segment. If such crosscuts are found on uniformly converging approximants with disjoint corner neighborhoods separated by a fixed positive distance independent of approximation index, compactness of parameter tuples gives a nondegenerate limiting square. Alternatively a certificate directly on the original curve needs no limiting argument.

The crucial additional inputs are a genuinely transverse reference square (invertibility of L) and four two-sided crossings of sufficiently thin rectangles, not merely small radial spread on four rays. The preceding counterexample shows that thin corridors cannot imply this certificate for one vertex on each of an arbitrary group of four turns. In particular reference squares on a circle with tangent directions are not generically transverse: rotating the inscribed square supplies a nonzero kernel vector of L. The remaining research task is to derive appropriate crossing boxes, or a different nonlinear degree argument, from the actual winding-concentration hypothesis. Even a certificate at shrinking scales of approximants alone does not settle noncollapse.

The Lean additions to ConfigurationDefects.lean prove radial balance, the separated-band obstruction, scalar face and residual estimates, and the explicit example inverse and bound. The Poincare–Miranda theorem, full vector certificate, construction of embedded spiral arcs, and any geometric application are paper-level only. No general Square Peg theorem is claimed.
