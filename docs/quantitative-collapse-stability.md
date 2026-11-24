# Quantitative collapse obstructions and polygonal stability

Status: research derivations, not a proof of the general conjecture. The companion Lean module contains only elementary algebraic lemmas; CI verification is pending.

## Geometry
For a square of side s and unit normal (a,b), projections of its sides A,B satisfy A²+B²=s². The projection width is |A|+|B|, between s and sqrt(2)s. Any strip containing the square has half-width at least s/2. Thus the unilateral beta number in the ball of radius 2s centered at a vertex is at least 1/4.

## Parameter separation
For an injective continuous parametrization gamma of the circle, compactness gives m(delta)=min{|gamma(t)-gamma(u)|: dist(t,u)>=delta}>0 for admissible positive delta. Uniform approximants of error epsilon with a square having two parameters separated by delta have side at least (m(delta)-2epsilon)/sqrt(2). Cyclic ordering alone does not ensure separation.

## Diagonal constraints and normalized shapes
Let M=p+r-q-z, E=|p-r|²-|q-z|², P=(p-r)·(q-z). Their simultaneous zeros are squares or total collapse: equal perpendicular diagonals with common midpoint. Cyclic relabeling negates all three constraints. Partial collision is impossible at a nondegenerate zero.
Normalize by diameter d>0, dividing M by d and E,P by d². At an adjacent collision p=q=0, r=a,z=b in diameter-one coordinates, |a|²+|b|²=|M|²+2P. Either |M|=1 or 1<=R²+2R for R=max(|M|,|E|,|P|), giving R>=sqrt(2)-1. At opposite collision, the other diagonal has length <=sqrt(R), and the distances from the repeated vertex to its endpoints are <=(R+sqrt(R))/2, hence R>=1.
The translated diameter-one shape space is compact. Residual tending to zero implies distance to exact square shapes tends to zero. This does not bound physical size.
A Jordan curve with disjoint shrinking square-shaped excursions accumulating at a point demonstrates that the blown-up diagonal can contain square shapes. Universal boundary exclusion is false. Symmetry alone has not supplied a global invariant. Ordinary degree on the entire parameter torus does not resolve the diagonal.

## Approximation transfer
Uniform parametrization error epsilon transfers base-relative coordinates of an approximating square of diameter d with error <=2epsilon/d after normalization. If epsilon/d tends to zero, the limit curve has asymptotically square-shaped configurations, not necessarily an exact square.
For fixed reference scale d bounding original configuration diameters, perturbation bounds for M/d,E/d²,P/d² are respectively 4rho, 8rho+8rho², 4rho+4rho², where rho=epsilon/d.
Strict opposite-face signs on a product of four disjoint parameter intervals give a zero by Poincare–Miranda. A uniform perturbation smaller than the face margin preserves this certificate. For transformed constraints include the transformation operator norm.

## Polygonal linear certificate
Let J(x,y)=(-y,x). Define G=(p2-p1-J(p1-p0), p3-p0-J(p1-p0)). Its zeros are counterclockwise squares or total collapse. For four affine edges p_i=a_i+t_i v_i, G=At+b with block columns
    (Jv0,(J-I)v0), (-(I+J)v1,-Jv1), (v2,0), (0,v3).
If A is invertible and t*=-A^-1 b is interior, set m=min_i(t*_i,1-t*_i). A perturbation of each vertex by at most epsilon changes each vector block by <=(2+sqrt(2))epsilon, hence also the scalar infinity norm. With the induced infinity matrix norm, epsilon < m/((2+sqrt(2))*||A^-1||_infty) guarantees opposite-face signs for A^-1 G_perturbed. Poincare–Miranda gives a zero, nondegenerate for disjoint parameter intervals on an injective curve. Singular A does not imply absence of squares.
This is a conditional certificate, not a guarantee that arbitrary curves admit such a polygonal approximation.

## Remaining obligations
- Establish a global invariant that cannot escape entirely through total collapse, or a robust local certificate dominating approximation error.
- Analyze edge orientation determinants and quantitative conditioning.
- Formalize compactness, geometry, and topological transfer theorems beyond the algebraic lemmas.
- Do not claim a proof of the general Square Peg conjecture.
