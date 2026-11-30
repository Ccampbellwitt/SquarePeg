# An annular square degree certificate with rotational degeneracy

## Paper theorem

Let Gamma be a Jordan curve enclosing z in its bounded complementary component, and suppose every point p of Gamma satisfies
  (31/32)R <= |p-z| <= (33/32)R,
where R>0. Then Gamma contains an exact square of diameter at least (7/4)R.

This is a quantitative sufficient condition, not a novelty claim for the existence theorem for any particular curve class. It is a paper-level proof using Brouwer degree; the degree theory and geometric theorem are not Lean formalized.

## 1. Replace a radial graph by signed distance

Translate and rescale so z=0 and R=1. Let f be signed distance to Gamma, positive in the unbounded component, negative in the bounded component, zero on Gamma. It is continuous and
  |f(p)-(|p|-1)| <= 1/32.
To see this, let delta=1/32. The open disk of radius 1-delta is in the bounded component, and every point outside the disk of radius 1+delta is in the unbounded component, by connectedness and the annulus constraint. For an exterior point p with radius r, its ray toward the origin meets Gamma at radius r' between 1-delta and r, so f(p)<=r-(1-delta). If r>=1+delta then f(p)>=r-(1+delta) by the reverse triangle inequality; if r<1+delta the latter inequality follows from f(p)>=0. For an interior point, use a boundary hit outward along the ray, at radius r' between r and 1+delta, giving f(p)>=r-(1+delta). If r<=1-delta then -f(p)>=1-delta-r by reverse triangle inequality, and if r>1-delta the desired upper bound follows from f(p)<=0. At the origin choose any ray. Boundary points satisfy the same estimate directly. This proof does not assume that the curve is a graph or that a ray has a unique intersection.

In fact the following degree argument applies to any continuous f on the plane with this error estimate; the zero set need not be Jordan.

## 2. Three adjustable square parameters, one angular residual

Let u_j(theta)=(cos(theta+j*pi/2),sin(theta+j*pi/2)), j=0,1,2,3. Put h=1/8 and let (s,x,y) range over the cube B=[-h,h]^3. For fixed theta define
  C=x*u_0+y*u_1, t=1+s, P_j=C+t*u_j,
  F_j=f(P_j).
These P_j form a genuine square for every allowed parameter, with diameter 2t>=7/4.

At each j the radial projection p_j=t+C dot u_j is >=1-2h=3/4 and the perpendicular component q_j has absolute value <=h. Writing r_j=|P_j|, we have
  0 <= r_j-p_j = q_j²/(r_j+p_j) <= h²/(2(1-2h))=1/96.
Consequently F_j differs from s+C dot u_j by at most 1/32+1/96=1/24.

Define
  G=( (F_0+F_1+F_2+F_3)/4, (F_0-F_2)/2, (F_1-F_3)/2 ),
  H=(F_0-F_1+F_2-F_3)/4.
Then |G-(s,x,y)|_infinity<=1/24<h. The simultaneous zero set of G and H is exactly the zero set of all four F_j, by invertibility of the four-harmonic linear change of variables. For every theta, G has mod-2 Brouwer degree one at zero on int(B): the straight-line homotopy with the identity is boundary-zero-free, since on a cube face the corresponding coordinate has its fixed nonzero sign.

## 3. Quarter-turn swap and contradiction

Suppose no parameters yield F_0=F_1=F_2=F_3=0. On the compact zero set of G in B x [0,pi/2], H is then nonzero. For each theta define d_+(theta) and d_-(theta) to be the mod-2 degrees of G at zero on the open subsets of int(B) where H>0 and H<0, respectively. These degrees are well-defined by excision: the G zeros stay in the interior and the positive and negative parts are compact and disjoint. Empty sets of zeros have degree zero. Additivity gives d_+(theta)+d_-(theta)=1 mod 2.

Each partial degree is locally constant in theta. Here is the justification for the varying domains: at a fixed theta0 choose disjoint relatively compact open neighborhoods of its positive and negative G-zero sets, with closures in the corresponding strict-sign regions and with no G zero on their boundaries. For nearby theta, by continuity H retains its respective sign on the closures and by compactness every G zero is in the union of the neighborhoods (otherwise a sequence of outside zeros would limit to an outside zero at theta0). The fixed-neighborhood homotopy property of degree then proves local constancy; an absent sign set remains absent by the same compactness argument. Therefore the partial degrees are constant on [0,pi/2].

Now advance theta by pi/2 and change parameters by T(s,x,y)=(s,y,-x). This leaves the physical center C and t unchanged and cyclically shifts the four P_j. Accordingly G transforms by T on the target, while H changes sign. T maps the cube to itself and is invertible, so change of variables for mod-2 degree gives d_+(pi/2)=d_-(0). Constancy implies d_+(0)=d_-(0), contradicting their sum being one mod 2. Hence some parameter yields all F_j=0. The resulting square has diameter >=7/4. Restoring scale proves the theorem.

This argument handles the circular rotational degeneracy without requiring a unique solution of G, a differentiable boundary, or a transverse linearization in all four parameters.

## 4. Relation to complete turns and the actual remaining obstruction

A complete angular traversal from the winding-crosscut construction can be closed by a radial segment into a Jordan loop enclosing z. If the entire traversal stays within the specified relative annulus, its closure does also and the theorem forces a large square on that closed loop. But a square vertex may be on its artificial segment. The degree proof above does not exclude that possibility; in particular a square could be forced to meet the cut angle. Also a thin corridor between traversals controls radial spread across strands on most rays, not proximity to a single circular radius across all angles. Therefore the hypotheses are not obtained from high winding alone.

For direct use on the original Jordan curve one needs a genuine closed separating zero set or a different boundary transport law allowing the use of open traversals. For approximants at shrinking scale, the lower bound is relative to R and does not prevent absolute collapse as R tends to zero. It does prevent collapse in an annular family with fixed positive R; uniform convergence of Jordan approximants then gives a nondegenerate square on the limit if the same annular bound and enclosure apply.

The Lean additions certify the scalar norm linearization error, cyclic harmonic transformation, harmonic error estimate and zero-detection identities. The signed-distance estimate, the degree and compactness argument, and the application to curves are paper-level. No general conjecture solution is claimed.
