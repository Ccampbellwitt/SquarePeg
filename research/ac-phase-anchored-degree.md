# Anchored degree for absolutely continuous phase profiles

## Paper theorem

Let s(theta)>0 be continuous on an infinite tail, tend to zero, and satisfy strict nesting s(theta+2pi)<s(theta). Let p>0 and suppose theta*s(theta)^p-a(theta)->0, where a is positive, 2pi-periodic, and g=log a is absolutely continuous on each compact interval. If a is not pi/4-periodic, then the actual spiral sqrt(s(theta))*exp(i theta) contains exact nondegenerate squares of diameter comparable to sqrt(e) for every sufficiently small e>0.

More generally, absolute continuity can be replaced by the existence of one t0 at which g is differentiable at all three angles t0,t0+pi/4,t0+pi/2, with the three derivatives not all equal. Continuity of g elsewhere suffices. No differentiability at the fourth vertex is needed.

## 1. Select three differentiability points

Put k=2p>0. By absolute continuity, g' exists almost everywhere and g is recovered by integrating g'. Almost every t is a simultaneous differentiability point at all three shifted phases. If the derivatives were equal at every such t, then g'(t+pi/4)=g'(t) almost everywhere. The absolutely continuous function g(t+pi/4)-g(t) would be constant, and summing this difference over eight shifts forces the constant to vanish by 2pi-periodicity. This contradicts the phase assumption. Thus choose t0 with derivatives b,c,d at t0,t0+pi/2,t0+pi/4 respectively not all equal.

Let v0=exp(i t0). Parameterize square vertices P, P+v, P+i*v, P+(1+i)*v. Write F(z)=g(arg z)-k log|z|, using local argument lifts; periodicity makes this independent of the lift. At the anchored configuration (P,v)=(0,v0), the three nonzero vertices have differentiable F values as functions of the four real parameters, by differentiability at their respective angular phases and the smooth local polar coordinates. No continuity of their derivatives is required. As computed in PR96, their derivative A:R^4->R^3 in rotated coordinates has rows
 [-k,b,-k,b;
  -c,-k,-k,c;
  (-k-d)/2,(-k+d)/2,-k,d].
The minors omitting the first and second columns cannot both vanish unless b=c=d, so A has rank three. Choose a real-linear right inverse R:R^3->R^4 and a nonzero kernel vector K=(U,V). Here U,V are complex displacements of P,v; U is nonzero because a kernel vector with U=0 would satisfy -k*q+b_j*t=0 at two distinct slopes, forcing both scale and rotation displacements to vanish.

## 2. A degree box without derivative continuity

For a fixed small rho>0 use parameters alpha in [1,2], z in [-h,h]^3, and define
 (P,v)=(0,v0)+rho*(alpha*K+R*z).
Denote the P-component of R*z by R_P*z. Choose h>0 sufficiently small that |R_P*z|<|U|/2 throughout the box, so P is nonzero. The other three vertices stay away from the origin and v stays away from zero for sufficiently small rho. Continuous argument lifts for all four vertices exist: the direction of P remains in a neighborhood of U/|U|, and the others remain near their respective nonzero anchored directions.

Let L_j be F evaluated at each vertex, j=0,1,2,3, and let L_* be the vector of three anchored nonzero log values. Differentiability at the single anchored parameter gives
 ((L_1,L_2,L_3)-L_*)/rho = A(alpha*K+R*z)+o(1) = z+o(1)
uniformly on the box as rho->0. Indeed the displacements have size bounded by a constant times rho; the definition of Frechet differentiability gives a uniform remainder divided by rho tending to zero. No derivative estimate on an entire neighborhood is used.

For the fourth log output, exactly
 L_0+k*log rho = F(alpha*U+R_P*z).
At z=0 this equals F(U)-k log alpha, by positive radial homogeneity. On alpha=1 and alpha=2 it has values differing by the positive gap k log 2. By continuity of F away from zero, choose h still smaller so that at these two faces the error relative to z=0 is less than k log 2/4 uniformly. With the target F(U)-k log 2/2, the two alpha faces have strict opposite signs. For this fixed h, choose rho sufficiently small that the uniform o(1) in the other three outputs has absolute value less than h/2. Their corresponding z faces also have strict opposite signs. Fix rho now. Thus the four original log phase values, after an invertible affine coordinate transformation (a constant shift in L_0 and normalization of the other three), have a robust degree box. There is no inverse function theorem at the near-origin configuration, and the proof does not assume differentiability of g at arg U.

## 3. Transfer to the exact lattice constraints

For the fixed compact square box all vertices stay away from zero and v is bounded above and away from zero. PR93's exact nested-turn interpolant T(r,phi) for squared radius r gives normalized exact membership values
 E_e,j=e^p*(T(e*|W_j|²,beta_j)-beta_j),
where beta_j are the continuous local arguments. By the uniform phase asymptotic these converge uniformly to exp(L_j), positive and bounded away from zero on the box. Thus their logarithms converge uniformly to L_j. Apply the same fixed affine output transform as in Section 2; the factor 1/rho is finite because rho was fixed before e tends to zero. Convert the face-sign target back to the original positive coordinates by undoing the affine transform and exponentiating. Round that vector in the original lattice (2pi e^p Z)^4; it remains positive for small e. Its transformed logarithm converges to the target. Consequently the exact membership residuals preserve every strict face sign for sufficiently small e. Poincare-Miranda produces an exact lattice hit. All four actual points sqrt(e)*W_j belong to the spiral, and the diameter is sqrt(2)*|v|*sqrt(e), comparable to sqrt(e) with positive constants. The square is on the original fixed arc.

## 4. Scope

This is a paper-level strengthening of PR96: absolute continuity and failure of eighth-periodicity guarantee the three needed differentiation points, while differentiability near the fourth vertex is eliminated by an independent radial degree coordinate. Positive Lipschitz profiles are included even without the small log-Lipschitz bound of PR97, provided they are not pi/4-periodic. Singular continuous phases may evade the derivative selection, and nonconstant eighth-periodic absolutely continuous phases remain outside this argument. No general nested spiral or arbitrary Jordan theorem follows without additional hypotheses.

The Lean additions verify elementary transverse and radial face sign inequalities. Selection of phases, the derivative rank and degree box, and exact geometric transfer are paper-level and require independent review. No full Lean proof or literature priority is claimed.
