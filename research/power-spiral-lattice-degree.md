# A scale-shape lattice degree argument for infinite spirals

## Theorem (paper-level)

Let p>0 and let psi:(0,s0] -> R be continuous strictly decreasing, tending to +infinity at zero. Assume for every compact interval of positive z,
  psi(e*z)/psi(e) -> z^(-p)
uniformly as e->0. Then the open spiral with squared radius s and lifted angle psi(s) contains exact nondegenerate squares at arbitrarily small positive scales. In particular psi(s)=s^(-p) gives the spiral r²(theta)=theta^(-1/p), theta>=1. For p>=1 its swept area (1/2) integral_1^infinity theta^(-1/p) dtheta diverges.

This is an independent sufficient-condition proof; priority relative to the literature is not asserted. It concerns actual points of a single open spiral, not approximating finite arcs or an artificial closing chord.

## 1. Three independent squared-radius variables

For u²+v²<1 close to the origin put
 q²=(1+sqrt(1-u²-v²))/2, q>0,
 C=(u/(2q),v/(2q)).
The four vertices W_j=C+q*i^j (complex notation) constitute a counterclockwise square. Since |C|²+q²=1, their squared radii are
 s0=1+u, s1=1+v, s2=1-u, s3=1-v.
Use a neighborhood of a base point with small u>0,v=0, so every s_j>0 and each W_j stays nonzero. Each argument beta_j of W_j can be chosen continuously on a sufficiently small neighborhood (or explicitly near the corresponding quadrant). Denote the three relative angular differences by b=(beta_1-beta_0,beta_2-beta_0,beta_3-beta_0).

Scale by sqrt(e*tau^(-1/p)) for a positive variable tau near 1. A single common rotation puts all four vertices on the spiral if and only if, for j=1,2,3,
 psi(e*tau^(-1/p)*s_j)-psi(e*tau^(-1/p)*s_0) -(beta_j-beta_0) belongs to 2*pi*Z.
Indeed choose the rotation angle psi(e*tau^(-1/p)*s_0)-beta_0, modulo 2pi, and the three congruences then ensure membership of the other three vertices at their actual spiral parameters. All radii are in the domain for sufficiently small e.

## 2. Leading angular-difference map has full rank

Write D(tau,u,v)=tau*(s_1^(-p)-s_0^(-p),s_2^(-p)-s_0^(-p),s_3^(-p)-s_0^(-p)). The invertible linear transformation of these three differences (d1,d2,d3) to (d2/2,(d3-d1)/2,(d2-d1-d3)/2) rewrites D as
 tau*(A(u), A(v), B(u)-B(v)),
where A(w)=((1-w)^(-p)-(1+w)^(-p))/2 and B(w)=((1-w)^(-p)+(1+w)^(-p))/2.
At (tau,u,v)=(1,u,0), since A(0)=0, A'(0)=p, B(0)=1, B'(0)=0, the determinant in column order (tau,u,v) is
 -p*[A(u)*B'(u)-A'(u)*(B(u)-1)].
The functions are smooth near zero. Taylor expansion with derivative remainder gives
 A(u)=p*u+O(u³), A'(u)=p+O(u²),
 B(u)-1=p*(p+1)*u²/2+O(u⁴), B'(u)=p*(p+1)*u+O(u³).
Therefore the bracket is p²*(p+1)*u²/2+O(u⁴), positive for sufficiently small u>0. The determinant is nonzero. The inverse function theorem supplies an open neighborhood of the base parameter where D is a diffeomorphism onto an open subset of R³. In the explicit reciprocal case p=1 the identity B(u)-1=u*A(u) gives the bracket exactly A(u)².

## 3. Robust lattice target

Let y0 be the D-image of the base parameter and choose a closed Euclidean ball K=closedBall(y0,h) of radius h>0 contained in the diffeomorphic image. Let V=D^{-1}(K) within this neighborhood, a compact set of admissible parameters. Denote T_e=psi(e)>0 for small e, tending to infinity. Define H_e on V to be the three relative angular differences in Section 1, divided by T_e. The assumed locally uniform scaling law gives H_e -> D uniformly on V; the bounded argument differences b/T_e vanish uniformly. Consequently H_e composed with D^{-1} converges uniformly to the identity on K.

Choose a target k_e in (2pi/T_e)*Z³ by rounding each coordinate of y0 to the nearest lattice point. Its Euclidean distance from y0 is at most sqrt(3)*pi/T_e, hence <h/4 for small e. Also ||H_e(D^{-1}(y))-y||<h/4 uniformly on K. The continuous map
 y -> k_e + y - H_e(D^{-1}(y))
maps K into itself: its distance from y0 is <h/2. Brouwer's fixed point theorem supplies y with H_e(D^{-1}(y))=k_e. By Section 1 this gives an exact inscribed square on the spiral. Its diameter is 2q*sqrt(e*tau^(-1/p)), strictly positive and bounded above and below by positive constant multiples of sqrt(e) on V. Thus for every sufficiently small e there is such a square, and their sizes tend to zero with e.

No derivative regularity of psi beyond the stated uniform scaling limit was needed. For exact power laws the uniform convergence is immediate; for more general profiles this condition is the usual locally uniform regular variation property, here used as an explicit hypothesis rather than invoking a regular variation theorem.

## 4. What it does and does not establish

This resolves the constant-sign harmonic difficulty for these infinite spiral profiles by letting the four vertices use different revolutions and choosing a nonzero full-rank scale-shape point rather than a centered square. The affine squared-radius obstruction of the previous research remains valid for finite affine branches: their inverse angular law is affine and has no such full-rank homogeneous limit.

The present argument needs a non-affine locally uniform rescaled inverse-radius law of power type. Arbitrary divergent-area spirals need not satisfy that assumption (including profiles with slowly varying or wildly changing inverse angles). A high-winding Jordan approximation also need not yield a radial graph, or an infinite coherent spiral in the original curve. No implication from general winding concentration, and no general Jordan square theorem, has been established. Unlike an approximant-only construction, for a single fixed spiral the exact squares occur on the original arc at positive scales, so any Jordan curve containing such an arc contains a square.

The Lean additions in ArcDistortion.lean certify the linear harmonic change of variables, model squared-radius identities, reciprocal harmonic ratio and associated Wronskian identity. Taylor asymptotics, the inverse function theorem and the Brouwer lattice argument are paper-level, not Lean-certified.
