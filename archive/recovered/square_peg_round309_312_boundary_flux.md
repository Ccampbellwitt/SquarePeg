# Square Peg investigation, Rounds 309–312

## Scope and independent verification
This note derives the boundary geometry of the full cyclic, type-I configuration space; states the correct mod-2 flux equation; and gives an elementary quantitative signed-distance/winding certificate for an explicit C^0-neighborhood of the ellipse. It does NOT solve the unrestricted Square Peg Conjecture. Published background: Cantarella–Denne–McCleary (configuration spaces, odd type-I parity for generic smooth curves), Hugelmeyer (2023, square-envelope theorem and the odd bad wrapping number under a hypothetical square-free Jordan curve).

## 1. Cyclic parameter-gap configuration space
Identify S^1 with R/Z. An ordered cyclic four-tuple has parameters t0<t1<t2<t3<t0+1 and positive gaps
 g0=t1-t0, g1=t2-t1, g2=t3-t2, g3=1+t0-t3, sum g_i=1.
The space before cyclic relabeling is S^1 x int(Delta^3). A generator of Z4 sends (t0;g0,g1,g2,g3) to (t0+g0;g1,g2,g3,g0). Its quotient counts cyclically relabeled type-I configurations once. A square is a zero of the four-real-dimensional residual map
 R1=z2-z1-i(z1-z0),  R2=z3-z0-i(z1-z0), z_j=gamma(t_j).

### Total-collapse-only lemma
If a sequence of exact inscribed squares has any g_j -> 0, the corresponding geometric edge length tends to zero by uniform continuity of gamma. Since all sides equal, every vertex pair tends to distance zero. Injectivity and compactness of S^1 imply that all four parameters tend to one parameter point modulo one, along a subsequence. After a cyclic relabeling, (g0,g1,g2,g3) tends to (0,0,0,1). Thus the closure of exact-square zeros can meet only the four vertex strata of the simplex, not the relative interiors of higher-dimensional faces. This is not a proof that parity contribution there is even.

### Quantitative version under approximation
Let gamma_n converge uniformly to gamma, with e_n = ||gamma_n-gamma||_infinity, and let s_n be an exact square side of gamma_n. Define m_gamma(eta)= min{|gamma(t)-gamma(u)|: dist_S1(t,u)>=eta}>0. If sqrt(2) s_n+2e_n < m_gamma(eta), every pair of square parameters has circle separation < eta. In particular for eta<1/4, the parameters fit in a circle arc of length <2 eta, and after cyclic relabeling g0+g1+g2<2eta and g3>1-2eta. This pins down the unique possible escape stratum but does not control the normalized blow-up shape.

## 2. Correct parity transport across a positive scale cutoff
Let H(lambda,t) be a generic smooth isotopy of Jordan curves. Let Z denote the one-dimensional transverse solution locus in the cyclic quotient, with side length s. For a regular positive cutoff epsilon, restrict to s>=epsilon. Compactness holds away from the total diagonal, so Z_epsilon is a compact one-manifold, with boundary from lambda=0, lambda=1, and s=epsilon. Consequently
 N_epsilon(0) + N_epsilon(1) + F_epsilon == 0 (mod 2),
where N counts type-I squares of side >=epsilon and F counts intersections with s=epsilon during the isotopy. There is no general reason for F_epsilon to be even. In a hypothetical square-free Jordan limit all odd parity can, as far as this identity alone is concerned, flow into s=0.

## 3. A useful alternative obstruction via Hugelmeyer's two-point map
Let C be a positively oriented Jordan curve, with a continuous signed defining function f (negative interior, positive exterior). For distinct a,b on C define
 c=a+J(b-a), d=b+J(b-a), g(a,b)=(f(c),f(d)).
For a fixed positive parameter separation delta in (0,1), define L_delta(t)=g(gamma(t),gamma(t+delta)). If L_delta has a zero, the curve has a square. If it has no zero, the winding of the loop L_delta about the origin is defined. Hugelmeyer's odd bad-wrapping theorem implies: if the curve had no inscribed square, this winding must be odd for every delta. Therefore:

 **Half-plane certificate**: if for some delta one coordinate of L_delta has one strict sign throughout t (e.g. f(c(t))<0 for every t), the curve contains an inscribed square. The image loop lies in a simply connected half-plane avoiding zero, so its winding is zero, contradicting odd bad wrapping in the square-free case.

This is a specialization of a published wrapping argument, not an independent universal result.

## 4. Fully exact C^0 certificate around an ellipse
Let E(t)=(2 cos t,sin t), t mod 2pi, and take delta=arctan(3/4), so cos delta=4/5, sin delta=3/5. Define a=E(t), b=E(t+delta), c=a+J(b-a), d=b+J(b-a). If v=(cos t,sin t)^T, the normalized coordinates are
 (c_x/2,c_y)^T = T_c v,  T_c = [[7/10,1/10],[-2/5,-1/5]],
 (d_x/2,d_y)^T = T_d v,  T_d = [[1/2,-1/2],[1/5,-2/5]].
Both Frobenius norms squared are exactly 7/10. Thus
 f_E(c), f_E(d) <= -3/10, where f_E(x,y)=x^2/4+y^2-1.
All c(t),d(t) lie strictly inside E. On the closed ellipse interior the gradient |grad f_E|<=sqrt(5)<9/4, so their Euclidean distance to the ellipse boundary is at least (3/10)/(9/4)=2/15.

Now take ANY positively oriented Jordan parametrization gamma_tilde with ||gamma_tilde - E||_infinity < epsilon=1/32. Completion corners change by at most (1+sqrt(2))epsilon, and every point of the moving boundary changes by at most epsilon. Since
 (2+sqrt(2))/32 < 7/64 < 2/15,
the straight homotopy between original and perturbed boundary, together with each test corner, never produces an intersection. The winding number of each boundary about its corresponding test corner stays +1: both completed corners remain in the perturbed interior for every t. Thus the two-point map along the fixed delta-loop is in the negative quadrant, winding zero. By the half-plane certificate, gamma_tilde contains an inscribed square.

### Theorem (explicit rough perturbation neighborhood)
 Every Jordan parametrization gamma_tilde satisfying ||gamma_tilde(t)-(2cos t,sin t)||_infinity < 1/32 has an inscribed square. No smoothness, finite length, or finite p-variation assumption on gamma_tilde is used. This is a specific quantitative corollary of Hugelmeyer's odd wrapping theorem, not a claim of an unpublished universal Square Peg theorem.

A concrete continuous radial perturbation is gamma_tilde(t)=[1+0.01*w(t)]E(t) with w(t)=sum_{n>=1}2^{-n}sin(3^n t). Since |w|<=1, the displacement from E is at most 0.02<1/32; the boundary is a Jordan curve because it meets each ray exactly once with positive radius.

## 5. Remaining obstacle
The full cyclic compactification shows only that any parity leakage must cross the total-collapse stratum. The correct mod-2 boundary formula includes an unconstrained flux term F_epsilon. The half-plane certificate works when a specific off-diagonal loop has degree zero; arbitrary Jordan curves can have complicated near-diagonal two-point winding and no uniform geometric control. A universal proof would need an additional reason why the odd zero-scale flux required by a hypothetical counterexample cannot occur. That assertion is not established here and is exactly the hard open step.