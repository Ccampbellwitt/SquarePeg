# Nonlinear paired coils: amplified connector lattice crossings

## 1. Paper theorem

Normalize the inner radius to 1 and the outer radius to 2. Let f be a C¹ real function on an open interval containing [1-eta,4], with f'>0 there, where eta>0 is small. Put C=f(1) and choose N positive integer, tau=(f(4)-f(1))/(2pi N). Consider the two tracks with squared radii
 s_in(alpha)=f^(-1)(C-tau alpha), -2pi N<=alpha<=0,
 s_out(alpha)=f^(-1)(C-pi tau-tau alpha), -2pi N-pi<=alpha<=0.
Their points are sqrt(s(alpha))*exp(i alpha). For sufficiently large N these are defined; they are individually embedded and disjoint by the same half-turn parity argument as the affine tracks. Join the inner endpoints by the positive-real radial interval [sqrt(s_-),1], where s_-=f^(-1)(C-pi tau). The theorem below does not require f to be affine.

Assume f'(122/64)>f'(1). Then for every sufficiently large N the union of these tracks and connector contains an exact square of normalized side tending to sqrt(5)/8 as N->infinity. In physical units with outer radius R, its side is asymptotic to sqrt(5)R/16. A strictly convex increasing C¹ function with positive derivative satisfies the slope condition. This is a paper-level model theorem, not a general result for arbitrary winding regions.

## 2. Exact lattice membership

On a local continuous argument branch set F_tau(z)=f(|z|²)+tau arg z. For a point with squared radius in (1,4), F_tau(z) in C+pi tau Z is equivalent to membership in one of the actual two finite tracks. If the lattice index is even, use alpha=(C-f(|z|²))/tau; if odd, use alpha=(C-pi tau-f(|z|²))/tau. These are congruent to the chosen argument modulo 2pi and lie strictly in the respective allowed angle intervals. Conversely direct substitution gives the lattice condition for each track. This preserves exact membership even though f is nonlinear.

## 3. Adjacent constraints on the entire radial connector

Use P=X>0, Q=X+v, S=X+i*v, Rv=X+(1+i)*v where v=u+iw. At reference (X,u,w)=(1,1/4,-1/8), the three nonconnector squared radii are q0=101/64, s0=85/64, r0=122/64, all strictly between 1 and 4. Choose continuous principal arguments near these three points. The Jacobian of (F_0(Q),F_0(S)) in (u,w) at the reference equals
 f'(q0)*f'(s0)*4X*(w-X-u),
 which is nonzero. The parameter-dependent C¹ implicit function theorem gives a C¹ selection of v=v(X,A,B,tau) near the reference for targets F_tau(Q)=A,F_tau(S)=B.

For each tau round f(q0),f(s0) to nearest lattice values A_tau,B_tau in C+pi tau Z. They converge to their reference targets with O(tau) errors. For X in the entire connector [sqrt(s_-),1], we have X=1+O(tau) by positivity and continuity of f'(1). Thus the continuous selection v(X,A_tau,B_tau,tau) exists throughout that interval for small tau, stays O(tau) from the reference, and has uniformly bounded derivative in X. In particular the changes of the three local arguments between the two endpoints are O(tau), using the smoothness of argument on a compact neighborhood avoiding zero.

## 4. The third constraint crosses more than one lattice cell

Let X_lo=sqrt(s_-), X_hi=1 and let H_tau(X)=F_tau(Rv) on the continuous selection just constructed. Define Delta as value at X_lo minus value at X_hi. The fixed adjacent lattice constraints imply
 Delta f(|Q|²)=-tau Delta arg Q=O(tau²),
 Delta f(|S|²)=-tau Delta arg S=O(tau²).
Since f' is bounded below by a positive number on the relevant compact neighborhoods, Delta |Q|²=O(tau²) and Delta |S|²=O(tau²).

The exact opposite squared-radius identity |Rv|²=|Q|²+|S|²-X² gives
 Delta |Rv|²=(1-s_-)+O(tau²).
Differentiability of f at 1 and f'(1)>0 give
 1-s_-=(pi tau)/f'(1)+o(tau).
Both endpoint opposite radii converge to r0. The mean value theorem with continuous derivative gives
 Delta H_tau = f'(r0)*(1-s_-)+o(tau)
             = pi tau * f'(r0)/f'(1)+o(tau).
The argument contribution is O(tau²) as above. Put rho=f'(r0)/f'(1)>1. The endpoint interval for H_tau therefore has length strictly greater than pi tau, with an excess asymptotic to (rho-1)pi tau. There exists a lattice value K_tau in C+pi tau Z strictly between the endpoint values. In fact rounding their midpoint to the nearest lattice value leaves distance at least (Delta H_tau-pi tau)/2 from both endpoints. By the intermediate value theorem there is X in the interior of the connector with H_tau(X)=K_tau. All three nonconnector vertices satisfy the exact lattice membership condition and remain in the open annulus (1,4). P is a genuine point of the connector. The resulting square is nondegenerate and its side tends to the reference value sqrt(5)/8.

## 5. Quantitative robustness on the lattice scale

This argument yields a three-dimensional strict-face certificate, not only a one-dimensional exact root. Use coordinates (X,A,B) in the inverse neighborhood, with X ranging over the connector and A,B varying in [A_tau-h*tau,A_tau+h*tau], [B_tau-h*tau,B_tau+h*tau] for a fixed small h>0. The first two output residuals from their central lattice targets equal A-A_tau and B-B_tau, so have margin h*tau on their own faces. The third residual from K_tau has opposite signs at the X endpoint faces, with central margin asymptotic to at least (rho-1)pi tau/2.

The derivative of the third output in A,B is uniformly bounded on the inverse neighborhood, by the C¹ parameter selection and f,argument regularity. Hence the third endpoint signs persist on the entire corresponding faces when h is chosen sufficiently small in terms of rho and that bound. This gives a margin c*tau, c>0 independent of N. Consequently any continuous perturbations of the three local membership fields by o(tau), uniformly on this fixed reference neighborhood, preserve the strict face signs for large N. Poincare-Miranda then supplies an exact common lattice hit for the perturbed fields. The geometric conclusion requires that the perturbed field's lattice condition still characterize actual track membership in the relevant annulus; numerical closeness alone does not imply this. The anchor connector may also be parameterized continuously within this same radial interval. No assertion is made for arbitrary perturbed connectors or errors only o(1) at the region scale.

## 6. Scope and verification

For this explicit nonlinear family the relative side bound survives increasing turn count. For f(s)=s the slope ratio equals one, so this amplification proof does not apply; the separate angular defect argument of PR102 covers the affine case. For slope ratios below one, the endpoint interval can be shorter than a lattice cell, so the proof cannot force a hit without additional information. The result allows nonlinear radial distortion of fixed size, not just a small perturbation of the affine law.

Supporting Lean additions in GeometricContact.lean verify scalar amplified interval and midpoint margins, the radius increment identity, and the positive slope ratio. The implicit map, calculus, finite-track membership, degree and geometric statements remain paper-level and need independent review. Neither general paired winding arcs nor the arbitrary Jordan-curve conjecture have been resolved. No literature priority or full formalization is claimed.
