# Nonlinear paired coils: finite lattice sweep removes the slope restriction

## Paper theorem

Let f be C¹ on an open interval containing [1-eta,4], eta>0, with f'>0 there. Set C=f(1), tau=(f(4)-C)/(2pi N) for integer N tending to infinity. Use exactly the paired tracks and radial connector of PR104: squared radius f^(-1)(C-tau alpha) for alpha in [-2pi N,0], and f^(-1)(C-pi tau-tau alpha) for alpha in [-2pi N-pi,0]; the connector on the positive ray joins sqrt(f^(-1)(C-pi tau)) to 1. Normalize by the physical inner radius R/2, so R is the physical outer radius.

For every such fixed f, for all sufficiently large N, this union contains exact nondegenerate squares whose diameters divided by R are bounded below by a positive constant depending on f. No convexity or slope-amplification condition is imposed. This is a paper-level theorem for these explicit finite paired coils, not a theorem for arbitrary winding arcs.

## 1. A small reference square

Use P=X, Q=X+v, S=X+i*v, W=X+(1+i)*v, v=u+iw. At X=1, the map v -> (|Q|²,|S|²) has derivative diag(2,-2) at v=0. It therefore realizes every pair q,s sufficiently near 1 with a unique small v. In particular for q,s>1 sufficiently close to 1, v is nonzero, the opposite squared radius r=q+s-1 lies in (1,4), and all three vertices are near 1 and avoid zero. The adjacent map remains invertible there.

First suppose f' is not constant on any right neighborhood of 1. Choose 1<q<r sufficiently close to 1 with f'(q)!=f'(r), and set s=1+r-q. These are realizable reference squared radii. By continuity and positivity of f'(1), the points can be taken so close to 1 that
 lambda=f'(r)/f'(q), rho=f'(r)/f'(1)
 satisfy 0<|lambda-1|<rho.
Fix these q,s,r and the corresponding nonzero v before sending tau to zero. The eventual diameter bound may depend on this choice.

## 2. Simultaneously solve adjacent lattice constraints

Write mesh=pi tau, F_tau(z)=f(|z|²)+tau arg z on local argument branches near the reference vertices. On the open annulus 1<|z|²<4, membership in C+mesh Z exactly characterizes union membership by the parity proof of PR104.

The C¹ parameter-dependent implicit function theorem solves F_tau(Q)=A and F_tau(S)=B continuously and differentiably for v=v(X,A,B,tau) near the chosen reference. The determinant is the adjacent squared-radius determinant multiplied by the two positive f' factors. Define H(X,A,B,tau)=F_tau(W) on this solution.

At tau=0, in the same local neighborhood the exact squared-radius identity gives
 H(X,A,B,0)=f(f^(-1)(A)+f^(-1)(B)-X²).
Thus H_A at the reference equals lambda. Also H_X at the reference is -2 f'(r). These derivatives are continuous in all parameters by the implicit function theorem. No f'' is required.

Round f(q),f(s) to lattice targets A0,B0 in C+mesh Z. For a fixed positive integer M to be chosen, let A_m=A0+m*mesh for m=0,...,M, and keep B=B0. All parameters approach the reference uniformly over this finite block as tau tends to zero. Let X_lo=sqrt(f^(-1)(C-mesh)), X_hi=1. The implicit selection exists throughout these connector intervals.

## 3. The finite lattice sweep

Define translated endpoint values
 a_m=H(X_hi,A_m,B0,tau)-m*mesh,
 b_m=H(X_lo,A_m,B0,tau)-m*mesh.
Subtracting m*mesh does not change lattice membership. By the mean value theorem in X, and 1-X_lo=mesh/(2f'(1))+o(mesh),
 b_m-a_m=rho*mesh+o(mesh).
By the mean value theorem in A,
 a_(m+1)-a_m=(lambda-1)*mesh+o(mesh).
Both remainders are uniform over the finite block. Choose d with |lambda-1|<d<rho. For all sufficiently small tau, adjacent translated starts differ in absolute value by less than d*mesh, while every interval (a_m,b_m) has width greater than d*mesh. Thus the consecutive open intervals intersect, and their union is one open interval. Choose M once so M*|lambda-1|>2. The absolute difference |a_M-a_0| is then greater than mesh for sufficiently small tau, since it is M*|lambda-1|*mesh+o(mesh). Hence the connected union has length greater than mesh and contains at least one value K in C+mesh Z. Since the union is open, K belongs to (a_m,b_m) for some m. Consequently K+m*mesh lies strictly between the original H endpoint values on that connector. Continuity gives an interior X with H(X,A_m,B0,tau)=K+m*mesh.

The adjacent outputs are already lattice values, so all three nonconnector vertices lie on actual finite winding tracks by parity. The anchor is on the radial connector. The square has diameter sqrt(2)*|v| in normalized units, tending to the strictly positive reference diameter because the finite block of parameters converges uniformly. In physical units the diameter divided by R tends to |v_reference|/sqrt(2). In particular for all sufficiently large N it is at least c_f=|v_reference|/(2sqrt(2)).

This avoids any assumption rho>1. The mechanism is the nonzero drift modulo a lattice step, and its being shorter than the connector interval width, not the width of a single interval.

## 4. Locally affine exception

If f' is constant on some right neighborhood of 1, write f(s)=C+c(s-1) there, c=f'(1)>0. Choose a reference square with X=1 and v=u>0 real, u sufficiently small. Its three nonconnector squared radii (1+u)^2, 1+u², (1+u)^2+u² all lie strictly within that right neighborhood. They are >1. The adjacent squared-radius determinant at the reference is -4(1+u), nonzero. The angular defect B=arg Q+arg S-arg W is strictly between 0 and pi: indeed Q*S=W+i*u², so Im(Q*S*conj W)=u²*(1+u)>0, and its real part is positive. The three arguments are in the first quadrant and their combination lies in (-pi/2,pi), so the positive product puts B in (0,pi/2).

In a fixed neighborhood retain these strict margins. On the three vertex neighborhoods the normalized membership field is exactly |z|²+(tau/c)*arg z, with lattice 1+(pi tau/c)Z. The parameter-dependent inverse of the three outputs consisting of the two adjacent normalized fields and X²+(tau/c)B exists at tau=0: the last coordinate is X² and the two adjacent radius derivatives are invertible. Round the two adjacent reference radii in this normalized lattice and set the third target to 1. The resulting solution tends to the reference and has X²=1-(tau/c)B. Since the limiting B is strictly between 0 and pi, and the actual inner endpoint squared radius is 1-pi tau/c+o(tau) by differentiability at 1, X lies strictly inside the actual radial connector for small tau. The opposite-radius identity makes the opposite field a lattice value too. This is the affine angular-defect construction of PR102 localized to a neighborhood where f is affine; f need not be affine below 1 or elsewhere. Exact finite-track membership still follows from PR104.

These two cases exhaust all f with continuous strictly positive derivative.

## 5. Limitations and verification

The proof uses a fixed f, and the number of neighboring targets M, the reference square and the threshold on N may all depend on f. It gives no uniform constant over arbitrary radial laws, no guarantee for arbitrary connectors, and no bound for general phase-dependent or nonsmooth winding tracks. Relative noncollapse within a shrinking winding region is not absolute noncollapse on approximants of a Jordan curve.

The Lean additions certify elementary interval overlap, span, lattice translation and slope-discrepancy inequalities. The finite-block asymptotics, local inverse, lattice coverage, and exact geometric membership are paper-level, relying on the earlier paper-level finite-track parity and affine angular-defect arguments. Independent review is needed. No full Lean proof, general Square Peg theorem or claim of literature priority.
