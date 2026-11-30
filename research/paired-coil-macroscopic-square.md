# A macroscopic square in the paired affine coil

## Statement and scope

For the specific paired affine coils of PR100, with inner radius r0=R/2, outer radius R, and dimensionless pitch tau=b/r0² tending to zero, the radial connector and the two tracks contain an exact square with side asymptotic to sqrt(5) R/16. Thus the square diameter is asymptotic to sqrt(10) R/16, a positive fraction of the winding-region radius independently of the turn count. This improves the local inter-track scale construction of PR101. It is a paper-level result for this explicit model, not a noncollapse theorem for arbitrary Jordan curves.

## 1. Normalize the inner radius and angle

Translate the polar center to zero, divide lengths by r0, and subtract the terminal lifted angle 2pi N. The incoming track has squared radius 1-tau alpha with -2pi N<=alpha<=0; the outgoing track has squared radius 1-pi tau-tau alpha with -2pi N-pi<=alpha<=0. The relation 2pi N tau=3 follows from the specified coil parameters. The radial connector on the positive real ray contains exactly the interval [sqrt(1-pi tau),1].

For z away from zero, choose a local continuous argument beta(z) and set F_tau(z)=|z|²+tau beta(z). Every point of the two tracks satisfies F_tau(z) in 1+pi tau Z. Conversely, every point with squared radius strictly between 1 and 4 satisfying this lattice condition belongs to one of the two actual finite tracks. Indeed, if F_tau(z)=1+pi tau m and m is even, choose alpha=(1-|z|²)/tau; then alpha is congruent to beta modulo 2pi and belongs to (-2pi N,0). If m is odd, choose alpha=(1-pi tau-|z|²)/tau; this is congruent to beta modulo 2pi and lies in (-2pi N-pi,0). The correct track is determined by parity. No limiting infinite track is needed.

## 2. Reference square and angular defect

For real X and complex v=u+iw set P=X, Q=X+v, S=X+iv, R=X+(1+i)v. In this paragraph and the equations below R denotes the opposite vertex, not the physical outer coil radius. The exact square identity is
 |Q|²+|S|²-|R|²=X².
Choose the reference parameters (X,u,w)=(1,1/4,-1/8). The other three vertices are Q=(10-i)/8, S=(9+2i)/8, R=(11+i)/8. Their squared radii are 101/64,85/64,122/64, all strictly between 1 and 4. They have positive real parts, so use the principal arguments continuously near the reference square. Let
 B(X,u,w)=arg Q+arg S-arg R.
At the reference square Q*S*conj(R)=(1023+29i)/512. Since each argument is in (-pi/2,pi/2), the sum B is in (-3pi/2,3pi/2); the displayed positive real and imaginary parts imply B lies in (0,pi/2) (the other representatives differ by 2pi and lie outside the sum interval). Thus by continuity 0<B<pi throughout a small parameter neighborhood, and the three squared radii remain strictly in (1,4).

## 3. Solve two adjacent lattice constraints and a connector equation

Consider the smooth map
 G_tau(X,u,w)=(F_tau(Q),F_tau(S),X²+tau B(X,u,w)).
It is defined on the same neighborhood for tau near zero, including zero. At tau=0, the third coordinate is X², and the determinant of the derivative of the first two coordinates with respect to (u,w) is
 4X(w-X-u).
At the reference parameters this is -11/2, hence nonzero. Since the third coordinate has X derivative 2 there and u,w derivatives zero, the full three-variable Jacobian is invertible. By the implicit function theorem with parameter tau, targets close to G_0(1,1/4,-1/8) have a solution near the reference square, depending continuously on tau and the targets.

For each positive tau choose lattice values A_tau,C_tau in 1+pi tau Z by rounding 101/64 and 85/64 respectively to the nearest lattice points. Then A_tau->101/64 and C_tau->85/64. The target (A_tau,C_tau,1) converges to the reference image. The parameter-dependent local inverse gives a solution (X_tau,u_tau,w_tau) tending to (1,1/4,-1/8), with
 F_tau(Q)=A_tau, F_tau(S)=C_tau, X_tau²+tau B=1.
Since 0<B<pi and tau>0, we have 1-pi tau<X_tau²<1 and X_tau>0. Thus P lies strictly inside the actual radial connector, not at an endpoint.

The exact square identity gives
 F_tau(Q)+F_tau(S)-F_tau(R)=X_tau²+tau B=1.
Consequently F_tau(R)=A_tau+C_tau-1 is also in 1+pi tau Z. The three nonconnector squared radii are in (1,4), so all three vertices belong to the actual tracks by the parity criterion in Section 1. The square is nondegenerate since v_tau approaches a nonzero v.

## 4. Scale and interpretation

The normalized side length tends to |1/4-i/8|=sqrt(5)/8. Multiplication by r0=R/2 yields the claimed physical side asymptotic sqrt(5) R/16. The physical diameter is sqrt(2) times the side.

This proves that the winding-region scale can be retained despite unbounded turn count in this model. It also shows why the connector matters: its continuous squared-radius interval spans one lattice step, and the angular defect B selects an interior point. The lattice relation and exact squared-radius identity are essential; uniform closeness of arbitrary tracks to these affine tracks, without error control relative to pitch, does not automatically preserve the certificate.

The earlier local connector square and this macroscopic square coexist. Neither construction contradicts the square-free union of the two disconnected tracks from PR101. The result does not yield a fixed positive absolute square size for shrinking coils on varying approximants, since the coil radius itself may approach zero.

## 5. Verification and next objective

Supporting Lean additions in ArcDistortion.lean certify the opposite-radius balance, adjacent-radius Jacobian formula, reference squared-radius and angular-product arithmetic, connector interior inequalities, and scalar lattice balance. The smooth local inverse, exact finite-track parity argument and geometric conclusion are paper-level and need independent review.

A useful next target is a general connector whose radius and lifted angle vary: the third residual becomes F_tau(P)+tau times an angular defect measured relative to P. To preserve the lattice hit, one needs opposing endpoint signs and control of the two adjacent lattice equations along the connector. Beyond affine laws, a separate quantitative stability argument must account for perturbations at the angular lattice spacing. No general winding-concentration reduction, arbitrary Jordan theorem, or literature priority claim is made.
