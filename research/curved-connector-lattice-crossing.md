# Curved connectors and a one-cell lattice crossing

## 1. Paper theorem

Use the two affine winding tracks of PR100/102, normalized by the inner radius r0=R/2. Let N be the turn count and tau=3/(2pi N). The incoming and outgoing tracks respectively have squared-radius laws 1-tau alpha on [-2pi N,0] and 1-pi tau-tau alpha on [-2pi N-pi,0]. Their inner endpoints are 1 and sqrt(1-pi tau) on the positive real ray.

There exist absolute constants delta>0 and tau0>0 such that, for 0<tau<tau0, any continuous connector joining these endpoints and satisfying
 ||P(t)|²-1| <= delta
throughout its parameter interval supplies an exact square on the union of the two tracks and connector, with diameter at least sqrt(10) R/32 in physical units. Here delta is fixed, independent of N. No monotonicity, differentiability, bound on the total lifted angle, or small length of the connector is assumed. The theorem only asserts four distinct geometric vertices; the connector need not be embedded for the argument, although the intended application is to embedded arcs.

## 2. Select a one-cell subcrossing

The collar excludes zero when delta<1, so the continuous connector P(t)=X(t)exp(i phi(t)) admits a continuous real argument lift phi. Put F(t)=X(t)²+tau phi(t) and mesh=pi tau. At the two endpoints F takes values 1+2pi tau m and 1-pi tau+2pi tau n for integers m,n. Their lattice indices have opposite parity, hence the values differ by at least one mesh. By continuity there is a subinterval on which F crosses between two adjacent lattice levels L,L+mesh in 1+mesh Z and remains between them. Explicitly, take the first hit of the next lattice level toward the final value and the last hit of the initial level before it. Reverse this subinterval if needed so its endpoints t0,t1 satisfy F(t0)=L and F(t1)=L+mesh. Then on the selected subinterval |F(t)-F(t0)|<=mesh.

Set phi0=phi(t0) and z(t)=tau*(phi(t)-phi0). The exact identity
 z(t)=F(t)-F(t0)-(X(t)²-X(t0)²)
gives |z(t)|<=mesh+2delta. This is the crucial localization: even if the full connector winds arbitrarily many times, its angular term on a single lattice crossing is controlled independently of its initial lift.

## 3. Two adjacent constraints with continuous parameters

In coordinates rotated by phi(t), use the square with vertices
 P'=X, Q'=X+v, S'=X+i*v, R'=X+(1+i)*v,
where v=u+iw. At the reference X=1, v=1/4-i/8 the latter three vertices have squared radii 101/64,85/64,122/64 in (1,4). Choose continuous arguments beta_Q,beta_S,beta_R near these reference points, all with positive real part. Write
 B=beta_Q+beta_S-beta_R.
As verified in PR102, Q'*S'*conj(R')=(1023+29i)/512 at the reference, giving 0<B<pi/2 there. Choose a small reference neighborhood where 0<B<pi, all three squared radii remain in (1,4), and |v|>=sqrt(5)/16 (half the reference side).

The actual rotated vertices have lifted arguments phi(t)+beta_j. Subtracting tau phi0 from their affine lattice field gives the continuous corrected outputs
 E_Q=|Q'|²+tau beta_Q+z,
 E_S=|S'|²+tau beta_S+z.
At X=1,z=tau=0 the derivative of (E_Q,E_S) in (u,w) has determinant 4X(w-X-u)=-11/2. By the parameter-dependent implicit function theorem, for (X,z,tau,A,C) sufficiently close to (1,0,0,101/64,85/64) there is a continuous choice (u,w) near the reference satisfying E_Q=A and E_S=C. Take A,C by rounding the reference squared radii to the shifted lattice 1-tau phi0+mesh Z. Rounding error is at most mesh/2 independently of the shift. Choose delta sufficiently small, then tau0 sufficiently small, that the collar and the preceding bound on z keep all these parameters inside this inverse neighborhood throughout the subcrossing. Thus both adjacent vertices satisfy exact track membership lattice constraints for every t, with the desired geometric margins.

## 4. The connector provides the last lattice constraint

The exact opposite-radius identity gives
 E_Q+E_S-E_R=X²+z+tau B
              =F(t)-tau phi0+tau B.
Here E_R is the same corrected field at the opposite vertex. Subtract the shifted lattice target L+mesh-tau phi0. At t0 the residual is tau B-mesh<0, and at t1 it is tau B>0. Continuity gives an intermediate point where it vanishes. Thus E_R=A+C-(L+mesh-tau phi0) belongs to the same shifted lattice. Adding tau phi0 back proves all three rotated nonconnector vertices satisfy the original lattice condition in 1+mesh Z.

Their squared radii lie strictly in (1,4). By the exact finite-track parity test of PR102, each such point lies on one of the two actual tracks: even lattice index selects the incoming track, odd index the outgoing track. The remaining vertex P is on the selected portion of the actual connector. The square is nondegenerate and its physical diameter is sqrt(2)*r0*|v| >= sqrt(10) R/32.

## 5. Scope and verification

This is a uniform relative noncollapse statement for the explicit affine paired tracks with a continuous collar connector. The collar width and pitch threshold are existential constants obtained from the fixed local inverse neighborhood; no numerical value for delta is claimed. Arbitrary connectors that leave the collar, and general nonaffine winding tracks, remain outside the theorem. In particular, a small relative perturbation of the tracks at the region scale need not be small relative to their lattice mesh. The argument also does not convert relative noncollapse in shrinking disks into an absolute size bound for arbitrary Jordan approximations.

The Lean additions verify opposite parity, the one-cell drift inequality and the strict endpoint residual signs. The lift, subcrossing selection, parameter-dependent local inverse and geometric membership proof remain paper-level and require independent review, as does the PR102 finite-track parity dependency. No literature priority, complete formal proof, or general Square Peg theorem is claimed.
