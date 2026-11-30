# Off-center square degree for quarter-turn symmetric phase profiles

## Paper theorem

Let p>0 and a be positive, C², nonconstant and pi/2-periodic. Let s(theta)>0 be continuous, tend to zero, and satisfy s(theta+2pi)<s(theta) on an infinite tail. Suppose theta*s(theta)^p-a(theta)->0 as theta->infinity. Then the fixed spiral sqrt(s(theta))*exp(i theta) contains exact nondegenerate squares of diameter comparable to sqrt(e) for every sufficiently small e>0. This includes the exact law s(theta)=(a(theta)/theta)^(1/p); when p>=1 the swept area diverges. This proof uses the exact nested-turn interpolation and lattice membership formula of PR93, not a fully formalized geometric theorem.

## 1. Logarithmic leading map and opposite-pair coordinates

Write k=2p>0, g=log a, and b=g'. Represent a square by W_j=q exp(i t)(z+i^j), j=0,1,2,3, with q>0 and z=x+i*y near zero. The leading positive sample map from PR93 is D_j=a(arg W_j)/|W_j|^k. Write its logarithm as
 L_j=-k log q + l_j(t,z),
 l_j(t,z)=g(t+arg(z+i^j))-k log|z+i^j|.
The arguments are chosen continuously near t+j*pi/2; all vertices avoid zero. By the symmetry all l_j(t,0)=g(t). Let
 A=(L0-L2)/2, B=(L1-L3)/2,
 H=(L0-L1+L2-L3)/4, M=(L0+L1+L2+L3)/4.
The map from the four logs to (M,A,B,H) is an invertible linear change. The coordinates A,B,H do not depend on q.

At z=0 the derivative of (A,B) with respect to (x,y) is
 G(t)=[-k,b(t); -b(t),-k],
whose determinant k²+b(t)² is strictly positive for all t. On any compact orientation interval, the parameterized inverse function theorem gives a single continuous small solution z=z(t,A,B) for all sufficiently small (A,B), with
 z=G(t)^(-1)(A,B)^T+o(sqrt(A²+B²))
uniformly in t. For detail, by continuity choose a common ball in z where the derivative of G(t)^(-1)(A(t,z),B(t,z)) differs from the identity by operator norm <1/2 for all t; the corresponding fixed-point map is a uniform contraction into that ball for sufficiently small target. This gives uniqueness, continuity and the stated linearization. Thus we may hold the opposite differences fixed while varying t. Independently any fixed mean M near a chosen finite value is obtained by the positive continuous choice q=exp((mean_j l_j-M)/k); q stays bounded above and away from zero on a compact parameter box.

## 2. Quadratic alternating harmonic

At t fixed, the Hessian of l_0 at z=0 is
 H0=[k,-b; -b,b'-k].
This follows by differentiating log|1+z| and arg(1+z) at z=0, whose Hessians are respectively diag(-1,1) and [0,-1;-1,0]. For l_1 the Hessian is the rotation of H0 by a quarter turn, because g is pi/2-periodic. Likewise l_2 and l_3 have the Hessians H0 and H1 respectively, with opposite first derivatives to l_0 and l_1. Hence the alternating coordinate has no constant or linear term and
 H(t,z)=(1/4) z^T N(t) z+o(|z|²),
 N(t)=H0-H1=[2k-b',-2b; -2b,b'-2k].
At fixed opposite differences w=(A,B)^T this becomes
 K(t,w)=H(t,z(t,w))=(1/4)w^T Q(t)w+o(|w|²),
 Q=G^(-T) N G^(-1).
C² suffices, including for the Taylor remainder. The off-diagonal entry of Q is
 Q12=2b*(k²-k*b'+b²)/(k²+b²)^2,
by elementary matrix multiplication (the numerator is verified in Lean). Since g is nonconstant periodic, b is nonzero somewhere, and it is zero somewhere by periodicity (its mean is zero). At a zero of b, Q12=0. At a point attaining a nonzero maximum of |b|, differentiability implies b'=0, so Q12!=0. Pick real lifts t0<t1 of these two orientations, allowing either order and translating one by a period if necessary. The two quadratic forms Q(t0),Q(t1) differ. At least one direction w0=(1,1) or (1,-1) distinguishes their values, because otherwise the sums and differences of the two evaluations would imply equal mixed coefficients. For a sufficiently small fixed nonzero amplitude d, the actual K(t0,d*w0) and K(t1,d*w0) are unequal, by the quadratic expansion.

## 3. Robust degree box and exact lattice target

Set (A0,B0)=d*w0 and choose H* strictly between those two values. By continuity choose a small compact rectangle of A,B around A0,B0 so that on the entire t=t0 and t=t1 faces the alternating component is strictly on opposite sides of H*, with a positive margin. Choose M in a small compact interval about a finite target M*. Use the continuous inverse z(t,A,B) and q(M,t,A,B) above on this four-parameter box. The leading transformed log sample map is exactly
 (M,A,B,K(t,(A,B)^T)).
All four coordinate residuals against target (M*,A0,B0,H*) have strict opposing signs on the corresponding pairs of faces, up to reversal of the last sign. This yields a robust Poincare-Miranda certificate without needing a nonzero derivative of the fourth component.

By the exact interpolant T of PR93, the actual four positive leading membership quantities on the physical square sqrt(e)*W_j are
 D_(e,j)=e^p*(T(e*|W_j|²,beta_j)-beta_j),
 beta_j=arg W_j.
They converge uniformly to D_j on the compact box. In particular they are strictly positive for all sufficiently small e, and their logarithms converge uniformly to L_j. The exact membership target for D_e is 2pi*e^p Z^4. Let P denote the invertible linear change from logs to (M,A,B,H). Define y*=exp(P^(-1)(M*,A0,B0,H*)) componentwise; every coordinate is positive. Rounding each component of y* to the nearest point in 2pi*e^p Z gives a positive vector y_e for small e with y_e->y*. Thus P(log y_e) converges to the original face-sign target. Uniform convergence of the transformed exact logarithms preserves all strict face signs against this target. Poincare-Miranda gives D_e=y_e. By the exact interpolant characterization every vertex lies on the actual spiral. Its diameter is 2q sqrt(e), comparable to sqrt(e), since q remains positive and bounded on the box. No approximation of the curve or passage to a limiting square is required.

## 4. Scope

Together with PR93, this covers positive C² centrally symmetric nonconstant phase factors, including those with quarter-turn symmetry. Exact constant phase factors already reduce to the power-law spiral theorem. The new result does not address all nonsymmetric or merely continuous phase factors, and does not derive uniform power-type phase asymptotics from arbitrary nesting. Nor does it connect arbitrary Jordan curves to a nested radial graph. No claim of literature novelty or a general Square Peg proof is made.

Lean additions in LocalCutoff.lean verify the mixed numerator identity, its nonvanishing at a nonzero slope extremum, and the two quadratic test directions. The Hessian derivation, parameterized inverse, Poincare-Miranda argument and geometric statement remain paper-level and require independent review.
