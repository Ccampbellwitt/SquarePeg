# Off-center quadratic harmonic degree for quarter-turn symmetric phase profiles

## Paper theorem

Let s(theta)>0 be continuous on a tail, tend to zero, and satisfy strict nesting s(theta+2pi)<s(theta). Assume for p>0,
 theta*s(theta)^p-a(theta) ->0
where a is positive, nonconstant, C² and pi/2-periodic. Then the actual spiral sqrt(s(theta))*exp(i theta) contains exact nondegenerate squares of diameter comparable to sqrt(e) for every sufficiently small scale parameter e>0. The proof uses the exact membership interpolant of PR93 and the robust lattice construction. No claim of literature priority is made.

## 1. Eliminate scale and solve the first harmonics

Let g=log a and b=g'. Use normalized vertices
 W_j=q*exp(i t)*(i^j+w), w=x+iy, q>0,
with |w| small. Let beta_j be their continuous arguments near t+j*pi/2. The positive leading phase map is D_j=a(beta_j)/|W_j|^(2p), as in PR93. Write L_j=log D_j. Define mean M=(L0+L1+L2+L3)/4, opposite differences A=(L0-L2)/2 and B=(L1-L3)/2, and alternating harmonic H=(L0-L1+L2-L3)/4. The four harmonics form an invertible linear transform of L.

By quarter periodicity, with h_j=i^(-j)w and the local analytic logarithm,
 L_j=-2p log q+g(t+Im log(1+h_j))-2p Re log(1+h_j).
The differences A,B,H are independent of q. At w=0 the first-order map from w to A+iB is
 A+iB=(-2p-i*b(t))*w+O(|w|²).
Its real derivative is invertible for every t because 4p²+b(t)²>0. On any compact interval of orientations the inverse function theorem with parameters provides a unique small continuous solution w(t,A,B) for A,B in a sufficiently small common disk around zero. For clarity the uniform choice follows from the uniform bound on inverse linear maps and uniform continuity of the derivative near w=0: after preconditioning by the inverse derivative at zero the nonlinear map is uniformly close to the identity in derivative, giving injectivity and a common interior image ball (or a contraction argument). Thus
 w(t,A,B)=(A+iB)/(-2p-i*b(t))+O(|A+iB|²)
uniformly. The mean can then be set to any m near a fixed value by the explicit choice q=exp((M_at_q=1-m)/(2p)), continuous and positive. On a compact parameter box q is bounded above and away from zero.

## 2. The second-order orientation coefficient cannot be constant

Using log(1+h)=h-h²/2+O(|h|³) and Taylor expansion of g, the alternating harmonic at fixed t has the uniform expansion
 H=(p-b'(t)/4)*(x²-y²)-b(t)*x*y+o(|w|²).
Indeed the alternating sum removes the constant and linear terms. The radial quadratic term contributes p*Re(w²), the angle quadratic term contributes -b*Im(w²)/2, and the second derivative of g contributes b'*(y²-x²)/4. With Z=A+iB, substitution gives
 H(t,Z)=Re(K(t)*Z²)+o(|Z|²),
 K(t)=[p-b'(t)/4+i*b(t)/2]/(-2p-i*b(t))².
The remainder is uniform on compact orientation intervals since g is C².

Suppose K is constant R+iI. Equating imaginary parts after multiplication by the denominator gives
 b/2=I*(4p²-b²)+4p*R*b.
Since a is nonconstant and periodic, b is continuous and nonconstant (a constant logarithmic derivative of a positive periodic function must vanish). Its range contains a nontrivial interval. The displayed polynomial in b must vanish identically, so I=0 and R=1/(8p). Equating real parts now gives
 p-b'/4=(4p²-b²)/(8p),
 hence b'=2p+b²/(2p)>0 for every t. This is impossible for the periodic C¹ function b. Therefore K is not constant.

Choose t1<t2 with K(t1)!=K(t2), and choose a unit complex number Z0 such that Re((K(t2)-K(t1))*Z0²) is nonzero (rotate Z0 to align the product with the real axis). For sufficiently small fixed positive delta, the values of H(t,delta Z0) at t1,t2 are different by the expansion and its little-o remainder. Select k strictly between these values. By continuity a small rectangle of A,B around the real and imaginary parts of delta Z0 preserves strict opposite signs of H-k on the two orientation faces. These signs have a uniform positive margin on the closed rectangle.

## 3. Robust lattice degree in the actual spiral

The continuous physical square parameters on the box [t1,t2] times the A,B rectangle times a small mean interval around m0 are obtained as above from w and q. Its four harmonic log leading outputs are exactly (M,A,B,H)=(m,A,B,H(t,A+iB)). Relative to the target (m0,Re(delta Z0),Im(delta Z0),k), they have strict opposing signs on the corresponding four pairs of faces (reverse the orientation coordinate if necessary).

By PR93 let T(r,phi) be the exact continuous angle-count interpolant. On this parameter box the normalized exact membership map
 E_e,j=e^p*(T(e*|W_j|²,beta_j)-beta_j)
converges uniformly to D_j. The D_j are strictly positive with a common positive minimum on the compact box, so log E_e is defined for all sufficiently small e and converges uniformly to log D. Let d* be the positive vector obtained by inverting the linear harmonic transform on the target and exponentiating componentwise. Choose d_e in 2pi*e^p*Z^4 by coordinatewise rounding of d*. These vectors are positive for sufficiently small e and tend to d*. The harmonic transforms of log E_e minus log d_e converge uniformly to the leading harmonic residual. Hence the strict opposing face signs persist. Poincare–Miranda gives an exact simultaneous zero, so E_e=d_e. The four integer congruences of PR93 imply that every vertex of the physical square sqrt(e)*W_j lies on the actual spiral. Its diameter 2q*sqrt(e) is strictly positive and comparable to sqrt(e), uniformly on the chosen box.

Notice that the lattice itself was not linearized through the logarithm: the targets are rounded in the original positive D-coordinates and only then transformed. This distinction is needed for exact membership.

## 4. Scope

This handles the formerly singular centered-square case for every positive nonconstant C² quarter-periodic modulation, including a(theta)=2+cos(4theta). It uses a second-order orientation effect instead of a four-dimensional Jacobian at the centered square, and is stable under the uniform asymptotic perturbations of PR93. The constant phase factor is not covered by the nonconstancy argument here; it has the separate phase-independent lattice theorem and, under suitable relative control, PR90. For the exact phase-modulated examples with p>=1 the swept area diverges, but the present theorem works for all p>0.

The general nested spiral may lack this uniform power-phase asymptotic. Nonsymmetric modulation and profiles without differentiability also need further analysis. No arbitrary Jordan reduction is obtained. The supporting Lean lemmas certify scalar first-harmonic invertibility and the polynomial coefficient obstruction; the Taylor expansion, parameter-dependent inverse, phase interpolation and Poincare–Miranda argument are paper-level and need independent review. No full formal proof or conjecture solution is claimed.
