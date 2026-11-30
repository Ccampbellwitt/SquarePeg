# Near-anchored squares: general non-eighth-periodic phase modulation

## Paper theorem

Let s(theta)>0 be continuous on a tail, tend to zero, and be strictly nested: s(theta+2pi)<s(theta). Assume for p>0 the uniform phase asymptotic theta*s(theta)^p-a(theta)->0, where a is positive, C^1, 2pi-periodic, and not pi/4-periodic. Then the actual spiral sqrt(s(theta))*exp(i theta) contains exact nondegenerate squares at every sufficiently small scale parameter e>0, with diameter comparable to sqrt(e). This extends PR93 to nonsymmetric profiles, using a different full-rank configuration. No priority claim.

## 1. Anchored three-row rank

Let k=2p>0 and b(theta)=(log a)'(theta). The leading positive phase function on the punctured plane is D(z)=a(arg z)/|z|^k, with local log gradient at z=r*exp(i phi) given in the radial/tangential basis by (-k,b(phi))/r.

Parameterize square vertices by P, P+v, P+i*v, P+(1+i)*v, v!=0. First consider the three nonzero vertices at P=0 and v=exp(i t). Use tangent coordinates for displacement of P along exp(i t), i exp(i t), and for displacement of v along the same two directions (scale and orientation). Write b=b(t), c=b(t+pi/2), d=b(t+pi/4). The derivative of the three log D values at the nonzero vertices has rows
 [-k, b, -k,b;
  -c,-k, -k,c;
  (-k-d)/2,(-k+d)/2,-k,d].
The two three-by-three minors obtained by omitting the first or second column respectively are
 (k/2)*(2*b*c-b*d-c*d + k*(b+c-2*d)),
 (k/2)*(2*b*c-b*d-c*d - k*(b+c-2*d)).
If both vanish, their difference yields d=(b+c)/2, and substitution gives (b-c)^2=0. Thus b=c=d. Conversely if all three slopes agree, the third row is the average of the other two.

There is an orientation with not all slopes equal. Otherwise b would be pi/4-periodic everywhere; log a(t+pi/4)-log a(t) would then be a constant. Iterating eight times and using 2pi-periodicity forces the constant to vanish, contrary to the assumption. Fix such an orientation t0. The anchored three-row matrix has rank three. Its one-dimensional kernel contains a nonzero vector (U,V) in the two complex displacement coordinates, with U!=0. Indeed if U=0, the equations -k*q+b_j*t=0 for the scale and rotation of v, using two distinct slopes, force t=q=0.

## 2. Move the anchored vertex off the origin

The full four-row log map is not defined at P=0. Fix a nonzero kernel vector (U,V) as above in physical coordinates, and for a small positive rho set P=rho*U/|U|, leaving v fixed at exp(i t0). All four vertices are now nonzero. The derivatives of the last three rows converge to the anchored rows as rho tends to zero by C^1 regularity. Multiply the first row by rho. Its limit on a displacement (Delta P,Delta v) is the linear functional
 (-k*e_r+b(arg U)*e_phi) dot Delta P,
where e_r=U/|U| and e_phi=i*e_r. Applied to the anchored kernel vector this equals -k*|U|, nonzero. The limiting rescaled four-row matrix is therefore invertible: its kernel must lie in the one-dimensional anchored kernel and the first row is nonzero there. By continuity, the actual four-row derivative is invertible for sufficiently small fixed rho>0. Multiplication of a row by a positive scalar and taking componentwise logs do not change rank. We have obtained an ordinary full-rank point of the leading map of four phase values at a nondegenerate square with all vertices away from the origin.

This argument does not require central symmetry. The near-origin vertex is only used to select the full-rank point; rho is fixed before the scale e tends to zero, and the physical square never includes the polar origin.

## 3. Exact membership by a robust lattice target

By the nested-turn interpolation in PR93, there is a continuous periodic turn-count field T(r,phi) (r here is squared radius) such that a point belongs to the spiral iff T(r,phi)-phi is in 2pi Z. Uniform phase asymptotics give r^p*T(r,phi)->a(phi) uniformly in phase. Thus for the square vertices W_j in a compact parameter neighborhood of our full-rank point, with continuous local arguments beta_j, the continuous normalized exact membership map
 E_e,j=e^p*(T(e*|W_j|²,beta_j)-beta_j)
converges uniformly to D(W_j). The inverse function theorem supplies a local inverse of this leading four-coordinate map. Choose a closed ball of positive radius inside its image, and round the center to a lattice target in 2pi*e^p Z^4. In the ball coordinates, the exact map converges uniformly to the identity; the map target plus identity minus the exact map sends the ball into itself for sufficiently small e. Brouwer supplies an exact lattice hit. All four physical square vertices sqrt(e)*W_j consequently lie on the original spiral. The diameter is comparable to sqrt(e) since the inverse-image neighborhood has v bounded away from zero and infinity.

## 4. Combined coverage and limitations

PR95 treats positive nonconstant C² quarter-periodic phase functions by an off-center quadratic harmonic argument. Since every pi/4-periodic phase is quarter-periodic, the present theorem and PR95 together cover every positive nonconstant C² phase function, provided both paper arguments withstand review. The constant case is covered separately by the monotone power-law construction and PR90 relative-angle transfer (the uniform phase asymptotic with constant a implies that relative error condition). Hence all positive C² phase functions are covered under the strict nesting and stated uniform inverse-power phase asymptotics, conditional on those earlier paper theorems. The remaining C¹ eighth-periodic profiles and arbitrary continuous profiles are not treated here. No general nested-spiral theorem without uniform phase asymptotics is established.

Supporting Lean algebra verifies the two scalar minor formulas, simultaneous-minor rigidity, and the zero-displacement kernel contradiction. The calculus, continuity of the near-origin rank, and exact geometric lattice transfer are paper-level, not fully Lean formalized. The result does not resolve the general Jordan-curve conjecture and requires independent mathematical review.
