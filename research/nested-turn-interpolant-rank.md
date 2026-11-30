# Nested angular turns: exact phase interpolation and symmetric modulation theorem

## 1. Exact membership interpolant for arbitrary strictly nested turns

Let s:[theta0,infinity)->(0,infinity) be continuous, tend to zero, and satisfy s(theta+2pi)<s(theta) everywhere. The spiral sqrt(s(theta))*exp(i theta) is embedded. Here s is squared radius, not assumed monotone within a turn.

For a phase phi (locally a real lift of a direction), write theta_k=phi+2pi*k and s_k(phi)=s(theta_k) for valid parameters. For all sufficiently small r>0 (r denotes squared radius here), the positive sequence s_k(phi) strictly decreases to zero and brackets r in adjacent levels s_k>=r>=s_(k+1). Existence uniformly over phases follows by choosing an initial full turn with positive minimum radius. Define
 T(r,phi)=theta_k+2pi*(s_k(phi)-r)/(s_k(phi)-s_(k+1)(phi)).
At a shared endpoint either choice gives the same value. The function is continuous jointly in r and phi: near any fixed positive r and phase, only finitely many adjacent levels can be relevant, using uniform decay of s on the tail and strict separation at the fixed phase; the finitely many continuous formulas agree on overlaps. Relabeling k after adding 2pi to phi proves T(r,phi+2pi)=T(r,phi). For each phase T strictly increases as r decreases. Most importantly, for small r,
 sqrt(r)*exp(i phi) is on the actual spiral iff T(r,phi)-phi is in 2pi Z.
This is exact, not an approximation, and does not insert artificial points into the spiral: an integer turn value occurs precisely at a genuine level. It gives a continuous two-variable angle-count field for every nested spiral.

## 2. Uniform asymptotic phase profile

Suppose p>0 and a is a positive continuous 2pi-periodic function, with
 theta*s(theta)^p-a(theta) -> 0 as theta->infinity.
No differentiability of s is required. Then r^p*T(r,phi)->a(phi) uniformly in phase as r->0. Indeed for the two bracketing turn levels, theta_k<=T<=theta_(k+1), hence
 s_(k+1)^p*theta_k <= r^p*T <= s_k^p*theta_(k+1).
Both endpoints converge uniformly to a(phi): the original asymptotic applies to theta_k and theta_(k+1), their ratio tends uniformly to one, and the bracketing indices tend uniformly to infinity as r tends to zero (every finite initial compact block has positive minimum squared radius).

For square vertices W_j in a fixed compact parameter box away from zero and with continuous bounded arguments beta_j, the actual membership condition for sqrt(e)*W_j is
 e^p*T(e*|W_j|²,beta_j)-e^p*beta_j in 2pi*e^p Z, j=0,1,2,3.
The four continuous left-hand sides converge uniformly to D_j=a(beta_j)/|W_j|^(2p). Therefore any robust nonzero degree box or local inverse-function ball for D supplies exact squares for every sufficiently small e by the four-dimensional lattice target argument of PR92. No closeness of angular envelopes is needed. This statement also permits nonseparable perturbations of the phase law, provided the uniform asymptotic and strict nesting persist.

## 3. Central symmetry without quarter-turn symmetry: automatic full rank

Assume additionally a is C^1 and pi-periodic but not pi/2-periodic. Use W_j=exp(i t)*(x+i*y+q*i^j) and q>0, near a centered square (q,x,y,t)=(1,0,0,t0). Put b(t)=a'(t)/a(t), b=b(t0), c=b(t0+pi/2). The logarithmic derivative b(t) is continuous and pi-periodic. Divide the jth row of the derivative of D by its positive value a(t0+j*pi/2). The resulting matrix, in columns (q,x,y,t), is
 [-2p,-2p, b,b;
  -2p,-c,-2p,c;
  -2p, 2p,-b,b;
  -2p, c, 2p,c].
Here the radial derivatives are the same as in PR92 and the opposite angular derivatives have equal logarithmic slopes by central symmetry.

The matrix has trivial kernel whenever b!=c and 4p²+b*c!=0: adding opposite rows gives (b-c)*t=0 and then q=0, while subtracting gives -2p*x+b*y=0 and -c*x-2p*y=0, whose determinant is 4p²+b*c.

Such an angle t0 always exists. Otherwise first consider d(t)=b(t)-b(t+pi/2). If identically zero, the derivative of log a(t)-log a(t+pi/2) is zero. This difference is constant and changes sign under a quarter turn because a is pi-periodic; hence zero, contradicting the assumed failure of quarter-turn symmetry. Thus d is nonzero somewhere, and d(t+pi/2)=-d(t). By continuity it has a zero at the boundary of a component of its nonzero set on the circle. At that boundary b=c and 4p²+b*c=4p²+b²>0. Choose t0 inside the nonzero component sufficiently close to the boundary; both required factors are nonzero.

The inverse function theorem now gives an open image for D with a continuous local inverse. Choose a closed ball of positive radius in that image, round its center to the nearest point of 2pi*e^p Z^4, and compose the exact normalized membership map with the local inverse. This composition converges uniformly to the identity on the ball. As in PR92, Brouwer's fixed point theorem applied to the target plus identity minus the composition gives an exact lattice hit. The resulting square lies on the actual nested spiral and has diameter 2q*sqrt(e), comparable to sqrt(e) on the compact inverse-image ball.

## 4. Consequences and scope

In particular every exact phase-modulated spiral s(theta)=(a(theta)/theta)^(1/p) with the stated symmetry assumptions has arbitrarily small exact squares; it is strictly nested by periodicity. For p>=1, the positive lower bound on a implies divergent swept area by comparison to theta^(-1/p). The same area conclusion holds for any asymptotically phase-modulated s satisfying Section 2.

This broadens the explicit cosine example to a general centrally symmetric, non-quarter-symmetric phase class and to continuous perturbations with uniform phase asymptotics. The exact interpolation in Section 1 holds for arbitrary strictly nested turns, but the existence of a suitable limiting phase law or robust degree certificate for all such spirals is not established. In particular quarter-turn symmetric nonconstant phase factors make this centered rank argument singular and may require off-center configurations. No general Jordan reduction or priority claim is made.

Lean additions to SignedContact.lean certify the scalar kernel elimination and interpolation bounds; joint continuity, phase asymptotics, rank-selection calculus, the inverse function theorem and the geometric degree argument remain paper-level. The result requires independent mathematical review.
