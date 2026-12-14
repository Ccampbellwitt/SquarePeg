# R4 — Contradiction: central odd index must connect to boundary collapse

2026-12-14. PAPER LEVEL. Continues moving-center-four-pin-degree.md and r4-quarter-turn-group-algebra.md. Uses the user's requested existential/contradiction formulation, not a search of center/rotation space. Under the hypothesis of no square, an actual connected family of positive balanced squares must join the interior critical center to the boundary collapse set, and its near-boundary centers satisfy a quantitative scale restriction. This is a stronger necessary condition, not a contradiction yet. ROOT OPEN; preserve C4.

## 1. Compactify the positive balance relation at radius zero

Let Gamma be the hypothetical square-free Jordan curve and Omega its bounded interior. Use the R4 continuous defining function f, with f=1-|phi|² in Omega for a conformal bijection phi:Omega->unit disk, f=0 on Gamma, negative outside, and -|z|² far away. Put p=phi^{-1}(0). The square parameters are (O,theta mod pi/2,r), equivalently (O,w) for w=r^4 exp(4i theta) nonzero. The balance section is (D,C) of the previous note; m is the common value on its zero set. Keep the orientation circle in the compactification at r=0, rather than choosing a root of w globally. Set R>diam Gamma/2 and choose a fixed bounded closed center disk large enough to contain all centers of positive balanced squares (they lie in conv(cl Omega)) and the earlier total-degree center boundary.

Let Z_+ be the closure in this compact parameter cylinder of the actual configurations with 0<r<=R, D=C=0 and m>0. At positive radius every point of Z_+ is still positive and balanced: a limit with m=0 would be a nondegenerate square, contrary to the hypothesis. No positive configuration occurs at radius R. At r=0, any limit center belongs to cl Omega, since its four genuine interior-level vertices converge to O. If the limit is in Omega, it must equal p. Indeed in a compact interior neighborhood the uniform first difference formula D/(2r)->grad f holds as r->0, and grad f has exactly one zero p. Thus the radius-zero slice is a disjoint union of compact sets
    Z_c = Z_+ intersect {r=0,O=p},
    Z_b = Z_+ intersect {r=0,O in Gamma}.
Z_c is nonempty because of the odd local positive balance index on a small fixed disk about p for all sufficiently small radii, established in the prior R4 note. It may contain only some orientations, not necessarily the entire orientation circle. Z_b is likewise a subset, not the entire boundary.

## 2. A single connected family must join the two collapse types

Claim: some compact connected component K of Z_+ meets BOTH Z_c and Z_b.

Suppose not. On compact metric spaces components equal quasicomponents, so there exists a clopen subset W of Z_+ containing Z_c and disjoint from Z_b. For completeness, for each point of Z_c its component misses the compact Z_b, so finitely many clopen separations give a clopen neighborhood disjoint from Z_b; then finitely many such neighborhoods cover Z_c, and take their union. This includes the case Z_b empty.

On each positive radius fiber, W selects a compact clopen subset of the full balanced zero relation. This follows since the positive and negative balanced zeros are disjoint compact clopen subsets on each closed strictly positive radius interval under square-freeness, and W is clopen in the positive relation. The localized mod-two index of W is constant on (0,R] by the compact isolation argument of the preceding R4 theorem, applied on each strictly positive closed radius interval. It is zero at R, since that fiber has no positive balanced squares.

On the other hand, choose the small fixed interior center disk B_e(p) used for the local positive index one. At sufficiently small positive radii, W selects precisely the positive balanced configurations whose centers lie in B_e(p). To see this, a contrary sequence of W points outside the disk at radii tending to zero would limit to Z_b, impossible because W is closed and misses Z_b. A contrary sequence of non-W positive balanced points inside the disk would limit to Z_c (the disk is compactly contained in Omega), impossible because its complement in Z_+ is closed and misses Z_c. The disk boundary itself has no balanced zeros at these radii by the earlier gradient dot-product estimate. Hence the localized index of W is one at sufficiently small radii by the established local calculation. Contradiction to index constancy.

This proves the claim. It gives an actual connected family of POSITIVE balanced squares, whose positive-radius points have all four pins on the same interior conformal level curve, connecting central collapse at p to boundary collapse somewhere on Gamma. It is not just two separately existing odd index families at each small radius. Connectedness need not imply path connectedness or a continuous branch O(r). The family has no actual boundary square at positive radius under the contradiction assumption. Both endpoints can be at radius zero, so the radius can grow and return to zero; there is no monotonicity premise.

A protected interior portion of the bridge is unavoidable. For any 0<a<b<dist(p,Gamma), take the subset of K with a<=|O-p|<=b. Some connected component of this compact band meets both distance levels. Otherwise the two level sets could be separated by a clopen partition of the band; pasting the two pieces with the sets |O-p|<a and |O-p|>b would disconnect K. On this band the entire closed center annulus lies in Omega and excludes p. There is NO radius-zero point there by section 1. Compactness therefore gives a positive minimum pin radius on that connected crossing, and positive common level m (otherwise a square). This is an actual finite-scale portion of the bridge, not just infinitesimal near-boundary data.

## 3. Quantitative conformal restriction on near-boundary positive balance

A further restriction holds on all positive balanced configurations whose center O approaches Gamma. If O is outside Omega (including on Gamma), its distance to Gamma is <=r: the segment from O to any one of the interior pins crosses the boundary. If O is in Omega, write d=dist(O,Gamma). As O approaches Gamma, properness of phi gives |q|>=1/2 eventually, where q=phi(O). We show no positive balance with |q|>=1/2 and 0<r<=d/128. This uses only the standard Koebe growth bound for normalized univalent disk maps and the Schwarz-Pick derivative bound, not any boundary regularity.

Put a0=d phi'(O) != 0, and normalize the univalent function on the open unit disk by
    h(zeta) = (phi(O+d*zeta)-q)/a0.
It has h(0)=0 and h'(0)=1. The Koebe growth bound gives |h|<=2 on |zeta|=1/2. By the Cauchy coefficient estimates, if h=zeta+sum_{n>=2} c_n zeta^n, then |c_n|<=2^(n+1). For |zeta|=t<=1/128,
    |h(zeta)-zeta|<=8t²/(1-2t)<=9t².
Also |a0|<=1-|q|²<=1 by Schwarz-Pick applied to the disk map zeta->phi(O+d*zeta).

Write t=r/d and let u be the complex unit orientation, v=i u. For an opposite pair with unit direction e equal to u or v, the pin images are
    phi(O±r e)=q±a0*t*e+E_±,
    |E_±|<=9|a0|t².
The difference of their squared moduli differs from 4t Re(conj(q)*a0*e) by at most
    36(1+t)|a0|t² +162|a0|²t^4
    <=40|a0|t²
for t<=1/128, using |q|<=1 and |a0|<=1. The two real projections Re(conj(q)*a0*u), Re(conj(q)*a0*v) have sum of squares |q|²|a0|²; one has magnitude >=|q||a0|/sqrt(2). For that direction the leading term has magnitude >=sqrt(2)|a0|t, whereas 40|a0|t²<sqrt(2)|a0|t. It cannot be canceled by the error. Thus at least one opposite pair has unequal squared image moduli, hence unequal f-values. This contradicts balance.

Consequently all positive balanced configurations near the boundary, including the boundary end of the connected bridge, satisfy
    dist(O,Gamma) <= 128 r,
and every vertex has distance to Gamma <=129 r, by the distance Lipschitz estimate. Constants are intentionally loose. This excludes collapse of the square radius much faster than the center's distance from Gamma. It says neither that every vertex has distance o(r), nor that the rescaled boundary has a nondegenerate Jordan limit. It does not exclude boundary collapse on a rough Jordan curve. The conformal function is a freely chosen defining function for the proof, not Euclidean signed distance; balance means equal |phi|, not equal Euclidean distances.

## 4. Exact existential contradiction target

Square-freeness forces a compact connected central-to-boundary bridge K with positive level at every positive radius, protected positive-radius interior crossings, and a boundary-collapse end whose center distance is O(r). To complete this contradiction route it is sufficient to rule out such a bridge, using the actual Jordan geometry at its boundary end or a global invariant preventing its return to r=0. No need to enumerate orientations or centers. It is NOT established that this bridge is impossible: the compactified zero set can join two different collapse types without containing m=0 at positive radius. The estimates in section 3 do not supply a fixed lower radius at the boundary end. No full conjecture proof, no new extremal scale, and no scalar-only Lean certificate. The new continuation topology remains paper-level. ROOT OPEN; keep the entire earlier C4 route.
