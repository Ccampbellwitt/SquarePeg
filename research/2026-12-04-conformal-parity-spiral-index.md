# Equal-level parity, conformal barriers and spiral-index audit — 2026-12-04

Status: paper-level deductions under stated hypotheses, exact algebra submitted to Lean, exploratory numerical results. The general inscribed square conjecture is open. This note supersedes the unqualified numerical parity claims in the recent research discussion.

## 1. Interior equal-level index and the collapse obstruction

For a Jordan domain Omega choose a continuous signed defining function f, positive inside and zero on its boundary. A conformal coordinate w=F^{-1}(z) gives a convenient interior smooth function
g(w)=1-|w|^2+eta chi(|w|^2) Re(w^2),
where chi equals 1 near 0 and vanishes for |w|>=1/2. For sufficiently small eta>0, the radial derivative is strictly negative away from 0, and the unique critical point is a maximum with two distinct negative Hessian eigenvalues. Extend continuously by zero to the boundary and negative distance outside.

For four square vertices p_j=x+r J^j e write f_j=f(p_j).
The equations B=f_0+f_2-f_1-f_3=0 and V=(f_0-f_2)e+(f_1-f_3)Je=0 detect exactly four equal values. B changes sign under the quarter turn and V is invariant. Thus this is a rank-three section on the three-dimensional fixed-radius configuration space (center, orientation modulo quarter turns). On compact interior subsets, V/(2r) approaches grad f and B/r^2 approaches the difference of the two directional Hessians. At the maximum, the limiting equations have an invertible derivative and one orientation modulo quarter turns. The implicit function theorem gives one isolated nearby solution of mod-two index one for all sufficiently small r. No other small-radius solutions can have a subsequential center in the interior away from this maximum.

Assume square-freeness of the Jordan boundary. For a compact positive radius interval the zero sets of the section with all f_j>0 are compact: a limit with common value zero would be a boundary square. Hence their relative mod-two degree is invariant in r. It is zero at radii exceeding half the domain diameter. The remaining positive-level solutions must therefore have index one at every sufficiently small r. Their centers approach the boundary. This is a paper-level degree argument, not a Lean formalization of degree theory.

The compact collapse set K is the intersection of closures of all such centers for successively smaller r. Any finite clopen partition of K gives disjoint isolating neighborhoods and constant local indices at small r; their sum is one. Nested clopen partitions localize an odd contribution to a component. For totally disconnected K the component is a single point. More precisely, every neighborhood of that point contains configurations for every sufficiently small radius, not necessarily the same connected branch or an isolated local degree at the point itself.

## 2. Geometric noncollapse tests

In coordinates adapted to a monotone projection, a square with vertex coordinates (a,b),(-b,a),(-a,-b),(b,-a), a>b>0, has perpendicular projection sequence b,-a,a,-b in increasing vertical order. It has two reversals. The cases a=b or b=0 violate strict monotonicity of the vertical projection. Hence one strictly monotone projection and one unimodal perpendicular projection exclude a square. For the model F(w)=(1-w)^2, Y' on rho exp(i theta) is strictly negative near theta=0 and X' changes sign only once; the cusp does not support collapse on those approximating arcs. This does not imply all cusps are harmless.

An arc through four distinct square vertices has total curvature at least pi, since the polygonal path has two turns each at least pi/2. For an analytic conformal level curve the tangent angle derivative is 1+Re(w F''/F'). Under hypothetical square-freeness every inscribed square on F(rho S^1) collapses as rho tends to 1, and uniform continuity of the inverse forces the shortest containing angular interval to shrink. Thus there is pi of localized absolute turning on a shrinking interval. The univalent pre-Schwarzian estimate |F''/F'|<=6/(1-rho^2) gives the lower bound pi(1-rho^2)/(1-rho^2+6rho) on the angular span. Ordinary area energy does not prohibit this; F=(1-w)^2 has Dirichlet area 6pi and the angle derivative is 3/2 minus half the Poisson kernel.

For F'(w)~A(1-w)^(alpha-1), 0<alpha<2, normalize a collapsing configuration by max(1-rho,max |theta_j|). Integration gives a power-law limit on a common vertical line. A real power maps a vertical line to an arc with a strictly monotone projection and at most one perpendicular reversal. On the imaginary axis its image is two rays, which cannot contain four distinct square vertices. If the normalized parameters all coincide, they coincide away from zero; the derivative asymptotic on the smaller interval gives the tangent-cone exclusion. This proof does not require derivative control of the relative error. All asymptotics are unrestricted within the disk at the stated boundary point. No claim is made for arbitrary singularities.

## 3. Conformal blowups, energy and cap barriers

At depth h=1-rho, normalize F at the midpoint of the square-containing parameter interval, by h F' at that midpoint. The normalized domains exhaust a half-plane and normalized univalent compactness gives a univalent limit. Bounded angular span/h and the lower bound above force a nondegenerate square on an interior vertical line in the limit. Arbitrary univalence cannot exclude that: 2(zeta-1)/(zeta+1) maps Re zeta=1 to a circle minus one point. The earlier proposed attached-domain realization in a single fixed Jordan domain is NOT proved: kernel convergence alone does not identify the conformal level sets or their orientation. Do not use that construction as evidence of a realized fixed-domain collapse.

Put beta(w)=(1-|w|)|F''/F'|. If beta<=kappa=1/20 in a neighborhood, set H=max(h,ell) for a containing angular interval of length ell, and normalize at depth H. Integrate the logarithmic derivative along a circular segment at depth H (length <=ell/2) and outward along a radius. If H=ell, the integrated similarity error per ell is bounded by
E(kappa)=(exp(kappa/2)-1)/2 + exp(kappa/2)/(1-kappa)-1.
If H=h there is no radial integral. E(1/20)<0.1. A short arc of the parameter circle is then mapped to a strip of width less than 0.213 ell in normalized coordinates while its endpoints have separation greater than 0.6 ell (rho>=0.9 and ell<=0.1). A square in a strip of width W has diameter <=sqrt(2)W, a contradiction. By the analytic mean-value inequality the integral of |F''/F'|^2 over a disk of radius d/2 at depth d controls beta^2 by a factor 4/pi. A sequence with beta>=1/20 carries at least pi/1600 per disjoint disk. Finite logarithmic derivative energy therefore excludes collapse. This is different from finite area energy.

Define a barrier cap U(xi,R) by absence of any positive-level square with max_j |w_j-xi|=R. Use R small enough for f to be radial there and to exclude the critical maximum. Under square-freeness any cap's interior configuration degree can change with physical radius only through a crossing of its boundary. A finite union of configuration sets (each requiring ALL four preimages in its cap) is also crossing-free if the individual caps are barriers. If such caps cover K, their union has odd degree for small r and zero degree for large r, a contradiction. Consequently some xi in K has no sufficiently small barrier, without an isolated-point assumption. An even crossing index suffices for a single isolating cap; extending this to overlapping unions needs care because a crossing can belong to several sets.

On the scale R let A_alpha(R,xi) denote the integral over R/4<|w-xi|<3R in the disk of |F''/F'-(alpha-1)/(w-xi)|^2. For alpha=1 this is the ordinary logarithmic derivative annular energy. For locally quasisymmetric conformal parametrizations, a sequence with A_alpha tending to zero gives normalized maps converging to (zeta^alpha-1)/alpha. Indeed local univalent compactness plus the vanishing residual implies the logarithmic derivative of the limit is (alpha-1)/zeta on an open subregion and hence everywhere. Quasisymmetry and local distortion at a fixed interior point provide equicontinuity on closed normalized caps. The rescaled crossing parameters have max norm one and equal limiting real parts. A nondegenerate limit is excluded by the real-power projection test. If all parameters coincide at a unit-norm point on the imaginary axis, their smaller normalization paths lie in the annulus and the normalized pre-Schwarzian tends to zero: the residual is controlled by mean-value and the model term by d/|w-xi|. At an interior point ordinary derivative convergence suffices. Thus these scales are barriers. The compactness and energy argument is conditional on the stated local quasisymmetry, including the boundary extension. It also works for exponents in a compact subinterval of (0,2) after extracting a limit.

This yields a sufficient square-existence criterion if each boundary point has such a sequence for some real alpha in (0,2). It permits infinite total energy. For alpha=1, an isolated odd-index point with local quasisymmetry must have a uniform positive lower bound on suitably enlarged annular energy at all small scales, hence at least logarithmic growth of the truncated energy. More generally the cap-cover argument provides a point with no low-energy barrier; no uniform global energy bound has been proved.

## 4. Complex powers: exact geometry

Let p=a+ib, a>0, a^2+b^2<2a. The power zeta^p with the half-plane logarithm is injective even on the closed right half-plane (with continuous value 0 at zero). Two nonzero equal images would imply log difference 2pi i n/p, whose imaginary part has absolute value >pi. Coordinates k=b/a and m=(a^2+b^2)/a give 0<m<2 and p=m(1+ik)/(1+k^2). On the two imaginary half-axes their images have signed-radius parametrization
Z(u)=|u| exp(i(k log|u|+sgn(u) pi m/2)).
Each origin-centered circle meets the two branches in exactly two points. The branch coordinate L(z)=arg z-k log|z| modulo 2pi has two values separated by pi m. Reflection changes k to -k; Z_{k,2-m}(-u)=-Z_{k,m}(u).

By compactness, for a in any compact subinterval of (0,2), sufficiently small |b| preserves the real-power no-square test on all vertical lines: normalize max |zeta_j|=1; a limiting nondegenerate square contradicts the real-power test, and a collapsed limit occurs away from zero and is excluded by uniform derivative convergence. Hence the residual-energy criterion also works for sufficiently weak spirals, under the same quasisymmetry hypothesis.

Strong spirals can contain squares. A square with one vertex at zero is similar to {0,1,i,1+i}. Its nonzero spiral coordinates are 0, pi/2, pi/4-(k/2)log 2. Thus the full classification for origin-vertex squares is
k=(+/- pi/2+4pi n)/log 2, n integer, m=1/2 or 3/2.
For example k=pi/(2 log 2), m=3/2, p approximately 0.2445+0.5540i. The exact square lies on the boundary model after similarity. An interior-vertical-line square for a nearby exponent follows by solving the two complex equations q2-q0=i(q1-q0), q3-q0=(1+i)(q1-q0) for q_j=(h+i t_j)^p, t=(0,1,-u,v), at h=0, log u=-k pi, log v=log(sqrt 2)/a. At h=0 the logarithmic equations are p(log u-i pi)=-3pi i/2 and p log v=log(sqrt 2)+i pi/4. Their derivative in p,log u,log v is invertible: the second equation forces delta p/p real, and the first forces it zero. The parameter-dependent implicit function theorem applies from h>=0 using continuity of the derivatives in these four variables (h^a log h tends to zero locally uniformly for a>0). Scaling yields an interior model square at every scale. This is a statement about homogeneous models, not a counterexample Jordan curve.

## 5. Model index, symmetries and wall crossing (paper-level)

By homogeneity, interior square families correspond to squares on Gamma_p(t)=(1+it)^p. If the boundary model is square-free, square parameters on this curve form a compact set: for escape to infinity divide the half-plane parameters by their maximum norm and pass to the imaginary-axis limit; injectivity and the tangent-cone argument exclude a collapsed limit. Bounded parameter collisions are excluded in the same way. This holds uniformly along compact paths of admissible exponents whose boundary models are square-free.

Define N(p) as the mod-two degree of square incidence, counting geometric squares once. One can use ordered four parameters, summing over three possible opposite-pair assignments. Each incidence consists of equality of diagonal midpoints, equal squared diagonal lengths and orthogonality. The boundary of the ordered region cannot contain a nondegenerate solution. For a path of exponents use normalized parameters h+i t_j with 4h^2+sum t_j^2=1, h>=0. The mod-two continuation formula is N(end)-N(start)=W mod 2, where W is the boundary-face intersection degree at h=0. Transverse isolated roots count once; nonisolated intersections need the degree. This is not a formalized theorem about arbitrary degree spaces in Lean.

On m=1 the boundary is centrally symmetric; the involution Q -> -Q is free on geometric square configurations because no origin-centered circle has four vertices. With normalization of physical radii (sum of their squares equals one), this involution preserves the boundary-face configuration space and section up to the induced relabeling. Equivariant mod-two degree on the free quotient gives even total wall contribution along the m=1 path. Starting at k=0 gives N(k,1)=0 where defined. Likewise complementary m and 2-m paths pair crossings and give N(k,m)=N(k,2-m), and conjugation gives N(k,m)=N(-k,m). These are paper-level degree conclusions, not direct algebraic Lean theorems.

Transfer of N to the original cap crossing degree requires compactness excluding zero-level limiting squares and secondary collapse, plus the residual-energy and local quasisymmetry conditions. Even local crossing degree does not immediately give a union-of-caps theorem.

## 6. Exact local transverse transition

Normalize four vertices z_j=c+i^j. For the adjacent pairing {0,3},{1,2} set c=x real, 0<x<1, and
theta=atan(1/x), A=log((1+x)/sqrt(1+x^2)), B=log(sqrt(1+x^2)/(1-x)).
The same-branch equations k A=theta, k B=pi+theta are compatible precisely when
g(x)=theta B-(pi+theta) A=0.
Near zero g=-pi x+O(x^2); near one g tends to positive infinity. Thus at least one exact solution exists by the intermediate value theorem; set k=theta/A and m=2theta/pi in (1/2,1). Branch differences modulo 2pi give exactly this m. The adjacent-pair Jacobian with respect to Re c, Im c at a real solution is
4 x (1+k^2)/((1+x^2)^2(1-x^2))>0.
The remaining separation equation has derivative -pi with respect to m, so the boundary incidence is locally transverse in the three variables (Re c, Im c,m) at fixed k. This proves a local odd crossing contribution, not that the sum of all contributions is odd.

## 7. Reduction of all branch assignments to one-variable phase equations

Two vertices lie on the same branch iff their ratio u=exp((1+ik)s), s real. For a ratio (c+i^b)/(c+i^a), c=(i^a u-i^b)/(1-u). Exclude s=0, which cannot represent distinct vertices. All assignments of four nonzero vertices reduce under square relabeling to three types. The second same-branch ratio M is:
- Adjacent pairs, u=(c-i)/(c+1): M=((1-i)u+2i)/(2u+i-1).
- Opposite pairs, u=(c-1)/(c+1): M=((1-i)+(1+i)u)/((1+i)+(1-i)u).
- Triple, u=(c+i)/(c+1): M=(2u-1-i)/(1-i).
All-four-on-one-branch is included in the triple case by checking the fourth vertex. Origin-vertex cases have the exact classification above.

A continuous lift Phi(s)=arg M(u)-k log|M(u)| satisfies
Phi'=(1+k^2) Im(u M'(u)/M(u)).
For M=N/D with coefficients A,B,C,D0, the imaginary numerator after multiplying by |N D|^2 is Im(u(AD0-BC) conjugate(N D)). At u=x+iy its three explicit polynomial forms are:
adjacent -4(x+y)(x^2+y^2-1);
opposite 8x(x^2+y^2+1);
triple 4(x-y).
The exact numerator factorizations are submitted to Lean. Away from zeros and poles of M and s=0, the critical points satisfy respectively ks=-pi/4+n pi, ks=pi/2+n pi, ks=pi/4+n pi. Thus an exhaustive certification can use phase values at these critical points and explicit bounds on the tails; singularities must be checked separately.

## 8. Numerical audit — not an exhaustive interval certificate

The included standalone Python script spiral_index_explore.py reproduces one real-center solution x approximately 0.70458526965692, k approximately 2.88446448168289. A finite floating-point scan with continuous phase unwrapping and bisection gives the following nontrivial candidates:
- Adjacent s=-0.331777226175 and 1.420919655745, centers +/-0.704585269657, equivalent by rotation/relabeling, m approximately 0.609244883253.
- Opposite: no root found in the scanned range.
- Triple s=0.799951320020, center approximately -0.536658395671-0.094669064059i, m approximately 0.549583172628.
- No all-four-on-one-branch candidate found; origin-vertex classification excludes the sampled k.

The earlier conversational claim that exhaustive interval arithmetic certified this enumeration is withdrawn. A floating-point grid and numerical bisection are NOT an interval certificate, even with explicit derivative critical points. A full proof still requires enclosures for the exact k, phase-lift values at every relevant critical point, checks for poles/zeros and collision/relabeling degeneracy, rigorous uniform tail bounds, and transversality of the triple transition. In particular the claim N(k,0.58)=1 is a conditional candidate, not an established result. No full odd spiral index or square-free fixed Jordan-domain example is claimed. Approximate exponent for that candidate is p=0.58(1+ik)/(1+k^2).

## 9. Open targets

1. Complete a certified phase enumeration for the real-center k and prove the total crossing index, or find missing compensating configurations.
2. Prove a global index balance for possible odd conformal singularities on one closed Jordan curve, including overlapping caps and nonisolated collapse sets.
3. Formalize the analytic and relative degree steps independently of the supporting algebra. Neither the mod-two model-index discussion nor the numerical scan proves the general conjecture.
