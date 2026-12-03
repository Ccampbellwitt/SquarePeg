# Radial signed area, boundary winding transfer, and four-arc square crossings

Date: 2026-12-02. This note collects the recent direct geometric proof attempt. It is independent of the pending graded Floer PR #145, and builds on verified main after #144. The Square Peg conjecture remains open in this note. No novelty claim is made for the sufficient conditions.

## 1. Published input and reduction

Asano and Ike, [The rectifiable rectangular peg problem, arXiv:2412.21057v3, Theorem 1.1](https://arxiv.org/html/2412.21057v3), prove that a uniformly convergent sequence of smooth Jordan parametrizations with normalized Liouville primitives converging locally uniformly on the real parameter line has a limiting Jordan curve admitting every prescribed theta-rectangle, 0<theta<pi. Their [Liouville regular Jordan curves, arXiv:2609.11598](https://arxiv.org/abs/2609.11598) studies additional sufficient conditions, including uniformly vanishing conformal radial-tail length. We use the former theorem as an external input, not a Lean theorem. See also their Remark 5.5 for the positive-measure case. For the intrinsic length comparison below, use the classical Gehring–Hayman inequality in simply connected planar domains (e.g. Bishop, [Complex Analysis, Theorem 1.4.2](https://www.math.stonybrook.edu/~bishop/classes/math627/S22/CF_chap1.pdf)). No unreviewed spiral-square claim is needed.

If a compact Jordan curve Gamma has positive planar measure, continuity of translations of its indicator in L1 gives positive measure of Gamma intersect (Gamma-h) intersect (Gamma-ih) intersect (Gamma-h-ih) for all sufficiently small positive h. Thus Gamma contains an axis-aligned square of side h. Assume henceforth the hypothetical counterexample has zero planar measure.

Let phi:D->Omega be the conformal map to the bounded Jordan interior, extended homeomorphically to the closed disk. Write gamma_r(t)=phi(r exp(it)), p_t=phi(exp(it)), A_r=area(phi(rD)), A=area(Omega), E(r)=integral_{r<|z|<1}|phi'|². Then gamma_r->gamma uniformly, A_r->A and E(r)->0. All squares on gamma_r must have radii tending uniformly to zero if Gamma is square-free, by compactness of the vertex configurations. This does not require that each smooth curve have finitely many squares.

The symmetric primitive S_r(t)=1/2 integral_0^t Im(conj(gamma_r) gamma_r') differs from the Liouville convention by sign and an exact differential; uniform convergence of normalized S_r on [0,2pi], together with A_r->A, implies the needed convergence on compact real parameter intervals. The actual area condition in the external theorem is not replaced by a Floer hypothesis.

## 2. Exact radial signed-area criterion

Define the centered radial integral

 J_{r,s}(t)=1/2 integral_r^s Im(conj(phi(u exp(it))-p_t) partial_u phi(u exp(it))) du.

Take r,s<1 and apply Green's theorem to the image of the annular sector from direction 0 to t. Its area lies between 0 and E(r). The difference S_s(t)-S_r(t) equals a signed difference of the two radial primitive integrals up to that sector area. Centering the radial integrals at p_t and p_0 adds endpoint terms of size O(sup_t |phi(s exp(it))-phi(r exp(it))|), uniformly vanishing. Choose the reference ray at t=0 with finite Euclidean radial length: Fubini and Cauchy–Schwarz on [1/2,1] show that almost every direction has this property, and the initial compact segment is smooth. Its tail contribution tends to zero. Therefore

 S_r uniformly Cauchy as r->1 iff sup_{r<s<1,t}|J_{r,s}(t)|->0.

In the reverse direction, use the same sector formula with the vanishing reference-ray integral. All statements concern ordinary smooth integrals with r,s<1; no boundary differentiability is assumed.

**Dyadic criterion.** Put r_j=1-2^-j, x_j(t)=phi(r_j exp(it))-p_t, L_j(t)=length(phi([r_j,r_{j+1}] exp(it))). Koebe distortion on a fixed hyperbolic-scale segment and the area theorem for the injective phi give L_j²<=C times the area of the image of the disk centered at r_j exp(it) with radius 2^-j/8. The disks are disjoint along each ray, and for j>=N they lie in |z|>1-(9/8)2^-N. Thus uniformly in t,

 sum_{j>=N} L_j(t)² <= C E(1-(9/8)2^-N).

The difference between the centered integral on a segment and its chord integral is O(L_j²): subtract the segment's initial point, bound the remaining displacement by its length, and note that the endpoint correction is the same on the arc and chord. Therefore the signed-area tail differs from (1/2)sum Im(conj(x_j)x_{j+1}) by an error tending uniformly to zero. If B=sup_t sum_j |x_j(t)|² is finite, Cauchy–Schwarz bounds the sum from N to M-1 by sqrt(B C E(1-(9/8)2^-N)), since x_{j+1}-x_j has norm <=L_j. Partial end segments are bounded by the product of the uniformly small centered radius and their length (the latter bounded by L_j). The radial criterion follows. Consequently this uniform radial squared-displacement condition implies every prescribed rectangle, by Theorem 1.1 above.

For arbitrary sequences, vanishing squared increments do not suffice: x_j=j^-1/8 exp(i sqrt(j)) tends to zero and has summable squared increments (O(j^-5/4)); Im(conj(x_j)x_{j+1})~(1/2)j^-3/4 is not summable. This is a scalar countermodel, not an assertion that this sequence is sampled from a conformal Jordan map.

## 3. Intrinsic length and boundary intersection complexity

Let alpha be a radial segment contained in B(p,delta), with centered defect |J|>=eps>0. Then |J|<=delta L/2, so L>=2eps/delta. Radial segments map to hyperbolic geodesics. By Gehring–Hayman, every rectifiable competing path in Omega between its endpoints has length >=2eps/(C delta), despite endpoint separation <=2delta.

Let I be the diameter chord of the containing disk along the line through the two endpoints (more precisely the intersection of that line with the disk, of length <=2delta). Assume the compact alpha meets m<infinity distinct connected components of I intersect Omega; the infinite case gives no finite count bound. Use the first and last visit to each component. Each pair lies in the component, and their straight connecting segment lies in Omega. For each component the geodesic subsegment between visits has length <=C times its component length. The union of these parameter intervals therefore has total image length <=2C delta; overlapping intervals do not increase the bound. Their complement has at most m-1 open intervals, because the initial and final parameter values belong to the union. Each complementary excursion has endpoints on I and interior disjoint from the line: any visit to I would belong to a covered interval. Its closure by the straight chord is a simple loop within the disk (the conformal arc is injective). Its signed area has absolute value <=pi delta². Center at a point of I within the disk; the chord integrals then vanish. The union contributes at most 2C delta², because the distance from the new center is <=2delta; changing centers contributes <=delta² by choosing the closest point of the line to p. Thus

 |J| <= (1+2C+pi(m-1)) delta²,
 m >= 1+eps/(pi delta²)-(1+2C)/pi.

Excursion loops on the same side of I with intersecting interiors have nested interiors, since the disjoint excursions cannot have alternating endpoints on the line. Signed multiplicity w(q) of their regions satisfies |integral w|>=eps-(1+2C)delta². Averaging gives points with |w(q)|>=eps/(pi delta²)-(1+2C)/pi up to arbitrarily small slack. A large signed multiplicity forces many overlapping regions of one orientation; those containing a point off the line are on its same side and nested. This is a statement about interior geodesic excursions, not about actual boundary strands forming circular annuli.

Let N_Gamma(delta) be the supremum of the number of connected interior components of line segments of length <=2delta, allowing infinity. If delta² N_Gamma(delta)->0, the finite intersection estimate implies uniform vanishing radial signed-area tails and Theorem 1.1 yields rectangles. This is a sufficient condition only; for many irregular curves the supremum is infinite. The next section gives a stronger transfer without relying on a finite line-intersection count.

## 4. Transfer winding to the boundary by harmonic argument

Close a radial segment alpha in B(p,delta) by the chord from its terminal to initial point, obtaining the piecewise smooth closed curve C. The chord's centered area contribution is at most delta²/2. The winding-number Green identity gives

 integral_{B(p,delta)} |wind(C,q)| dq >= |J(alpha)|-delta²/2.

The exceptional set consisting of the curve C and Gamma has zero measure (we are in the zero-measure boundary case). For q outside it, construct the nonvanishing continuous function g on the closed disk, holomorphic inside:
- if q in Omega, g(z)=(phi(z)-q)/(z-zeta) with zeta=phi^-1(q) and its removable value phi'(zeta);
- if q outside closure(Omega), g(z)=phi(z)-q.
It has a continuous logarithm, holomorphic inside, because the closed disk is contractible and the function nonvanishing. H_q=Im log g is harmonic and its maximum/minimum occur on S^1. Along the radial parameter segment, the removed factor z-zeta, when present, has argument variation of magnitude <=pi because the segment misses its zero. Along the physical closing chord the argument change about q is likewise <=pi. Hence

 2pi |wind(C,q)| <= osc(H_q)+2pi.

Define W_Gamma(q) as the supremum of absolute unwrapped argument change along oriented boundary parameter subintervals of length <=2pi; it is independent of lift choice and parametrization up to orientation. The removed factor on S^1 has a strictly increasing argument over a full circuit with total increase 2pi (derivative Re(e^{it}/(e^{it}-zeta))>0). Thus osc(H_q)<=W_Gamma(q)+2pi. Combining,

 W_Gamma(q)>=2pi|wind(C,q)|-4pi.

The function W_Gamma is measurable: on the complement of Gamma it is locally continuous, since the argument difference for a small change of q has a uniformly small principal-argument correction along the entire compact curve, and the supremum of excursion magnitudes changes by at most twice that correction. Extend it by zero on Gamma for integration. We obtain

 integral_{B(p,delta)} W_Gamma(q) dq >= 2pi |J(alpha)|-(pi+4pi²)delta².

This is the central new winding-transfer estimate. It also gives points off both curves where W_Gamma(q)>=2eps/delta²-1-4pi with arbitrary small slack, when |J|>=eps. If defects persist along radial segments contained in disks with radii delta_n->0 centered at p_n->p_* in Gamma, the winding integral on those disks is bounded below by a positive constant. Local L1 near p_* is impossible by absolute continuity of the Lebesgue integral. The disks can always be chosen with radii going to zero for tails with r->1, by uniform continuity of phi.

Localization of angular excursion: for any fixed small parameter neighborhood of p_*, its complementary compact arc is separated from p_*. Argument variation about q_n on that complementary arc is uniformly bounded, by comparison to the continuous lift about p_*. Decompose any excursion of length <=2pi into at most three pieces on the neighborhood and complement; this bounds the full excursion by a constant plus at most two times the neighborhood excursion. Therefore unbounded W_Gamma(q_n) forces unbounded excursion on every fixed neighborhood. Diagonal extraction gives subarcs shrinking in diameter with unbounded winding about nearby points q_n. This does not ensure monotone angle or radius, nor winding about the limit point itself.

**Sufficient condition.** If W_Gamma belongs to L1_loc off the zero-measure boundary, extended by zero across it, the above concentration is impossible. The radial signed-area criterion gives uniform Liouville primitive convergence and Asano–Ike Theorem 1.1 supplies every prescribed rectangle. For a hypothetical square-free Jordan curve there must consequently be a point p_* at which W_Gamma is not integrable in any neighborhood. The converse implication "nonintegrable maximal angular excursion implies square" remains open here. No need to assert Liouville regularity for all Jordan curves.

## 5. Four-arc crossing criterion (paper-level Poincare–Miranda)

Normalize a reference square to vertices R,iR,-R,-iR with R>0. Four independently parametrized continuous arcs on Gamma have coordinates

 z1=R+x1+i a,
 z2=-b+i(R+x2),
 z3=-R-x3-i c,
 z4=u-i(R+d).

All variables are real functions of their respective arc parameter. Assume throughout the first three arcs |x_j|<=eps with 0<=eps<R. Their tangential coordinates a,b,c start <=-h and end >=h, h>2eps. Throughout the fourth arc |u|<h-2eps, and d starts <-3eps and ends >3eps. No monotonicity is required. Parametrize each arc on [0,1] in the designated direction.

The exact square equations z1+z3=z2+z4, z2-z4=i(z1-z3) are equivalent to the four real equations

 F1=a+x1-x2-u=0,
 F2=b+x1-x3-u=0,
 F3=c-x3+x2-u=0,
 F4=d+x2-x1-x3=0.

This equivalence follows by linear elimination; it is formalized directly in Lean. On each lower parameter face of [0,1]^4 the corresponding F_i is strictly negative, and on each upper face it is strictly positive: the first three perturbations are bounded by 2eps+|u|<h, and the fourth by 3eps. Poincare–Miranda supplies a simultaneous zero (equivalently, apply Brouwer to the coordinatewise clamping map t -> clamp(t - F(t)) on the cube; the face signs preclude fixed points on its boundary, and at an interior fixed point F=0). Since the real part of z1-z3 is >=2(R-eps)>0, this is a nondegenerate square. Equal midpoint and perpendicular equal-length diagonals give four distinct vertices. No differentiability or order assumption on the original Jordan parametrization is used.

Annular sector application: suppose three arc portions cross the angular sectors of half-width alpha (0<alpha<pi/2) about R,iR,-R, staying in radii [R-w,R+w], with 0<=w<R. Their tangential coordinate endpoints have magnitudes >=(R-w)sin(alpha); radial errors are <=w+R(1-cos(alpha)), since |r cos(t)-R| <= |r-R||cos(t)|+R(1-cos(t)). Choose h<=(R-w)sin(alpha), eps>=w+R(1-cos(alpha)), and h>2eps, eps<R. Then any fourth arc crossing the radial coordinate d from <-3eps to >3eps in the tangential corridor |u|<h-2eps forces a square. The example w=.01R, alpha=.12, h=.10R, eps=.02R satisfies the margins (elementary numerical bounds, not Lean-verified). Square avoidance forbids this specific fourth crossing. Gradual radial migration or noncircular layers need not produce these arcs; no extraction theorem is asserted.

## 6. Remaining gap and scope

A complete proof via this route would follow from either (i) every square-free Jordan curve has locally integrable W_Gamma, or (ii) every nonintegrable winding concentration supplies the four-arc configuration or another independently square-forcing pattern. Neither is established. Large winding alone and counting line crossings do not suffice. No appeal to preliminary AI-generated spiral results is made. In particular the argument cannot assume monotone polar winding, a uniform annular crossing pattern, or a uniform lower bound on square radii. The earlier Floer algebra remains an independent conditional route; a vanishing limiting spectral slope is not a contradiction to positive total angular variation.

Lean module SquarePeg/WindingTransferCrossing.lean verifies 18 supporting real-algebra statements, notably the exact square-equation equivalence, strict face signs, noncollapse, perpendicular/equal diagonals and scalar winding/area bounds. It does not formalize the Poincare–Miranda theorem, conformal mapping, harmonic maximum principle, winding-number Green formula, measure-theoretic integration or the external Liouville theorem. Their application is a paper-level argument. No new axioms or admitted proofs are intended; compilation and axiom audit pending.
