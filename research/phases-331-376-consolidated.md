# Research phases 331–376: relative collapse obstruction and geometric criteria

Paper-level deductions and conditional strategies. No new Lean verification; the general Square Peg conjecture remains open. This document follows phases 196–330 and consolidates overlapping arguments.

## 331–339: canonical labeling and conditional parity

For cyclically ordered distinct parameters, let g1,...,g4 be their positive successive gaps summing to 1. For 0<η<1/2 the four regions gi>1−η are disjoint. Their closures within the distinct-parameter space also have unique largest gaps. In their cyclic quotient choose the label immediately following that gap. This trivializes the cyclic sign line bundle λ on the collapse region.

The mean parameter μ=t+(3g1+2g2+g3)/4 modulo 1 changes by 1/4 under cyclic shift. The quotient circle coordinate exp(8πiμ) has winding divisible by four on loops confined to the collapse region, since canonical labeling lifts them to closed labeled loops.

CORRECTION to phase 334: adjacent side-length imbalance is identically zero for rhombi. Use Q=(|u|²−|v|²)/(|u|²+|v|²), where opposite vertices are m±u,m±v and u·v=0. Cyclic shift exchanges diagonals and reverses Q. A genuine rhombus loop of odd quotient winding forces a square, but the zero may lie inside collapse. Existence of the required loop is not established.

For a regular loop with finite transverse interface crossings and simple zeros, total zero parity is odd. If the interior collapse contribution is even, the exterior contribution is odd. A localized index is needed for nongeneric zeros. Individual sign-preserving excursions suffice but are not necessary; arbitrary local sign preservation is not established.

Outside the collapse region max gi≤1−η, some pair has circular parameter separation ≥η/2. Otherwise all parameters fit in an arc shorter than η. For injective γ let mγ(a)=min_{d(t,t')≥a}|γ(t)−γ(t')|>0. A square there has side ≥mγ(η/2)/√2. On uniformly εn-close approximations its side is ≥(mγ(η/2)−2εn)/√2. A sequence of such squares with fixed η survives by compactness. This is conditional on finding the exterior zeros.

## 340–348: relative obstruction and normalized blowup

Let Z be the genuine rhombus locus in the cyclic quotient, B its intersection with the closed collapse region, A its complement of the open collapse region, and L=A∩B. Assume Q is nonzero on L. In the canonical trivialization set σ=0 for Q>0 and σ=1 for Q<0. The exact cohomology sequence over F2 contains H⁰(B)→H⁰(L)→H¹(B,L). The relative class O=δ[σ] vanishes precisely when the boundary sign class extends. For finite graph/manifold models this means consistent signs on each component meeting L. For arbitrary wild spaces, singular H⁰ describes path components and does not automatically guarantee continuous sign extension; an appropriate continuous/Čech formulation and hypotheses must be audited.

For a relative path c with endpoints x,y in L, naturality of the pairing gives <O,[c]>=σ(x)+σ(y) mod 2. A trivial absolute bundle does not force O=0: B=[−1,1], L={−1,1}, Q(t)=t has opposite boundary signs and one zero. Thus canonical labeling alone cannot remove collapse contributions.

Normalize r=√(|u|²+|v|²)>0, U=u/r, V=v/r. Then |U|²+|V|²=1, U·V=0 and Q=|U|²−|V|² extends continuously on the compact normalized shape space. Partial diagonal collapse gives Q=±1; total geometric collapse can retain any limiting Q in [−1,1]. For oriented nondegenerate shapes U=cos α e^(iθ), V=sin α i e^(iθ), 0<α<π/2; the endpoints represent degeneracies. Q=cos 2α. The normalized shape space permits sign transitions; geometry of the curve must supply additional restrictions.

For collapsing configurations, recenter at a vertex and rescale by r. The normalized vertices are bounded and have subsequential limits. A locally convergent closed-set blowup, when taken, contains these limiting vertices (one may extract via distance functions with a fixed base point). No assertion that the limit is a Jordan curve, or that all normalized shapes are realizable on a particular curve.

## 349–357: sharp strip inequality

Let A=|u|, B=|v|, r=√(A²+B²) (the rhombus side). If the vertices fit in an affine strip of half-width b with unit normal n, opposite pairs imply |n·u|,|n·v|≤b. For A,B>0 orthogonality gives (n·u)²/A²+(n·v)²/B²=1. Therefore b≥AB/r, sharp by choosing n with absolute projections onto the unit diagonal directions B/r and A/r, and centering the strip at m. Degenerate cases follow directly. Equivalently 4b²≥r²(1−Q²). If b/r≤κ<1/2, |Q|≥√(1−4κ²)>0. A connected canonically labeled family satisfying this uniform bound cannot change imbalance sign, even if the strip orientations vary.

Define βΓ(p,R)=inf over affine lines ℓ of sup_{x∈Γ∩closed B(p,R)} dist(x,ℓ)/R. All rhombus vertices are within 2r of any vertex p. Taking the infimum over lines yields |Q|≥√(1−16β²) when β≤1/4 at (p,2r). Uniform small-scale β strictly below 1/4 excludes sufficiently small squares on that curve and gives sign preservation for small rhombi. Transfer to approximations requires control on their flatness or resolution; it is not automatic under uniform convergence.

For approximating squares of side s with uniform parameter error ε, transferred vertices have width ≥s−2ε in every direction. They lie in the closed ball centered at a transferred vertex of radius R=√2s+2ε. Hence βΓ(p,R)≥(s/2−ε)/R. For s→0 and ε/s→0 the lower limit is ≥1/(2√2). The required relative error control is unproved in general.

## 358–367: length and refinement energy

For a rectifiable curve and a cyclically ordered rhombus on a short arc I from p0 through p1,p2 to p3, L(I)≥3r while |p3−p0|=r. Thus length excess E(I)=L(I)−|p3−p0|≥2r. A uniform local chord-arc constant K<3 excludes such localized rhombi. For disjoint arcs, Σrj≤Ltotal/3. Length excess is superadditive under consecutive subdivision by the triangle inequality; disjoint rhombus arcs contained in I satisfy 2Σrj≤E(I). Nested arcs cannot be charged this way without double counting.

For nested partitions let Pn be the sum of chord lengths. Pn increases to Ltotal if mesh tends to zero. The increments telescope, Σ(Pn+1−Pn)≤Ltotal−P0. Inserting p1,p2 into a previously unrefined interval with endpoints p0,p3 increases polygonal length by exactly 2r. Independent charges would bound the sum of scales, but independence is not automatic and geometrically decreasing scales are summable. No topological nonsummability theorem is known. Normalized excess E(I)/|p3−p0|≥2 is scale invariant but no finite unweighted budget follows.

## 368–373: tangent variance and exceptional sets

Use an arc-length parametrization γ:[0,L]→Γ, periodically extended for arcs crossing the seam. T=γ' exists almost everywhere and |T|=1. For interval I of length ℓ, T_I=(γ(b)−γ(a))/ℓ. Expanding the square gives
V(I)=ℓ⁻¹∫_I |T−T_I|²=1−|γ(b)−γ(a)|²/ℓ².
A localized cyclic rhombus gives V(I)≥8/9.

Lebesgue differentiation over shrinking intervals containing t gives V(I)→0 at almost every t. Thus the set of parameters belonging to arbitrarily short rhombus-bearing intervals is null. For δ>0 let Eδ be the union of all such closed intervals of length ≤δ. These sets are Lebesgue measurable: a union of nondegenerate intervals differs from the union of their interiors only by a subset of endpoints of components of that open union, which is countable. They decrease with δ, and continuity of finite measure from above gives |Eδ|→0. This does NOT imply that the accumulation points of the intervals' centers form a null set; intervals approaching t without containing t are not controlled by this argument.

For dyadic partitions let Tn be the conditional mean of T on each cell. Orthogonality gives ∫|Tn+1|²=∫|Tn|²+∫|Tn+1−Tn|². The increments sum to L−∫|T0|²≤L by L² convergence. For a dyadic cell I at level n the tail energy restricted to I equals ∫_I|T−T_I|². If I is exactly a rhombus-bearing interval as above, the tail is ≥8|I|/9. No claim that arbitrary rhombus arcs coincide with dyadic cells. Null measure does not imply topological removability; a sign reversal may concentrate at a single parameter.

## 374–376: bounded turning and combined obstruction

For any subarc I with distinct endpoints define its diameter-to-chord ratio D(I)=diam γ(I)/|γ(b)−γ(a)|, meaningful without rectifiability. A cyclic rhombus whose first and last vertices are the arc endpoints has diameter 2max(A,B), so
D(I)≥√(2(1+|Q|)).
A uniform local bounded-turning constant K<√2 excludes localized cyclic rhombi. If √2≤K≤2 then |Q|≤K²/2−1. For K≥2 this bound is vacuous. This condition alone is a local exclusion, not a general square existence theorem.

Combining with the strip inequality yields, for √2≤K≤2,
b/r ≥ (K/4)√(4−K²).
Indeed 4(b/r)²≥1−Q²≥1−(K²/2−1)²=K²(4−K²)/4. If a uniform upper bound on b/r is strictly below this threshold, localized rhombi satisfying both hypotheses are excluded. No finite-length or tangent assumption is needed. Both geometric hypotheses must apply to the same configurations.

## Open obligations and formalization candidates

- Construct an essential rhombus loop or suitable relative cycle on approximants; establish its nonzero index.
- Exclude odd relative collapse contributions, including wild loci and exceptional parameters. Absolute triviality and measure zero are insufficient.
- Transfer local geometric restrictions uniformly to approximants, or establish relative error control.
- Extend beyond rectifiable or uniformly controlled classes without assuming universal bounded turning.
- Candidate Lean algebra: normalized diagonal imbalance, sharp strip inequality, diameter-to-chord bound and combined inequality. Tangent-energy and relative cohomology arguments need separate analytic/topological formalization.

No new Lean files are included. The main unresolved noncollapse step remains unresolved; this is a consolidation, not a novelty or general proof claim.
