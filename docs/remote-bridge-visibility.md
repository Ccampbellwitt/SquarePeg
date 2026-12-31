# Remote bridge visibility and local signed ray cuts

**Conditional paper geometry for the outward E ladder.** This extends [ray-color continuation](ray-bridge-continuation.md), not the original Jordan selection.

## 1. Remote bridge starts occupy at most a semicircle

Let p on a Jordan boundary have one arm with all 360° limiting directions. A strict bridge is a segment with distinct boundary ends and open part in the interior. At most one global direction d supports a nontrivial closed radial segment from p by the two-direction barrier. If none exists, every sequence of strict bridges starting at Y→p has length→0 by compactness.

Otherwise the continuous true argument lift Θ_p on K minus p exists by Schoenflies. It takes a constant value α on any radial segment from p in direction d, independently of length by overlap. The angular-cut lemma confines the lift of a sufficiently small connected arm to one interval [α+2πk,α+2π(k+1)]. Full direction coverage requires all of that interval as limiting values.

Take genuine strict bridges [Y_n,Z_n], Y_n≠p on this arm tending to p, lengths≥δ>0. Every limiting direction of these segments supplies a closed radial segment of length≥δ from p, hence directions→d. Take R_n at distance δ/2 along the segment from Y_n. Then R_n→p+(δ/2)d≠p and Θ_p(R_n)→α. The straight subsegment [Y_n,R_n] misses p, so its true angular increment lies strictly between −π and π. Limiting Θ_p(Y_n) lie in [α−π,α+π]. The intersection with the consecutive cut interval has width≤π (empty unless k=0 or −1). Thus starts of uniformly remote strict bridges have a **single closed semicircle** of limiting directions.

A selected family of actual strict bridges whose starting projection covers an entire outgoing tail and whose lengths are uniformly bounded below is impossible at a full-direction point. In any closed lift interval separated from the permitted semicircle, all strict bridge lengths tend uniformly to zero as starts tend to p. Neither this sweep nor uniform remote length follows from ordered double-marker degree. Even connected projection reaching p need not realize its whole tail by shrinking bases and long actual bridges. The [refined germ](refined-same-side-oscillating-germ.md) demonstrates the pointwise obstruction.

## 2. The whole signed charge localizes in an inaccessible direction

Let selected E triangles shrink to p and outward directions d_n→d. If d is inaccessible (no positive segment from p in that direction lies in K), for every δ>0 some 0<t<δ has p+td strictly exterior. For large n the actual point R_n=Q_n+t d_n is exterior. One of the two cyclic arcs between B_n,C_n has parameter diameter→0 (take the short parameter interval, potentially alternating choice). It and its closing chord lie in a shrinking neighborhood of p by inverse and uniform continuity, hence winding about R_n is zero. The other winding is also zero since w=0. Thus J(R_n)=0, T_1(R_n)=U_0(R_n)=1 in the [ladder](ray-ladder.md).

Apply the same clopen hit isolation and threshold calculation on Q_n to R_n. The full wide−1 and narrow+1 masses occur before the clear cut, and both signed suffix masses are zero. Ordered product restricted to long marks before R_n has mass −1 (wide prefix at each selected narrow mark has mass −1); remaining ordered mass is zero. Full-color argument on the prefix also gives an actual strict bridge before the cut. All clearances persist locally in the actual base-ray space.

A compact set of inaccessible directions admits finitely many witness distances t_i<δ with open direction neighborhoods covering the set, persistent for uniformly near bases. Every such ray thus has SOME low prefix of full signed charge, not necessarily a common or continuously chosen cut. At a full-direction point, of m distinct relative rays along an orientation subsequence at most one limiting direction is accessible; the others admit arbitrarily small signed prefix isolators. A fixed clear cut persists on small compact positive base bands in its direction neighborhood. No bound relative to side, globally connected low selection, or bridge pair interpretation follows.

## 3. Local prefix degree does not glue globally

Consider the scalar
$$H(x,t)=(t-(.4+1.2x))((t-.3)^2-.01(x-.4)),$$
on x∈[0,1], t∈[0,2]. Its end signs give fiber degree +1. For x<.4 only A=.4+1.2x is a root with mass +1 and A<1. At x=.4 the double root .3 has mass 0 and A=.88. For x>.4 lower roots B_±=.3±.1√(x−.4) have signs +1,−1, so a cut between them has prefix degree +1 before t=1. Every x has some clear low cutoff of degree +1. Nevertheless roots with t<1 are the A branch restricted to x<.5 and the B pair born at x=.4. They are separated relatively clopen sets and neither projects onto all x. Local prefixes do not glue into one globally selected low companion. This is an abstract scalar counterexample, not Jordan geometry.

## 4. Scope

Lead developed visibility and signed prefix localization; Euclid and Erdős independently reviewed visibility, Erdős reviewed the cut and supplied the scalar obstruction. Original connected sweep and nonmixing remain missing. These are paper results, not a geometric Lean proof or square contact.
