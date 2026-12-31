# Ray-color continuation and the two-direction barrier

**Conditional paper geometry for the actual reverse exterior class q_A=−1, under square exclusion.** This extends the [model-free winding ladder](ray-ladder.md), not the unrestricted initial selection.

## 1. Full colors and open-interior bridges

Use physical ray distance t in [0,L] from Q, with L exceeding the curve diameter. At exterior and boundary points define exterior coordinate k by W_s outside, −W_l at a short hit, W_s at a long hit. A neighborhood of a hit misses the other closed loop, so this is the locally constant exterior coordinate on the entire closed exterior ray set, including tangencies and boundary segments. It is also locally constant there as the actual distinct marked arcs vary.

At strictly interior points write j=W_s. Define full colors N,P: on the closed exterior, N means k≤−1, P means k≥0; in the interior, N means j≤−1, P means j≥1. The remaining G consists exactly of interior points j=0. Near short hits j=k+1 on the interior side, near long hits j=k. Thus N,P are relatively closed and disjoint on the whole positive E base-ray space; compact and separated on each compact positive band. Q is N, and the far endpoint P.

On each ray take b first P and a last N before b. The endpoints belong to Γ (off-boundary integer labels are locally constant), 0<a<b<L, and all of (a,b) lies in G. The interior j=0 and left k≤−1 force a short k=−1, wide Y; at b, j=0 and right k≥0 force long k=0, narrow Z. Thus (Y,Z) is **strictly interior**. Opposite-color gaps have finite signed transition count N-to-P minus P-to-N equal to one: they have length bounded below by color separation and the two colors telescope. This improves pointwise bridge existence but does not establish compact strict bridge selection.

## 2. Actual connected level continuation

On the actual positive base-ray metric space choose the continuous separator
$$f(x,t)=\frac{d((x,t),N)}{d((x,t),N)+d((x,t),P)}.$$
Disjoint relative closedness makes its denominator positive. Use one such separator and restrict it to positive bands. Every point with 0<f<1 is G. For 0<θ<1 the scalar fiber f−θ has degree +1 by its end signs, independently of folds/nontransversality. Fiber multiplication over original compact positive isolators yields a signed degree-carrying **interior** probe. If necessary extend f from the compact actual base-ray space to an ambient box; joint zeros over the original base are unchanged.

For any compact connected actual base continuum X and closed level interval [u,v]⊂(0,1), the compact zero space over connected X×[u,v] contains a component projecting onto every member of the parameter space. Otherwise each component misses some fiber. By compact quasi-component separation it has a clopen neighborhood missing that compact fiber. Take a finite subcover and refine to disjoint clopen pieces. Each piece has locally constant signed scalar fiber degree by compact isolation and continuity, hence degree zero everywhere since it misses one fiber. Additivity contradicts total +1.

Hausdorff subsequential limits of these continua for [ε,1−ε] as ε→0 in the fixed compact base-level-distance space are connected and project onto every base and level. Level 0 points lie in N∩closure(G), hence on Γ (off-boundary labels locally constant); j=0 approaching a boundary N point forces short k=−1, wide Y. Level 1 similarly forces long k=0, narrow Z. This connects the boundary modes with positive size, but the base varies and level probes may lie in same-color gaps. No single-valued graph, fixed-pair interpolation through Q, or bridge endpoint pair is asserted.

## 3. A closed radial segment is an angular cut

Suppose p∈Γ, [p,p+rd]⊂K, with unit d and r>0. An angle lift along either one-sided arm sufficiently near p inside radius r cannot strictly cross arg(d)+2πk. Otherwise choose a compact subarc crossing that value, confined to a narrow sector by last lower and first upper hits (or reverse). The scalar Im((R−p)/d) has degree ±1 there; all zeros are on the positive ray in a compact subinterval of (0,r). Chosen hits and all other curve ray hits are disjoint compact sets by injectivity and clear subarc ends. Choose finitely many disjoint isolating ray intervals with clear endpoints, missing the other hits. Every endpoint is in K off Γ, hence winding 1. The sum of winding differences, equal to the scalar degree of the selected hits, is zero. Contradiction. This also handles tangencies and segments.

With two distinct closed radial segment directions at p, an angle lift on each sufficiently small arm stays in one closed interval between consecutive representatives of the cuts, of width <2π. Neither individual arm has all 360° limiting directions (the union may).

One direction alone is insufficient. For 0<r≤1 take two disjoint embedded radial graphs with angles
$$\theta_+(r)=\pi+(\pi-r)\sin(1/r),\qquad\theta_-(r)=\theta_+(r)/2.$$
They join at the origin; join their unit-circle ends via angle zero. This Jordan domain contains the positive unit radial segment, strictly interior except endpoints, while the plus arm has every limiting direction. Not a square-free example.

## 4. An entire outward half-circle of rays

Normalize A=0,B=1,C=i,Q=1+i. Every ray Q+td, t>0, with unit d=(u,v) and u+v≥0, misses BC and all base marks. The ladder threshold proof is unchanged; initial windings at Q and the far end are independent of d. Every such ray has wide-short degree −1, narrow-long +1, and ordered double-marker −1 with the corresponding oriented H. At Y=(x,y)=Q+td, dot and determinant of B−Y,C−Y are
$$x^2+y^2-x-y=t(u+v)+t^2>0,\qquad 1-x-y=-1-t(u+v)<0.$$
The minor angle is −α with 0<α<π/2; W_l=1 gives 2π−α>270°. The tiny-chord estimate forces wide endpoints to collapse with base, uniformly over this half-circle on the fixed curve. For m distinct fixed relative directions, all actual ordered double-marker pairs on different rays are distinct (Q excluded), giving joint fiber mass (−1)^m and 3+2m distinct true marks at positive size. Direction may also be included in the compact parameter continuum in §2.

Along a shrinking E sequence with base→p, take an orientation subsequence. A genuine closed-domain bridge with remote companion gives a nonzero limiting radial segment in K from p by collapse of its wide endpoint. If a single outgoing arm has every limiting direction, §3 prohibits two distinct such directions. For m fixed distinct relative directions at most one can have an escaping bridge companion on a common convergent subsequence, so at least m−1 bridges collapse in absolute distance. More generally all escaping genuine bridges at a fixed full-direction p can approach at most one global direction; for any fixed δ>0 the angular diameter of directions of actual bridges of length≥δ tends to zero on a convergent shrinking sequence. No relative side bound follows. Degree-selected ordered pairs are not presumed to be bridges.

Two open-interior bridges on distinct rays are disjoint crosscuts, so their short and long endpoint orders are opposite by Jordan alternation. This is pointwise order, not the missing continuation.

## 5. Scope

Lead, Euclid and Erdős independently checked the full-color, strict bridge, level projection and angular cut arguments. Erdős supplied the outward-half-circle refinement and one-ray obstruction. The [fixed-polygon switch](ray-bridge-switch.md) rules out direct connected selection of transition bridges. The existing ladder polygon check covers the earlier closed-domain bridge, not the new continuum proof. All these geometric arguments are paper proofs, not Lean verification.

Next force two distinct escaping ray directions at the original full-direction foot or connect the level continuation to the original I carrier at positive size. Neither follows here. C4/ROOT remain open.
