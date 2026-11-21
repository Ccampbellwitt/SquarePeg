# Square Peg Project — Rounds 318–323
## Adaptive chords, sharp corner geometry, and exact winding change without square counts
Date: 2026-10-19

### Scientific scope
The unrestricted Square Peg Conjecture remains open. These are rigorous special-case arguments and a reproducible, exact-rational winding computation. They do not prove the conjecture and do not enumerate inscribed squares. Standard winding-degree and Hugelmeyer's *Inscribed Squares and Relation Avoiding Paths* (arXiv:2301.01340, Lemma 1) underlie the obstruction.

## A. Adaptive safe-loop theorem
Let gamma: S1 -> R2 be a positively oriented Jordan parametrization bounding D, and let delta(t) be any continuous map from S1 to (0,1). Put a=gamma(t), b=gamma(t+delta(t)), c=a+J(b-a), d=b+J(b-a), where J rotates 90 degrees counterclockwise. If at least one of c,d lies in the closure of D for every t, then gamma inscribes a square.

Proof by contradiction: for a square-free curve, the two-point map G(t,u)=(f(c),f(d)), with f negative in D and positive outside, is nonzero everywhere off the diagonal and its restriction to every essential cylinder loop has odd winding (Hugelmeyer). The adaptive section t->(t,t+delta(t)) is essential. But G on this loop avoids the positive-positive quadrant, and thus has winding 0. Contradiction.

More generally any essential closed path of ordered distinct chord endpoints on which G avoids ANY nonempty open ray from the origin gives a square certificate. This is a direct corollary of the same theorem.

## B. Sharp 45-degree corner threshold
Consider an oriented wedge whose local Jordan domain occupies the open angular sector W_theta={re^{i phi}:r>0, 0<phi<theta}, where 0<theta<2pi. Incoming ray is e^{i theta}, outgoing ray is 1. Let a=r e^{i theta}, b=s (r,s>0) and c=a+i(b-a), d=b+i(b-a).

For pi/4 < theta <= pi, with lambda=r, mu=s, simple algebra gives
    Im c = r(sin theta-cos theta)+s,
    Im(e^{-i theta}c)=-r+s cos theta,
    Im d=s-r cos theta,
    Im(e^{-i theta}d)=s(cos theta-sin theta)-r.
For 0<theta<pi, W_theta is the intersection of Im z>0 and Im(e^{-i theta}z)<0. If r>=s and theta>pi/4 then c lies strictly in W_theta. If s>=r then d lies strictly in W_theta. The same conclusion holds at theta=pi/4 when r,s>0, while at endpoints one may have equality.

For pi<theta<2pi, the closed exterior cone is the intersection of Im z<=0 and Im(e^{-i theta}z)>=0. If both c,d belonged to this cone then the inequality for d forces s<=r cos theta and the inequality for c forces r<=s cos theta, impossible for 0<r,s and cos theta<1 (and also impossible if cos theta<=0). Thus at least one c,d belongs to the OPEN interior sector W_theta. This handles all reflex corners.

The threshold is sharp: if theta<pi/4, take a=0 (the corner) and b=s>0 on the outgoing edge. Then c=i s and d=(1+i)s have arguments 90 and 45 degrees, both strictly exterior to W_theta. Even with a slightly before the vertex, they remain exterior.

For every theta>pi/4, the wedge protection is uniformly positive relative to the pair's scale r+s, by continuity/compactness over r/(r+s) in [0,1]. This robustness is potentially applicable to asymptotically wedge-like irregular Jordan boundaries if they have verified local interior-sector containment at the chord scale.

### Polygon corollary
Every simple polygon whose interior angles are all >=45 degrees has some sufficiently small positive boundary-parameter separation for which at least one completed corner of every oriented chord lies in the polygon closure. Proof: compactness and a finite cover by edge interiors and vertex neighborhoods; in each vertex chart use the wedge lemma, and on straight edges the left-completion corners are inside the local halfplane (or near an adjacent vertex, the same wedge argument applies). Hence the adaptive/fixed-separation winding criterion yields an inscribed square without square enumeration.

Conversely, if a polygon has a convex interior angle <45 degrees, then for all sufficiently small positive arc-length separations there is a chord beginning at the sharp vertex with both completion corners strictly outside. Therefore the short-separation complementary-corner TEST (not square existence) has a sharp 45-degree threshold for polygons. Polygons with sharp corners still have squares; this shows that absence of simultaneous exterior escape is too strong to be universal.

## C. Exact rational winding computation: a sharp triangle
Take the counterclockwise triangle P with vertices (0,0), (2,0), (7/4,1). The interior angle at the origin is arctan(4/7)=29.74488... degrees, so the fixed-separation complementary-corner test fails near this corner.

Parametrize its three edges linearly in time, one unit per edge, periodically with period 3. Define the continuous signed boundary function
    f(x,y) = max{-2 y, x+y/4-2, -x+7y/4}.
This f is negative inside P, zero on its boundary, and positive outside.

For a fixed delta in (0,1), set a(t)=gamma(t), b(t)=gamma(t+delta), c=a+J(b-a), d=b+J(b-a), and G_delta(t)=(f(c),f(d)). It is a continuous piecewise-affine loop. Exact rational breakpoints arise from vertex crossings and the finitely many equalities of affine facet functions. Each image segment is therefore known EXACTLY with Fraction arithmetic. Check each segment is nonzero and calculate winding through the signed crossings of a generic ray.

THE RESULTS (verified by the attached exact-rational program):
- delta=1/20: 27 parameter knots, target-plane min squared distance = 256/726025 > 0. Winding = 0. Choose ray y=0, x>0: signed crossings (-1,+1), occurring at t=3/80 and t=1329/445. All four target-plane sign quadrants are visited; in particular there ARE chords with both completed corners outside.
- delta=1/2: 25 parameter knots, target-plane min squared distance = 1/6866 > 0. Winding = +2. Choose ray y=x/11, x>0: signed crossings (-1,+1,+1,+1). All four sign quadrants are visited.
- Each target-plane segment is proven not to contain zero by exact rational testing (plus exact minimal squared norm calculation). No squares were found or counted.

Since G_delta varies continuously with delta and no zero occurs on either of the two endpoint loops, the winding change 0 -> 2 forces G_delta(t)=(0,0) for at least one t and some delta in (1/20,1/2). Therefore the rational triangle has an inscribed square whose first boundary-edge pair has that parameter separation. This is a directly certified existence argument by winding comparison that does NOT enumerate squares.

This is important methodologically: **the old missing-quadrant criterion is NOT NECESSARY for winding zero**. For the sharp triangle at delta=1/20, all four quadrants appear, but two oppositely oriented boundary-contact crossings cancel exactly. We should seek scale-dependent *crossing cancellation*, not insist that simultaneous exterior configurations disappear.

## D. Future target
For a hypothetical square-free Jordan curve, every separation loop has odd wrapping. To rule it out by this methodology, it is enough to find *any* essential loop with even wrapping; missing a quadrant is only one sufficient way. Another path is to show two scales have winding indices of different parity. For a square-free curve that cannot happen. The hard part is finding a geometric mechanism that forces such a winding cancellation or change for arbitrary wild singularities. The polygon wedge calculation clarifies which local features generate exterior excursions, but a global theorem remains unproved.

Source: Hugelmeyer, https://arxiv.org/html/2301.01340v1 , esp. section 2 and Lemma 1.

## E. Round 324 — exterior-episode endpoint-pairing principle
Let G(t)=(F(t),H(t)) be a continuous zero-free map S1->R2. Form the open set U={t:F(t)>0}. For each proper interval component I=(a,b) of U, F(a)=F(b)=0 and H(a),H(b) are nonzero. Define the integer episode index
    E(I)=[sgn H(b)-sgn H(a)]/2.
With transverse zeros and finitely many components, winding(G,0)=sum_I E(I), by counting crossings of the positive horizontal ray: within U, each upward zero of H contributes +1 and each downward zero contributes -1, and their signed sum telescopes to the endpoint sign difference. By uniform approximation or a general ray-crossing argument this extends to arbitrary continuous zero-free G; if U has infinitely many components only finitely many can have nonzero E(I), by uniform continuity of H and compactness of the domain.

SQUARE-EXISTENCE CRITERION (corollary of Hugelmeyer's odd wrapping): If for some boundary-pair separation δ, every connected exterior episode {t: c_δ(t) is outside the Jordan curve} has the second completed corner d_δ on the same side of the Jordan curve at its two endpoints, then the curve contains an inscribed square. This requires no absence of simultaneous exterior escape; all four inside/outside sign types may occur. For any hypothetically square-free Jordan curve, the sum of all episode indices would instead have to be odd for every δ.

Exact triangle with δ=1/20: 4 exterior episodes, endpoint sign pairs (-,-),(-,-),(+,+),(-,-), indices 0,0,0,0 -> winding 0. With δ=1/2: 3 exterior episodes, pairs (-,-),(-,+),(-,+), indices 0,1,1 -> winding 2. All endpoints and signs are exact rational calculations, printed by square_peg_round324_exterior_episodes.py.

This is the geometric principle to investigate next: can Jordan topology, local tangent wedges, or planar accessibility force endpoint signs to pair up at some scale, or force an even change between two scales? Unlike an 'absence of exterior pairs' hypothesis, endpoint pairing tolerates substantial concavity and sharp corner escape. A universal pairing theorem has not been shown, and the general square-peg conjecture remains open.