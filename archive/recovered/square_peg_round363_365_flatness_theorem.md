# Square Peg Conjecture — Rounds 363–365: chord-synchronous beta-flatness and winding

**Status:** Self-contained planar geometry combined with Hugelmeyer's established odd bad-wrapping-number theorem (arXiv:2301.01340, Lemma 1). This is a sufficient criterion for inscribed squares, **not** a proof for arbitrary Jordan curves; no claim of priority over existing literature.

## 1. Beta number and chord synchronization

For a Jordan curve C and x in C, define

\[\beta_C(x,r):=\frac1r\inf_{\ell\ \mathrm{line}}\max\{\operatorname{dist}(z,\ell):z\in C\cap \overline B(x,r)\}.\]

Let gamma:R/Z -> C be a counterclockwise embedding, and fix delta in (0,1). Define

\[a(t)=\gamma(t),\quad b(t)=\gamma(t+\delta),\quad s(t)=|b(t)-a(t)|>0.\]

**Theorem (single-corner beta criterion).** If

\[\max_{t\in R/Z}\beta_C(a(t),s(t))< \frac1{2\sqrt2},\]

then C contains an inscribed square. In fact it suffices that the inequality hold for *some* continuous once-around chord pairing b(t)=gamma(t+delta(t)) with 0<delta(t)<1.

Proof. Construct the first completed corner

\[c(t)=a(t)+J(b(t)-a(t)),\quad J(x,y)=(-y,x).\]

If c(t) belonged to C, then the triple a,b,c would be vertices of a right-isosceles triangle with legs of length s, all lying in C cap Bbar(a,s). This triangle has minimum width exactly s/sqrt(2): minimum triangle width is its smallest altitude, attained perpendicular to its longest (hypotenuse) side. Every strip that contains all three vertices has width >=s/sqrt2, hence every line has max distance to at least one vertex >=s/(2sqrt2). Consequently beta_C(a,s)>=1/(2sqrt2), contradiction. So c(t) lies in the complement of C for every t. By connectedness of S1, the signed defining function f(c(t)) is never 0 and has constant sign. For the two-point square-completion map

\[G(t)=(f(c(t)),f(d(t))),\quad d(t)=b(t)+J(b(t)-a(t)),\]

its image lies inside a single open half-plane and has winding 0 about the origin. If C were square-free, Hugelmeyer's Lemma 1 would force odd winding for every once-around loop in the ordered-pair cylinder. Contradiction.

Remarks: a zero G(t) would represent an actual nondegenerate square, as delta !=0 and gamma injective. The opposite corner d does **not** need to be tracked for our criterion. Only the first completed corner must stay off the boundary; it may consistently stay inside or consistently stay outside. We do not need to locate a square or enumerate any roots.

## 2. Necessary multiscale roughness for a hypothetical square-free curve

Taking the contrapositive: if C is square-free, for **every fixed** delta in (0,1) there must exist some base point t with

\[\boxed{\beta_C\big(\gamma(t),|\gamma(t+\delta)-\gamma(t)|\big)\ge\frac1{2\sqrt2}.}\]

And the same assertion holds for continuous adaptive once-around chord pairings. This is a definite, scale-synchronous geometric obstruction. It does not say the entire curve must be rough at every location or every scale. It says *every complete chord pairing must meet one quantitatively nonflat neighborhood.*

## 3. Uniform small-scale corollary

If there are r0>0 and beta0<1/(2sqrt2) such that beta_C(x,r)<=beta0 for all x in C and 0<r<=r0, then uniform continuity of gamma supplies delta with 0<s(t)<r0 for all t, and the theorem applies. This is a small-Reifenberg-flatness sufficient condition; it is stronger than just assuming a tangent exists at individual points, but weaker/different than demanding positive reach or a finite bound on curvature. No regularity or p-variation is assumed.

## 4. Exactness of the triangular constant

The right triangle a=(0,0), b=(1,0), c=(0,1) has altitudes 1,1,1/sqrt2. The smallest containing strip width is 1/sqrt2. The line x+y=1/2 has distances 1/(2sqrt2) from each of its three vertices and therefore attains the optimal three-point constant. The constant is sharp for *this three-point local strip argument*, not claimed sharp for the existence theorem.

## 5. Testing on corners and the microscopic-tooth stress example

For an 18-sided regular polygon, the exterior turning angle is 2pi/18=20 degrees. On sufficiently small centered balls meeting at most two adjacent edges, choose the supporting line of the edge containing the ball center. When a ball also meets the neighboring edge, the point on that edge is at most r from the corner (since the interior angle is obtuse); its perpendicular distance to the first edge's line is at most r sin(20 degrees). Hence beta<=sin(20 degrees)=0.34202014...<0.35355339. A sufficiently small parameter shift delta therefore satisfies the theorem. The argument generalizes to regular N-gons with N>=18 by this convenient sufficient estimate. Polygons were already known to inscribe squares.

For the previous tiny-square teeth at x_n=2^-n, h_n=2^(-n^2), take the directed chord a_n=(x_n+h_n,0), b_n=(x_n,0) of length s_n=h_n. Its first completed corner is c_n=(x_n+h_n,-h_n), on the boundary. Thus beta_C(a_n,s_n)>=1/(2sqrt2) for **every n**, even though dist(C,W)=o(|z|^m) for all m at the corner. The beta quantity correctly detects the hidden geometry at the square's own scale; mere convergence to a tangent wedge does not.

## 6. Remaining hard step

The condition is sufficient, not universal. To solve the unrestricted conjecture by this method we would have to show that every Jordan curve either has one complete chord pairing with beta strictly below 1/(2sqrt2), **or** can be handled by some second geometric/topological mechanism (e.g. even winding from pairing of exterior episodes). Square-containing rough curves may fail the beta condition at many scales, so local roughness alone does not imply a counterexample.

The known theorem used in step 1 is Cole Hugelmeyer, *Inscribed squares and relation avoiding paths* (2023), https://arxiv.org/html/2301.01340 (Section 2, Lemma 1). The unrestricted Jordan case remains open as of October 2026; see Xiangfei Li and Yichen Pan, arXiv:2609.04918, for the finite-p-variation p<2 result.

## 7. Two-polarity triangle-contact obstruction (stronger consequence)

Assume for contradiction that C is square-free. For any fixed nonzero parameter separation delta, the map G_delta(t) of Section 1 has odd winding, so it meets *each* of the two rays {(0,y):y>0} and {(0,y):y<0} of the target plane. Therefore there are two base parameters t_plus,t_minus such that

\[c(t_+)\in C,\quad d(t_+)\in \mathrm{Ext}(C),\]
\[c(t_-)\in C,\quad d(t_-)\in \mathrm{Int}(C).\]

The first three corners (a,b,c) form an inscribed right-isosceles **triangle**, with the prospective fourth square corner on opposite sides in the two cases. No search or count of inscribed squares is involved. Each triangle contact individually certifies

\[\beta_C(a(t_\pm),s(t_\pm))\ge1/(2\sqrt2).\]

The same applies with c and d interchanged, by intersecting the positive and negative horizontal target rays. This gives a *two-polarity multiscale nonflatness condition* necessary for a square-free curve: at **every** fixed parameter scale delta, there must be these two opposite types of exact three-point contact.

A priori the two contacts may occur at different spatial locations and scales. To derive a contradiction one would need a new theorem controlling their existence/geometry simultaneously for at least one delta. A curve can contain many squares yet still fail the beta criterion; failure of this criterion is not evidence of square-freeness.

As delta_n -> 0, the uniform continuity of gamma implies the chord sizes at t_plus(n),t_minus(n) tend to zero. Compactness allows subsequential limiting base points on C at which the corresponding nonflat neighborhoods accumulate. If the curve has only one location at which such scale-matched nonflatness can accumulate, both contact polarities would have to concentrate there. This converts the earlier abstract singularity-parity discussion into two concrete, opposed three-point geometric contacts, but does not itself rule them out.

## 8. Localized polarity criterion: allowing uncontrolled rough patches

Fix delta and put c(t)=a(t)+J(b(t)-a(t)), d(t)=b(t)+J(b(t)-a(t)). Define the nonflat starting set

\[S_\delta=\{t:\beta_C(a(t),s(t))\ge1/(2\sqrt2)\}.\]

**Proposition (rough-locus one-polarity criterion).** If, for every t in S_delta, the second completed corner d(t) always belongs to the *same* one of the two closed regions (the bounded Jordan domain or its exterior including boundary), then C contains an inscribed square.

Proof by contradiction: suppose square-free. By Section 7, there exist t_plus,t_minus with c on C and d respectively strictly outside and strictly inside. Both base parameters must lie in S_delta by the exact triangle-width bound. The one-polarity hypothesis forbids this. Equivalently, the target loop would omit one vertical half-ray and have winding 0. Contradiction. This criterion permits S_delta to be highly nonempty and wild; it controls only the polarity of d above the geometrically rough basepoints.

A practical future direction is therefore to seek a chord separation delta where all high-beta patches have the same fourth-corner polarity. This unifies locally flat regions, where c can never touch, with arbitrarily rough pieces, where c can touch but their remaining-corner status might be geometrically constrained. No universal mechanism guaranteeing such a delta is currently known.