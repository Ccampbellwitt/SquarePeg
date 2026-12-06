# Endpoint-charged pocket forests and the cubic bottleneck criterion

Status: paper-level topology and analysis, with supporting scalar Lean lemmas only. This note builds on PR165 (integrated winding criterion and pocket decomposition), PR167 (nested winding strips), and the post-170 exploration. No claim that the general conjecture is proved or that the topological theorem has been formalized. The endpoint localization below strengthens the earlier logarithmic tubular estimate.

## 1. Setup and audit

Use a sufficiently short genuine parameter arc I from a to b, chord C=[a,b], length ell, oriented chord-closed loop L. Assume Gamma is planar-null (positive area gives a square by translation continuity). As in PR165, the components of C minus Gamma are proper crosscuts in either complementary Jordan domain (use the sphere for the exterior). Root at fixed interior/exterior references away from I. For short chords, the smaller boundary arc of every crosscut is small by inverse uniform continuity; it and the gap close a bounded pocket away from the references. Pockets are laminar in each domain and opposite-domain interiors disjoint. Write D for the supremum of pocket diameters; D tends to zero with ell. The signed unit-jump decomposition of PR165 gives wind(L,q)=sum sigma_j over pockets containing q, for q off Gamma and C. For each fixed q only finitely many crosscuts separate the reference from q: take a polygonal path in its domain transverse to the chord, with finitely many intersections.

The signed contribution sigma_j is the direction-dependent jump across the oriented chord when crossing the gap into its rooted pocket. On each domain the nesting order of pockets containing q is the order in which any simplified reference-to-q path enters them.

## 2. Chord avoidance and endpoint charge

A reference-to-q polygonal path can be chosen transverse to C with finitely many crossings. Remove a pair of consecutive crossings of the same crosscut (consecutive in the list for that crosscut), replacing the intervening excursion and tiny entrance/exit pieces by a path on the original side in a thin parallel neighborhood of the compact subsegment of the open gap between the two intersections. Such a neighborhood lies in the same domain, and the replacement avoids C. This decreases the total number of intersections. Iterate until each gap is crossed at most once. Since a crosscut separates its domain, exactly the separating gaps remain. This argument does not require simplicity of the reference-to-q path.

For consecutive separating pockets P_j strictly containing P_(j+1), the path between their gaps is in S_j=P_j minus closure(P_(j+1)), with endpoints on the gaps, avoiding C elsewhere. If their signed contributions agree, the path leaves the first gap and approaches the second from opposite sides of C. The function (x-a)/(x-b) maps the complement of C away from the negative real axis; its principal argument approaches opposite values +/-pi at the path endpoints. Thus its argument increment is +/-2pi. The separate increments about a and b are integer multiples of 2pi, since the endpoints lie between a and b on the line. Their integers satisfy m_a-m_b=+/-1. At least one is nonzero.

Exclude strips whose closure contains a or b: along the chain the small pocket boundary arcs are nested parameter intervals avoiding the same distant basepoint, and the two difference intervals of successive pockets have disjoint interiors. Each endpoint belongs to at most two nondegenerate consecutive differences, and can be incident to at most one open chord gap at that chord endpoint. Consequently at most four exceptional strips suffice. In particular no argument lift about a or b is invoked on a strip containing that endpoint. If adjacent gaps share an endpoint, the difference region is still a Jordan disk with one genuine side degenerate: the two collinear gaps meet at that point and the other genuine arc joins their remaining endpoints. If neither a nor b belongs to its closure, the two caps have identical lifted arguments about either endpoint by continuity at the shared point. It cannot give a nonzero charge. All nonexceptional charged strips therefore have two genuine nondegenerate sides and disjoint caps.

For a nonexceptional charged strip, choose one endpoint c in {a,b} with m_c nonzero. Its closure is a Jordan disk avoiding c, so the argument about c has a real-valued lift, constant on each cap with difference 2pi m_c. The rectangle level-set crossing lemma (opposite signs on the cap sides) supplies a connected zero set between the other two sides at each intermediate lifted angle. It lies on a ray, hence contains a genuine radial crosscut joining the sides and with interior in the strip. The endpoints enclose the inner pocket arc on one boundary interval; the other contains the complement of the outer small arc. In the small-arc setting the latter has diameter larger than D, and the former has diameter at least the diameter of the inner pocket (a Jordan domain lies in the convex hull of its genuine arc and straight cap, and the cap is in that convex hull). Thus if both pocket diameters are in [s,2s], each such crosscut has length at least delta_Gamma(s). Polar Fubini with the argument lift, counting distinct lifted rays separately (disjoint radial pieces), yields
  2pi |m_c| delta_Gamma(s) <= integral_(S_j) 1/|x-c| dA.
In particular each charged transition costs at least 2pi delta_Gamma(s).

## 3. Signed forest estimate, with endpoint localization

A finite sign sequence has at least |sum sigma|-1 equal-sign adjacencies (an alternating run has signed sum of magnitude at most one; split at equal adjacencies). In a consecutive scale block [s,2s] of a nested chain, after removing at most four exceptional strips, there are at least |W_s(q)|-5 charged transitions, where W_s is the sum of signs of pockets at that scale. If P is the maximal scale pocket containing q, the disjoint charged strips are contained in P.

NEW refinement: the closed path formed by the connector alpha and the straight segment between its endpoints has nonzero winding about the chosen endpoint c. Consequently c is in its convex hull, which is contained in conv(closure(P_j)) for the outer pocket of that strip. The convex hull preserves diameter, so every point of P_j is at distance at most 2s from c. This localizes the integral charge to B(c,2s), even if c is not in the pocket itself. In particular a scale root with no point within the relevant endpoint disks cannot support such a transition. For any q in a maximal scale root P,
  |W_s(q)| <= 5 + (1/(2pi delta_Gamma(s))) sum_(c=a,b) integral_(P intersect B(c,2s)) 1/|x-c| dA.
The root itself also has c in its convex hull when a charged descendant exists, so in that case the entire root is contained in B(c,2s).

Let E_s be the union of the disjoint maximal scale pockets (use half-open dyadic diameter groups to avoid double counting). Their areas are <= pi s². Integrate the preceding pointwise estimate root by root, obtaining
  integral |W_s| <= 5 |E_s| + s²/(2 delta_Gamma(s)) sum_c integral_(E_s intersect B(c,2s)) 1/|x-c| dA.
The endpoint integrals sum to <=8pi s. Every scale root meets C and has diameter <=2s, so |E_s| <=4s ell+4pi s² by the area of a stadium. Hence
  integral |W_s| <=20s ell+20pi s²+4pi s³/delta_Gamma(s).
This bound removes the logarithmic loss in the previous discussion and does not require distinct sheets or a branching bound. It also proves |W_s(q)|<=5 whenever q is farther than 2s from both original chord endpoints, up to null boundaries.

## 4. Conditional-on-PR165 square inscription and a critical Dini refinement

Choose dyadic s_k=D/2^(k+1), k>=0. The winding sum is pointwise finite away from Gamma and C and triangle inequality plus Tonelli gives
 integral |wind(L,q)| dq <=20 ell D+20pi D²/3+4pi sum_k s_k³/delta_Gamma(s_k).
If delta_Gamma(s)>=c s^p for all sufficiently small s, p<3, the last sum is bounded by D^(3-p)/(c(2^(3-p)-1)), tending to zero. This yields the uniform vanishing integrated winding criterion proved at paper level in PR165, whose Poisson-transfer step invokes Asano-Ike Liouville regularity and the rectangular peg theorem. In particular the cubic threshold is a sufficient condition, not a proof for arbitrary Jordan curves. No claim of novelty relative to the literature.

A stronger condition is the dyadic Dini condition sum_(n>=n0) 2^(-3n)/delta_Gamma(2^-n)<infinity. Indeed if 2^(-n-1)<s<=2^-n then s³/delta_Gamma(s)<=8*2^(-3(n+1))/delta_Gamma(2^(-n-1)), by monotonicity. The tail tends uniformly to zero as D tends to zero. For example delta_Gamma(s)>=c s³(log(1/s))^(1+epsilon) for epsilon>0 suffices. Contrapositively any square-free Jordan curve must violate the Dini condition and every uniform power lower bound with p<3. The borderline delta>=c s³ is not covered.

## 5. Further local objective and limitations

Define the endpoint-local bottleneck delta_Gamma(s;c) as the infimum of endpoint distances over pairs on Gamma in the closed B(c,2s) with both connecting arcs of diameter at least s (infinity if empty). For a charged transition all level crosscuts remain in this disk, so its estimate can use delta_Gamma(s;c) instead of the global delta. Repeating the integration yields the sharper bound
 integral |W_s| <=5|E_s|+2pi s³ (1/delta_Gamma(s;a)+1/delta_Gamma(s;b)).
Uniform vanishing of the corresponding dyadic tails over chord endpoints is sufficient for square inscription, and a hypothetical square-free curve must violate this local condition. Extreme bottlenecks isolated away from the endpoints no longer enter the estimate for that chord. Individual pointwise Dini convergence need not be uniform and has not been proved to imply square inscription.

The remaining obstacle is to show that the endpoint-local Dini tails vanish (or obtain an exact square directly from their failure) for every Jordan curve. Arbitrarily small bottleneck distances are compatible with Jordan topology; they do not alone imply a four-contact square. The argument above is an independent paper-level audit of the proposed forest bound, not machine certification of any topological or analytic theorem. Lean contains only arithmetic implications, with no admissions.

Sources within the repository: research/2026-12-05-completion-parity-quadratic-pockets.md (sections 6-8), research/2026-12-05-interleaved-winding-extraction.md (sections 8-11). External theorem used through PR165: Asano and Ike, Liouville regular Jordan curves, https://arxiv.org/abs/2609.11598.
