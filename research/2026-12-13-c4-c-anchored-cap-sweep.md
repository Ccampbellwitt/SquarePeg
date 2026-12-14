# C4-C: Anchored completion sweeps and quantitative seam-escape alternatives

2026-12-13. C4 and ROOT OPEN. Paper-level advance of the nested-cap traversal obligation. Preserve C4-A/B. Uses one actual fixed hypothetical square-free Jordan curve and a finite nested stack from PR214. No continuous path selection from an exact length continuum is required; the anchored chord sweep has variable length with a protected positive lower cutoff. No universal decay rate for clearance is assumed.

## 1. Construct a genuine sweep with a fixed nondegenerate anchor

Let U_1,...,U_N be the nested closed cap disks, outermost first, with genuine disjoint boundary arcs off the seam E=closed disk B(q,delta). Assume the actual genuine trapped endpoint P lies strictly inside U_N and outside E, as in the nested-cap branch. Put r=|P-q|>delta. Let M=max_{X in U_1 union E}|X-P|. Suppose a genuine point B_* satisfies |B_*-P|>2M. This remote-point condition holds in sufficiently small patches of a fixed nondegenerate normalized curve: the cap disks are contained in the convex hull of their local boundaries, the seam is small, and M tends to zero along shrinking patches, while some genuine point stays at distance at least diameter/2 from P. In any application explicitly verify the containment and remote inequality.

Choose ell0>0 smaller than dist(P, boundary U_N), dist(P,E), and |B_*-P|. Follow either proper parameter subarc of Gamma from P to B_*. Start at the LAST time its chord length |B-P| equals ell0 before reaching B_* (existence by IVT and compactness). On the retained compact interval |B-P|>=ell0. With A=P fixed, in complex notation
 C=P+(1-i)(B-P)/2, D=P+(1+i)(B-P)/2.
The labels agree with K22 (J=i). At the start both C,D lie in the open ball B(P,ell0), hence strictly inside all caps and outside E. At the final point both lie outside U_1 and E. Indeed every X on [C,D] is at distance at least |B-P|/2 from P: C,D lie on a line normal to B-P through the midpoint (P+B)/2. Therefore the ENTIRE final completion segment avoids U_1 union E.

This supplies an actual continuous positive-cutoff ordered chord sweep from inside to outside the whole cap stack, rather than assuming one exists in a fixed-length family. It does NOT ensure that its segment avoids the seam along the way. The two parameter directions from P to B_* can be tested independently with the same P and ell0, but no simultaneous witness is presumed.

## 2. Exact seam preimages and the radial obstruction for a segment

Solving the two affine similarity equations gives
 C in E iff B in E_C=closed B(q+i(q-P),sqrt(2)*delta),
 D in E iff B in E_D=closed B(q-i(q-P),sqrt(2)*delta).
(The centers are q minus or plus i(P-q), respectively.) These are explicit disks around two genuine-endpoint targets at radius r about q. They are disjoint since their center separation 2r exceeds 2sqrt(2)delta if r>sqrt(2)delta; disjointness is not otherwise assumed. In particular a completion cannot leave a cap through its seam unless the actual moving genuine endpoint visits the corresponding preimage disk. If dist(center E_C,Gamma)>sqrt(2)delta, C avoids E throughout the whole sweep and must make N distinct genuine contacts, one on each cap boundary; likewise for D.

For the entire segment, let X=(1-lambda)C+lambda D, 0<=lambda<=1. Then (X-(P+B)/2) dot (B-P)=0, and
 |B-q|²-|P-q|²=2*((P+B)/2-q) dot (B-P)=2*(X-q) dot (B-P).
Thus if [C,D] meets E,
  ||B-q|²-r²| <= 2delta |B-P|.
Since |B-P|<=|B-q|+r and r>0, division yields the exact radial restriction
  ||B-q|-r| <= 2delta.
No hypothesis on the angle or relative scale of the moving genuine chord is needed. The converse is not asserted, since the perpendicular bisector line can intersect E outside the actual segment.

Consequently the previous cap-depth theorem applies outright if the entire retained B-path avoids this annulus, which is a strong conditional requirement, not automatic (B begins near P). More generally for any compact subpath over which the radial gap exceeds 2delta, the completion segment avoids E, and the cap-depth theorem applies to any nested substack actually traversed there. This gives an explicit test of seam-free subpaths from actual radial data. The full anchored sweep can meet the annulus or preimage disks; this is the residual seam alternative.

## 3. Both endpoint seam escapes imply an approximate antipodal triple

If C and D each meet E, at possibly different times in the SAME sweep, Gamma contains B_C,B_D with
 |B_C-(q+i(q-P))|<=sqrt(2)delta,
 |B_D-(q-i(q-P))|<=sqrt(2)delta.
Together with the genuine P these approximate three vertices of the square with center q and fourth vertex P*=2q-P. The square side is sqrt(2)r. Write mu_r=mu_Gamma(sqrt(2)r)>0, using the actual global square-exclusion clearance K06. It follows immediately that
  max(sqrt(2)delta,dist(P*,Gamma))>=mu_r.
In particular, if sqrt(2)delta<mu_r and dist(P*,Gamma)<mu_r, at least one endpoint seam escape is impossible. That completion must traverse all N cap arcs genuinely at the positive length cutoff ell0, without any assumption of short complementary connectors. This gives N exact triples with the SAME fixed genuine anchor P and distinct completion contact points. It does not force their fourth vertices onto Gamma. If P* is genuine, the same condition sqrt(2)delta<mu_r suffices. The clearance inequality is a one-sided necessary condition, and mu_r need not exceed the seam width in an arbitrary shrinking patch. Do not infer that it does.

Even without the strict clearance hypothesis, both seam escapes force an approximate three-contact geometry at scale r and impose the preceding quantitative antipodal exclusion. This links the seam branch to actual angular/radial coverage of the original flanks (rather than treating the seam as a fictitious square vertex). Both escape centers are fixed by P,q, not independent arbitrary configurations.

## 4. Combine with the cap-depth alternatives and the remaining gap

For each chosen anchored sweep, either its segment meets E (then an actual second endpoint lies within 2delta of the anchor radius), or it is seam-free. In the latter case apply the cap-depth theorem to the full reversed sweep: for any integer m>=0, either one completion diagonal meets >=m+1 distinct genuine cap arcs, or the C/D contact chain has at least 2 floor((N-1)/(2m+2)) changes and the corresponding positive-cutoff variation lower bound. The earlier missing geometric sweep is thus constructed under the actual trapped-anchor and remote-point hypotheses; seam avoidance is explicitly isolated rather than assumed.

Separately, if only one completion can enter E, the other must still hit every cap genuinely; if both can enter, the antipodal triple constraint of section 3 applies. A segment meeting E does NOT imply either endpoint meets E, and neither a radial match nor a triple is a square. There is no universal bound on the number of collinear genuine contacts, variation, or the seam width relative to clearance. The angular-passage branch of PR214 and the exactly-one-exchange branch remain separate. Next priority: use paired winding and actual matched cap/return geometry to exclude the seam alternatives or force simultaneous fourth contact at one of the anchored triples. The original C4 obligation and ROOT remain OPEN.

## Formalization
The affine inverse, perpendicular-bisector dot-product identity, and radial-gap inequality have elementary Lean support in ConstraintSpace.lean. The actual Jordan sweep, topological cap crossings, and geometric clearance application remain paper-level. Verify new compilation separately.
