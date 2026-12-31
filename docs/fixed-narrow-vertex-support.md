# Fixed narrow-vertex cuts and geometric support restrictions

**Conditional paper extension of the three-support and role-recut arguments.** The input is the SAME globally retained actual clopen triangle selection (including any prefix/other marker), with exactly two wide true observers U,R and a narrow true observer V, odd chart degrees at omitted U and R, all gap values strictly between 0 and 1. The omitted-V chart has even degree. The cyclic role order can be written U,R,V in its actual order direction. Neither the degree input nor the unrestricted theorem is asserted here without its previous hypotheses.

## 1. A permanent base cell gives actual fixed-other-mark degree

Let a globally odd directed pair chart have true endpoints U,V, and suppose U's parameter lies in a fixed open cell C whose closure omits a boundary parameter s (not necessarily a support). Use u for U and h in (0,1) for the directed U→V gap, reversing h if the chart convention is opposite. The unique directed gap \(h_s(u)\) from U to s is continuous on \(\overline C\) and has compact range in (0,1), using the circle cut at s. Choose \(h_-<h_+\) strictly enclosing its range and an interior reference \(h_0\). In the actual root domain over this compact gap band append the real equation \(h-h_s(u)=0\). The homotopy of this row to \(h-h_0\) has strict opposite signs at both radial faces; the exact triangle equations, all actual clopen labels, and their isolating clearance remain unchanged. Excision and the degree product comparison show the cut degree is odd, equal modulo two to the original reference-gap degree.

For the scalar collar-eliminated chart the appended equation can be eliminated by the continuous shear \((u,h)\mapsto(u,h-h_s(u))\); a local product comparison gives its scalar fixed-V degree. Equivalently work in the original planar true-third-parameter chart, eliminate h by this same row, and re-express the two unknown true parameters in their ordinary coordinates. Nonzero complex factors of the affine triangle residual, harmless chart permutations, and collar elimination compare the same roots modulo two, without a differentiability assumption. This is a recut of the retained actual selection, not a count of free triangles. In particular it gives actual V=s roots for every s outside \(\overline C\), not just at supports.

All such roots have side bounded below by
\[
 \operatorname{dist}(\gamma(s),\gamma(\overline C))/\sqrt2>0
\]
(the factor \(\sqrt2\) allows a diagonal pair). On a compact set of such s the bound is uniform. The other true vertices remain distinct and the remaining prediction is off the curve by square exclusion. If no odd degree were available, the simpler hitting argument is: absence of V=s lets one lift both pair parameters in the circle cut at s, with U uniformly away from both cut ends. Their linear order is relatively clopen. One order misses a whole neighborhood of h=0, the other of h=1, so each invariant chart degree would be zero. The appended-row proof gives the stronger odd recut and continuation.

## 2. Maximal support-free cells

Let \(H=\operatorname{conv}\Gamma\) be the compact convex hull with nonempty interior, \(S=\Gamma\cap\partial H\) the full support-point set. Every extreme point of H belongs to \(\Gamma\): by a finite convex combination of curve points and extremality it must itself be one of them. In particular S has at least three distinct points. A wide observer cannot be in S, by the half-plane bound on its true angular increment.

Order of the S contacts along the Jordan curve agrees, up to reversal, with their cyclic convex-boundary order. Indeed a different order of four contacts gives two disjoint curve subarcs joining alternating points of the convex boundary, impossible by crosscut separation in a disk. Contacts elsewhere on the boundary do not evade separation: the two disjoint compact paths may be approximated by disjoint interior polygonal paths except at their prescribed endpoints, then reduced to crosscuts. The remaining three-contact case has the same adjacency assertion. Thus the two endpoints of each maximal support-free curve cell lie on one straight hull face: the corresponding open convex-boundary subarc contains no S, hence no extreme point; a connected open convex-boundary arc without extreme points is contained in the relative interior of a single flat face. The inward curve subarc between these endpoints may still extend far across H.

At a fixed positive gap the actual wide-observer root set is compact and avoids the closed support set. Only finitely many support-free cells can meet its parameter projection (positive distance from S). Split by the cells of both U and R and retain an odd class. Cell membership is clopen on every compact positive-gap band, so the degree persists. The role-recut identity on this SAME selection implies both omitted-U and omitted-R charts are odd: the omitted-V chart, pairing two wide observers, has zero degree by the three-support obstruction. Denote the fixed cells of U,R by C,D, respectively; below \(\overline C,\overline D\) also denote their geometric arc images when used in affine expressions.

Any collapsing gap end forces all three true marks to one point by injectivity and triangle size comparability, hence the two closure arcs meet. Either C=D or these different intervals have a common endpoint. Distinct maximal cells cannot have more than one shared endpoint (there are at least three supports). Applying §1 in both odd charts shows that V covers every \(s\notin\overline C\cap\overline D\), with odd fixed-V degree on the identical retained class. In one chart U is the protected base; in the other R is. On the overlap of the two ranges the fixed-V degrees concern the same actual zeros, up to the explicit residual factor and parameter permutation. At all such s choose the applicable positive side bound, and if both apply use the greater bound.

## 3. Oriented adjacency and a genuine affine image covering the region

Suppose C,D are distinct. In the actual cyclic order U,R,V, choose lifts \(C=(a,b), D=(c,d)\), \(a<b\le c<d<a+1\). If V is in C, its linear parameter must precede U in C. By §2 every V in C is realized (it is outside \(\overline D\)). Let V approach b from below; U is between V and b, so U→b uniformly, and the true triangle relation forces R→b. Thus \(b\in\overline D\), hence b=c. For V in D its parameter follows R in D; letting V approach c from above gives R,U→c. Consequently the common endpoint is \(p=b=c\), along the directed arc U→R which excludes V. The opposite adjacency would not suffice. All genuine retained roots converge to \((U,R,V)=(p,p,p)\) when V approaches this puncture from either direction. These are uniform limits on the fixed-V root selections, not chosen sequences with possibly different collapse points.

Take any compact subinterval of the V circle punctured at p. All its retained triangle roots are compact and have positive minimum side: a collapsing sequence would have its limit in \(\overline C\cap\overline D=\{p\}\), contradicting the interval. Since each V-fixed degree is odd, the usual compact component separation and degree invariance give a compact connected crossing of this interval. In particular choose connected crossings of the intervals \([\epsilon,1-\epsilon]\) in a positive V lift from p (or the reverse lift according to order). This requires connected continua, not assumed path-connectedness or continuous single-root choices.

Write the exact geometric true-vertex completion as \(F(U,R)=a_0U+b_0R\), where \(a_0+b_0=1\) and the coefficients are those of the actual roles in the right-isosceles triangle. If \(V\) is right-angle then \(a_0=(1+\eta i)/2,b_0=(1-\eta i)/2\) for the appropriate \(\eta=\pm1\); if V is acute and U is right then \(a_0=1-\eta i,b_0=\eta i\) (swap U,R if needed).

Even without distinct cells the compact **actual affine image**
\[
 F(\overline C\times\overline D)
\]
contains the entire curve \(\Gamma\): all s outside the intersection are genuine completions by §2, and for s in the intersection the affine completion at coincident \(U=R=s\) is s. These latter are only points of the closed affine image, NOT nondegenerate triangles.

If C,D are distinct as above, this affine image contains the whole closed Jordan domain \(\overline\Omega\). Otherwise choose \(z\in\Omega\) omitted by the image. The parameter rectangle of the two closed arcs is contractible, so \(F-z\) on it admits a continuous real argument lift. Along any of the actual connected fixed-V crossings, this lift differs from the lift of \(\arg(\gamma(V)-z)\) on the punctured-circle parameter by a constant multiple of \(2\pi\) (integer and continuous). Its endpoint difference on that crossing therefore equals the boundary-path argument increment from \(\epsilon\) to \(1-\epsilon\). As \(\epsilon\to0\) the latter tends to \(2\pi\) or \(-2\pi\) by Jordan winding. But both U,R endpoints of every such crossing converge to \((p,p)\) by the uniform order argument, so the continuous rectangle lift has endpoint difference tending to zero. Contradiction. No connection of the selected actual zero set through a nondegenerate square is inferred, and no claim that the weighted selection admits V in the interior is made: it is the affine completion map on the FULL closed parameter rectangle which must cover the interior. For C=D the two endpoint collapses at a common corner have not been proved, so this specific winding argument is not available.

## 4. Sharp hull support directions

At \(s\in S\), let \(\theta_H(s)\in(0,\pi]\) be the opening angle of the closed convex tangent cone of H at s. A vector from s to any point in \(\operatorname{int}H\) lies in the interior of this cone. Both wide true vertices are strictly interior to H. Consequently if a genuine retained triangle hits V=s, the tangent opening must be STRICTLY larger than the true angle at V: \(\pi/2\) for right-angle V, \(\pi/4\) for acute V. Equality is impossible, as fitting two rays with full cone opening would put them on supporting lines and the corresponding wide marks on the hull boundary.

For an INSIDE remaining prediction Q there is a stronger requirement for either role of V:
\[
 \theta_H(s)>\pi/2.
\]
All four square corners are in H, and Q is in \(\Omega\subset\operatorname{int}H\). If V is acute, the two adjacent square corners to V comprise one true wide mark and Q, so their right-angle rays both lie strictly within the tangent cone. If V is right, its two wide true neighbors give the same bound. Thus equality is again excluded.

By the actual odd recut of §2, every support point whose cone opening is at most the applicable required angle MUST be in \(\overline C\cap\overline D\). This intersection contains at most two support points (only the endpoints of a single flat-face gap if C=D), or only one if C,D are distinct. For example:

- Three hull corners of inner angle at most \(\pi/2\) exclude every two-wide inside-prediction class and every two-wide narrow-right exterior class. A rectangular hull has four.
- For a triangular hull at least two corners have angle below \(\pi/2\). Thus these right-angle/cone-\(\pi/2\) classes cannot have distinct wide cells. With one cell they require both sharp corners to be its face-gap endpoints; if all three corners are nonobtuse no such class is possible.
- For exterior prediction with narrow acute V the same conclusions use \(\pi/4\) in place of \(\pi/2\).

Smooth hulls, or flat-face hulls with no such sharp vertices, need not violate these restrictions. They are genuine conditional exclusions of the retained two-wide class, not a proof that the original arbitrary curve has such a class or is otherwise impossible.

## 5. Width, perimeter, and joint inside-prediction support inequalities

Set \(K=\operatorname{conv}\overline C,L=\operatorname{conv}\overline D\). By §3,
\[
 H\subset a_0 K+b_0 L .
\]
For each unit direction e, with width \(w_H(e)=h_H(e)+h_H(-e)\) and support function \(h_H(e)=\max_{z\in H}e\cdot z\), this gives
\[
 w_H(e)\le |a_0|w_K(R_{-\arg a_0}e)+|b_0|w_L(R_{-\arg b_0}e).
\]
The analogous necessary diameter bound is \(\operatorname{diam} H\le |a_0|\operatorname{diam}K+|b_0|\operatorname{diam}L\), and the perimeter bound follows by integrating widths over directions. If V is right, these specialize to \(\operatorname{diam}K+\operatorname{diam}L\ge\sqrt2\operatorname{diam}H\) and the same perimeter inequality; with one cell its diameter and perimeter are at least \(1/\sqrt2\) of the hull's. The leg-completion coefficients give the analogous bounds with factors \(\sqrt2,1\). These are useful size restrictions on protected cells (e.g. two small neighboring detours cannot provide an odd class), not upper bounds on arbitrary detour size.

Inside prediction permits a joint inequality stronger than the unmarked Minkowski inclusion. Write the actual other square corner as \(Q=c_0 U+d_0 R\), with \(c_0+d_0=1\). If V is right, \(c_0=b_0,d_0=a_0\). If V is acute and U is right, \(c_0=-\eta i,d_0=1+\eta i\). For all planar vectors e,f, denote by \(a_0^*\) the adjoint of complex multiplication by \(a_0\). Then
\[
 h_H(e)-h_H(-f)\ \le\
 h_K(a_0^*e+c_0^*f)+h_L(b_0^*e+d_0^*f).
\]
Indeed choose an exposed support s maximizing e (a support exists on every exposed face). If s is outside the intersection, take the actual V=s root and use Q in int H, then compare \(e\cdot V+f\cdot Q\) with its maximum over K×L. If all exposed contacts are in the common closure, choose such an s and use the closed degenerate pair U=R=s,Q=s in the convex condition. Hence the inequality is STRICT if \(f\ne0\) and some exposed s is outside the common closure. This proof retains no unsupported degree assertion at an exceptional endpoint.

In particular let \(M=h_H(e)\), \(m=-h_H(-e)\) for unit e. For right V at an actual maximum support, \(U+R=V+Q\), with \(Q\cdot e>m\), so
\[
 h_K(e)+h_L(e)>M+m.
\]
At an actual minimum support the sum of the lower support projections is strictly less than \(M+m\). Thus if both extrema are available the wide pair's sum projections must straddle the double midrange in that direction. Choosing f=-e instead gives \(h_K(-\eta i e)+h_L(\eta i e)>0\) at a realized exposed maximum, equivalently a strict perpendicular ordering because \(e\cdot(V-Q)>0\).

For acute V with U the right mark and R the opposite acute, \(Q=V+R-U\). At a realized maximum V, interior Q gives \(U\cdot e>R\cdot e\); at a minimum the reverse. This is the case f=-e of the joint inequality, giving \(h_K(e)+h_L(-e)>0\) and, if the other support is realized, the reverse-direction condition. If all directions satisfy these strict inequalities then \(0\in\operatorname{int}(K-L)\). There is no general disjointness of convex hulls of disjoint detour arcs.

The joint inequalities follow from a convex relaxation: for each support s the pair \(V=s,Q\in H\) must lie in the affine image of K×L (strict Q for actual recuts). They are necessary even though the actual U,R must belong to the arcs and Q must belong to the Jordan domain, not just H. No sufficient geometric or degree conclusion follows from satisfying them.

## 6. Why the hull inequalities alone do not contradict every curve

An explicit relaxed convex example illustrates the gap. Let H be the unit closed disk truncated by \(y\ge-0.95\), with flat-face endpoints p,q. Take an inward polygonal detour C from p to q through all eight successive vertices of a regular octagon of circumradius 0.8, starting and ending at the two bottom vertices and following the long way around (angles starting \(-112.5^\circ\), decreasing in steps of \(45^\circ\) until the bottom-right vertex). Connect the first and last vertices to p and q by straight segments. Return q→p by the outer circular major arc. These arcs only meet at p,q, yielding a Jordan curve with hull H; the detour interior is strictly inside H. Then \(K=L=\operatorname{conv}\overline C\) contains a disk of radius \(0.8\cos(\pi/8)>1/\sqrt2\).

For each s∈H the square whose diagonal endpoints are s and 0 has other vertices \((s+is)/2,(s-is)/2\), of norm at most \(1/\sqrt2\). With V=s as its right-angle triangle mark, take the other two true marks to be these adjacent square corners and Q=0. With V the acute true mark instead, take the opposite acute R=0 and U one of the adjacent square corners; Q is the other. Both choices put U,R in K and all non-V corners strictly inside H, giving the entire closed convex joint feasibility condition and strict support inequalities for s on the hull. The case s=0 is only a degenerate point of the relaxed condition. This is NOT an actual triangle selection on the detour: the chosen U,R need not lie on C and Q need not be in \(\Omega\) (indeed the center lies in the exterior inward bay in this example). No square-free Jordan realization is asserted. It demonstrates precisely why hull width/support function arguments which replace arcs by their convex hulls and \(\Omega\) by H cannot give the universal contradiction alone.

**Remaining issue.** Use the actual affine arc-product incidence (and, for inside sign, exclusion of every exterior bay for Q) rather than its convex hull relaxation to force fourth contact or a forbidden degree. The new fixed-V and region-coverage restrictions preserve positive size on all compact noncollapsed bands but do not yet exclude a two-wide class with broad cells and no sharp hull corners. Same-cell and narrow all-zero branches remain. These geometric statements are paper results conditional on the earlier actual degree inputs; no unrestricted square proof or new Lean topology is claimed.
