# C4-G · Critical mark returns and shared vertices

These are the paper follow-ups from [PR #225](https://github.com/Ccampbellwitt/SquarePeg/pull/225).
The source branch was reviewed at [a18dcdd](https://github.com/Ccampbellwitt/SquarePeg/commit/a18dcdd7daac3b03a16f00db486c3096292d3cc6).
This text preserves the subsequent PR description with clarifications.
These arguments are outside the Lean certification of that revision.
See [the four strict tests](2026-12-15-c4-four-roles.md) for a simultaneous
strengthening and the scope of the new Lean results.

Assume a
square-free Jordan curve Γ parametrized by a continuous injection γ
of ℝ/ℤ. The first argument uses a global minimum family. The subsequent
arguments apply directly to Γ and are independent of that choice.
C4 and ROOT remain open.

## Follow-up to K111–K112 · critical B returns (paper proof)

Use the hypotheses and conclusion of [K106 and K111–K112](https://github.com/Ccampbellwitt/SquarePeg/blob/a18dcdd7daac3b03a16f00db486c3096292d3cc6/research/2026-12-15-c4-paired-angular-transfer.md).
In detail, the compact connected family T has ordered vertices
A,B,C on Γ with B=A+v and C=A+Jv for a fixed J=±i. Include collapse,
keeping the initial parameter and the three forward gaps u,k,1−u−k
from A to B to C and back to A. Assume u takes both 0 and 1. Put
L=|v| and assume M=max L>0 is the global minimum of the maximum leg
among essential physical triangle continua, as defined in [the minimum
scale argument](2026-12-14-c4-minimal-essential-triple-scale.md).
Essentiality there means that a leg phase has no continuous real lift
vanishing at collapse. Write α(γ(t))=exp(2πit). The mark X ranges
over Γ. For each M/√2≤d<M use the component S_d of the K111 scalar
level W₀=1/2 in T × Γ. Here W₀=u+φ(A,X)−φ(B,X), where φ is the
difference of the K111 separating function for the enlarged short contact set
and the forward offset, extended by zero on the diagonal. The only inputs needed below are compactness,
connectedness, genuine parents on S_d, the mark winding and the
strict return bound recalled next.

Let d increase to M through the permitted interval and take the compact connected components S_d of K111. Put F=α(X)/α(B), a circle phase with no real lift on S_d. Every mark with F=1 in S_d has L>d.

**A connected crossing on both sides of B.** For a fixed d choose δ_d>0 below 1/4 so that the entire closed signed offset strip |s|≤δ_d, where F=exp(2πis), has L>d and the AB and BC gaps both exceed 2δ_d. This is possible by compactness and K111. For each 0<δ≤δ_d a component of |s|≤δ joins −δ to +δ. Otherwise clopen-separate the two closed end sets within the strip. Use s+1 on the clopen part containing the −δ face and s on the part containing the +δ face. Either part may contain offsets of both signs. Both lifts agree at the respective edges with the forward offset on the closed complementary arc. Pasting would give a real lift of F. Thus a single connected high-scale family reaches the A-to-B and B-to-C sides through a return to B.

Take d_n increasing to M, δ_n≤min(δ_(d_n),1/n), and a Hausdorff subsequence of those crossing components. The connected limit has L=M and X=B throughout. Both flanks approach that same critical continuum at the same thresholds, though their limiting triangles can differ. The widths δ_n may shrink to zero.

**Retaining the winding in the limit.** A physical Hausdorff limit of S_d may acquire extra B returns by coalescence. In turns take r∈(0,1) to be the forward offset at F≠1. Attach a real coordinate z=max(d−L,0)r, setting z=0 at a B return. This is continuous on S_d since every return has L>d. Take the Hausdorff limit of these compact connected graphs in the fixed compact parameter space times [0,M], along the same subsequence as the crossings. The critical continuum above occurs at z=0.

The phase F is still nonliftable on this graph limit. A real lift there would extend by Tietze, and a small principal-argument correction on a neighborhood would make that extension a lift on every sufficiently late graph. Off the critical set {L=M, X=B} a real lift now exists. Use z/(M−L) on L<M and the forward r on F≠1. The formulas agree on their overlap by taking limits. Hence in this space all loss of a real lift is confined to maximum-leg returns. At a new lower return the two possible z values, 0 and M−L, distinguish the two approaches.

The extra coordinate matters. No conclusion that all lower physical returns disappear, that the two limiting triangles coincide, or that an adjacent arc has a uniform positive width follows. A repeated B vertex still leaves the missing square contact unresolved. See also [the K114–K115 example](https://github.com/Ccampbellwitt/SquarePeg/blob/a18dcdd7daac3b03a16f00db486c3096292d3cc6/research/2026-12-15-c4-critical-returns.md), in which an entire minimizing family admits exterior missing vertices and the curve has a square elsewhere.

## Global follow-up · four roles near one point (paper proof, outside Lean)

Start afresh with a positively oriented parametrization. Write J for counterclockwise quarter-turn and ρ for signed distance, positive inside. For a forward chord A=γ(a), B=γ(b), a<b<a+1, put

    C=A+J(B−A), D=B+J(B−A), E=(ρ(C),ρ(D))/‖(ρ(C),ρ(D))‖.

Under square exclusion E exists. By [Hugelmeyer, Lemma 1, p. 3](https://arxiv.org/pdf/2301.01340) its integer degree m on the ordered chord cylinder is odd. Simultaneously reversing both signs from the paper preserves this degree. Use a real argument Θ of E in turns on the simply connected open strip a<b<a+1. Then Θ(a+1,b+1)=Θ(a,b)+m.

### Short forward chords with nearly maximal interior clearance

This part holds on any positively oriented Jordan curve. In every open parameter arc, there are arbitrarily short forward chords of length h>0 with **both** ρ(C)/h and ρ(D)/h tending to 1.

Pick an interior point z with a nearest boundary point p in the arc. This is possible by taking z close enough to a point of the arc. Translate p to 0. The set N of centers having p as a nearest boundary point is closed convex, given by 2y·q≤|q|² for all boundary q. It contains [p,z].

On each sufficiently small circle of radius r about p move from the direction of z toward a point of the curve on that circle. Such a point exists by connectedness. Choose y=r u at the first boundary of N in this traversal, and c outside N on that circle with |c−y|=o(r). More precisely use the infimum of the open set of times outside N. The only boundary point in N is p. The starting circular subarc in N connects y to the interior point r z/|z| without meeting Γ. Hence y lies inside and dist(y,Γ)=r. Thus c is interior too. Choose q=h v nearest to c. Then q≠p, h≤2r and

    y·v ≤ h/2 < c·v.

Pass to a subsequence r→0 with u→u₀ and v→v₀. For every fixed earlier y_j, the inequalities defining N give y_j·v₀≤0. Taking directions and passing to the limit gives u₀·v₀≤0. The strict inequality above gives the reverse inequality and h/r→0. Also dist(c,Γ)/r→1. Choose the perpendicular n to v tending to u₀.

**Order check.** From p and q draw parallel segments of height r/2 in direction n, then join their tops. The open arms lie in the interior disks centered at y and c respectively since the two inward unit radii tend to u₀. The bridge lies inside the first disk since h=o(r). This simple crosscut has its endpoints on Γ. Its side above the bridge connects to a boundary point staying uniformly far from p. Indeed choose a fixed earlier disk B(y_j,r_j) with u_j·n>3/4 for all late indices. On the ray q/2+t n for r/2≤t≤r_j the squared distance to y_j minus r_j² is at most t²−(3/2)r_j t+o(r_j t)<0, uniformly since h=o(r). Continue straight to the first boundary hit, possible by boundedness. This ray does not meet the crosscut again. In coordinates with n up, the domain below the bridge is bounded by the short boundary arc from the left endpoint to the right and the crosscut back. Indeed the other boundary arc contains the distant hit, and the small parameter arc shrinks to p by injectivity. Thus the short forward chord has J(B−A)=h n.

Both shifted points are at signed distance at least (1−o(1))h from Γ. For each endpoint use its own disk, inward unit radius w and radius R∼r. Its clearance after translation is at least R−|Rw−hn|, whose ratio to h tends to 1 by rationalization. The original endpoint gives the upper bound h. This proves the claim without differentiability or a graph assumption.

### One point, four types and an anchored passage

Call a chord good here if Θ lies within 1/32 of 1/8+j for an integer j. Every open arc has good chords with both parameters in that arc by the disk argument. There exists p on the lifted parameter line such that **every** neighborhood contains good chords of at least two different labels j. Otherwise each point has a neighborhood with a single label. The labels agree on overlaps by the same density, hence are constant on the line, contradicting the shift m. This reasoning also works with any smaller positive tolerance. Taking a limit of the corresponding exceptional points modulo integers gives a common point for arbitrarily small tolerances.

Inside any sufficiently small interval about that point, take two such chords (a,b),(c,d), with a≤c. Join them via (a,d) in the lifted strip. All parameters stay in the interval and one endpoint is fixed on each segment. The lift traverses all four coordinate rays and indeed any prescribed phase different from the balanced direction (1,1)/√2 if the tolerance is chosen small enough. These are exact hits. At axis phases the unvanishing coordinate supplies the sign of the missing corner. The endpoint lifts differ by at least 15/16 turn. One of the two segments has absolute endpoint change at least 15/32 turn. Starting at its good end, it therefore traverses two adjacent axes with opposite missing signs (the first two in either direction from 1/8). Trim between the last hit of the first and the first hit of the second to obtain a passage strictly inside a mixed quadrant except at its endpoints. The chords have a positive lower length bound on each such compact passage. This bound can shrink with the interval.

### What a failure of same-role passage entails

Suppose in a small interval around the exceptional point no fixed-initial or fixed-terminal sweep hits both opposite rays for the same vanishing coordinate. Whenever two good chords in the interval have different labels, the intermediate chord (a,d) above must have both residuals strictly negative. Indeed for increasing labels, starting from j+1/8 the first four axes have lifted values j+1/4, j+1/2, j+3/4, j+1. A split at or after the third forces opposite rays on the first segment. A split at or before the second forces opposite rays on the second segment. A label jump of two or more cannot be split into two allowed segments. The decreasing case is the same calculation in reverse. Thus the split lies strictly in the negative-negative quadrant.

In particular **every** nearby forward chord ending at p or starting at p has both shifted corners in the closed exterior. To see this for (x,p), first let x be the initial endpoint of a good chord inside the interval. Take good chords shrinking to p with label different from that chord (always possible). The intermediate chords tend to (x,p). Approximate any x<p by such initial endpoints using the disk argument. For (p,x) use terminal endpoints instead. No inference about all straddling chords follows from density alone. If the exceptional point is isolated among label changes, the two punctured sides each have a constant local label. When those labels differ, the same argument does apply to all straddling chords by approximation from the two sides.

The anchored passage changes which corner is on Γ. Even opposite signs at the same role on two chords would not alone prove the zero set between them connected. A change of base among the same three physical vertices preserves the missing point. The unresolved step is a genuine common zero of both residuals, or a contradiction to square exclusion using these constraints. C4 and ROOT remain open.

## Stronger follow-up · paired triangles over an arc of shared acute vertices (paper proof)

**Claim.** Under square exclusion, for every η>0 there is a compact connected family of **pairs** of genuine right-isosceles triangles. The two missing vertices lie on opposite sides of Γ. In each pair the triangles share an actual acute vertex. This common vertex ranges over a nontrivial boundary arc. Both legs have lengths in [c,η) for some c>0 depending on the family. The two leg lengths need not agree. No selection of a triangle over each parameter is needed.

**Orientation.** Use the preceding lift in turns, choosing the orientation with m<0. When reversing the parametrization, use the left domain (then the exterior) for the positive signed distance. In lifted coordinates this changes Θ to Θ(−a,1−b)+1/2, so the integer shift changes sign. The two-disk construction works in the unbounded domain too. In its order check, after reaching height r_j inside the fixed earlier disk, connect to that disk's center and then follow a fixed access path in the domain to a boundary point other than p. Such a path exists by Jordan–Schoenflies and stays away from p by compactness. The short joining segment lies away from p since u_j·n>3/4. This identifies the side attached to the long boundary arc just as in the bounded case, with the selected domain on the left.

Choose δ<1/4 so all directed parameter gaps below δ have physical length below η. Work on a<b<a+δ. Positive and negative refer throughout to the selected left domain and its opposite, respectively. The following table uses the angle modulo one and keeps the parameter endpoint fixed in the indicated role.

| angle | genuine third vertex | sign of missing corner | acute endpoint of the base |
|---|---|---|---|
| 0 | D | positive | A |
| 1/4 | C | positive | B |
| 1/2 | D | negative | A |
| 3/4 | C | negative | B |

Call a level strictly crossed with a fixed anchor if two values with that anchor lie strictly on opposite sides of the lifted level. The intermediate values of the free endpoint stay in the strip. For a horizontal-axis ray keep A fixed, and for a vertical-axis ray keep B fixed. Each such crossing persists over an open interval of that acute anchor by continuity. It gives a compact rectangle with strict inequalities on the two opposite free-endpoint edges and all gaps in (0,δ).

**Pairing rule.** Suppose a crossing as above has an anchor interval meeting the interior of the acute projection of a compact connected family of triangles of the opposite sign, also of legs below η. Restrict the latter family to a subcontinuum projecting onto a nontrivial closed interval inside the overlap. This restriction follows by clopen separation on the inverse image of the interval, adjoining the lower and upper portions to their respective pieces if no component joins its ends. For a circle-valued projection, work in a proper parameter arc containing the family projection, as will hold in both applications below.

Pull the first crossing back over that subcontinuum Y by using its marked acute vertex as the anchor. The resulting scalar equation G(y,t)=0 on Y×[0,1] is strictly negative at t=0 and strictly positive at t=1 (reverse t if necessary). A connected component of its compact root set projects onto all of Y. Here is a justification. For a clopen piece of the root set take the local one-dimensional degree on each fiber. Concretely, enclose the selected roots at one fiber in a finite union of disjoint open intervals with nonzero endpoints, avoiding the other roots. The degree is the sum of half the endpoint sign differences, right minus left. Subdivision gives independence of the isolating intervals and additivity. By compactness the same intervals isolate the same clopen piece on nearby fibers, so the degree is locally constant and hence constant on Y. The total degree is one. Every clopen subset of the compact metric root set is a finite union from a countable base by compactness. Enumerate these clopen subsets and successively retain a nested piece of nonzero degree at each split. Each piece projects onto Y, hence so does their intersection. No clopen set splits that intersection, which is connected by compact quasicomponent separation. The resulting pairs give the claim. The lower leg bound follows from compactness and genuine contacts.

**Forcing an overlap.** Suppose the claimed paired family does not exist at this η. At a fixed initial anchor no sweep can strictly cross both signs of the horizontal axis, since the two crossing rectangles would themselves give the pairing rule. Indeed the first rectangle has a connected root component spanning a closed subinterval of their common anchor interval by the same one-dimensional degree argument. Likewise a fixed terminal anchor cannot strictly cross both signs of the vertical axis. In particular all good chords with a given initial parameter have a unique label, and the same holds with a given terminal parameter. Good still means within 1/32 turn of 1/8+j.

The sets of initial parameters admitting a good chord with label j are open, disjoint and have dense union. Every open arc contains an entire good chord by the disk argument. Choose an initial parameter s in the open set of label h. At s+1 the label is h+m<h. Let p be the supremum in [s,s+1] of initial parameters with labels ≥h. It is interior and there are such parameters arbitrarily near it on the left. On the right sufficiently near p every defined label is <h. We can choose **whole** good chords on each side arbitrarily near p. For the left choose a small open subinterval of a high-label set and apply the disk argument there. For the right use density and the same argument. Uniqueness at the initial endpoint preserves the chosen inequality.

Take one left chord (a,b) of label j and one right chord (c,d) of label k with d−a<δ. Compare via (a,d). For any such descending comparison, even with overlapping chords provided the two segments stay in the strip, the intermediate lift λ satisfies

    j−1/2 ≤ λ ≤ k+3/4.

Indeed below j−1/2 the fixed-initial segment strictly crosses both horizontal rays j and j−1/2. Above k+3/4 the fixed-terminal segment strictly crosses both vertical rays k+1/4 and k+3/4. Consequently j=k+1. The first segment strictly crosses the positive horizontal ray j and the second strictly crosses the positive vertical ray k+1/4, even at equality in the displayed bounds.

For any good chord (x,y) inside (a,d), its label must be j or k. A higher one would give a drop of at least two via (x,d), and a lower one the same via (a,y). In the first case (label j) comparison via (x,d) gives a positive acute crossing at x. In the second case (label k) comparison via (a,y) gives one at y. Thus the open intervals of positive acute crossings are dense in (a,d).

Finally choose a much smaller pair of descending good chords around p so that all three vertices of any genuine triangle built on a chord in that small parameter interval are in (a,d). This is possible by continuity of γ and its inverse. Join these two parameter pairs by a straight segment in the convex ordered strip. Its endpoint lifts strictly straddle the negative vertical level k′+3/4, where k′ is the lower inner label. Translate the segment a little in both perpendicular directions, keeping the endpoint inequalities and all parameters in the small interval. The scalar crossing theorem on this rectangle gives a compact connected negative-contact family meeting both translated edges. It contains more than one triangle. If both acute projections were constant, the right vertex would have at most two choices, contradicting connectedness and nonconstancy. Thus one acute projection contains a nontrivial interval inside (a,d). It overlaps a positive acute crossing interval, so the pairing rule gives the required contradiction.

**Limit of the result.** This gives an actual common vertex, the same angle role and a connected paired family, with no assumption of a contact-free arc. The paired triangles can have different second vertices and orientations. Their two missing signs are on different triangles, so no intermediate value argument on a single exact triple has yet been justified. No uniform c as η tends to zero is asserted. This is a paper argument, not part of the checked Lean build.

## Right-angle strengthening · two strict tests at one right vertex (paper proof)

For every η>0 there is also a nontrivial interval of **right-angle** anchors admitting both signs with legs below η. Both signs come from strict scalar crossings. Each test fixes a directed endpoint role throughout the interval. One test may use the initial endpoint and the other the terminal endpoint. The pairing rule above gives a compact connected family of pairs over a closed subinterval, with all legs bounded below by a family-dependent c>0. This is a separate family from the acute result.

Choose the orientation with m>0 and the associated left domain, using the exterior version of the disk lemma when needed. Work on 0<b−a<δ as above. Suppose no anchor has strict crossings of both right-angle signs, allowing either directed endpoint role for each crossing. For a fixed initial parameter these are the two vertical rays (C genuine), and for a fixed terminal parameter the horizontal rays (D genuine). As before, a good initial parameter has a unique label, and likewise a good terminal parameter. Openness and the density of entire short good chords hold for both endpoint projections.

**An increasing jump.** Starting with label j₀ at s, take the supremum in [s,s+1] of initial parameters with label ≤j₀. Call this jump point p. As in the preceding proof, we can choose whole good chords arbitrarily close to p on the left with low labels and on the right with high labels. Choose an outer pair (a,b),(c,d) of labels j<k with a<b<p<c<d and d−a<δ. For an increasing comparison via (a,d), the intermediate lift λ must satisfy

    k−1/2 ≤ λ ≤ j+3/4.

Above the upper bound the fixed-initial segment strictly crosses both right-angle signs. Below the lower bound the fixed-terminal segment does so. Thus k=j+1. Every good chord inside I=(a,d) has label j or j+1 by comparison to the outer chords. Both labels occur there arbitrarily close to p on the indicated sides.

**Bounds on complete rows and columns.** For an interior good chord of label j, comparison to the high outer chord gives a strict positive right-angle crossing at its initial endpoint, through j+1/4. For label j+1, comparison to the low outer chord gives one at its terminal endpoint, through j+1. These positive right-angle anchors are dense in I, because every open subinterval contains an entire good chord. A strict negative right-angle crossing at any anchor of I would persist over an open anchor interval, contradicting this density. Thus there is no strict negative crossing in either test anywhere in I.

For a good initial parameter x of label h in I, the lift along the row (x,y) must stay in [h−1/4,h+3/4], since leaving this interval from near h+1/8 strictly crosses a negative vertical ray. For a good terminal parameter y of label h the lift along the column (x,y) must stay in [h−1/2,h+1/2], by the negative horizontal rays.

For each label the initial and terminal projections of good chords wholly in I have the same relative closure there. Indeed, in any open subinterval meeting one projection, take a smaller open interval inside that projection and an entire good chord in it. Uniqueness of the label at the relevant endpoint puts the other endpoint in the other projection of that same label.

**The two rotated arcs.** The closures of the two labels meet at p and cover I. At any point t of their intersection the two column bounds, followed to t by continuity, force Θ(x,t)=j+1/2 for every x<t in I. The row bounds force Θ(t,y)=j+3/4 for every y>t in I. Two different intersection points would assign these two different numbers to their connecting chord. Hence p is the only intersection. By connectedness the left interval has label j densely, the right j+1 densely. The row and column bounds therefore give

    j+1/2 ≤ Θ(x,y) ≤ j+3/4   whenever x<p<y in I.

Both shifted corners of every such chord are in the closed complement of the selected left domain. Translate γ(p) to 0. Writing B for a point on the preceding arc, the exact value at (x,p) gives −iB on Γ. As B ranges through a short preceding germ this rotated arc covers a forward germ. Indeed it lies on one side in a small parameter chart by connectedness and injectivity. If it mapped the preceding germ into itself, the induced map of distances in the parameter from p would be strictly increasing from zero. After shrinking the starting interval, four iterates are defined and return the original point. Strict increase forces every such point to be fixed, impossible for a quarter-turn.

Write Y=−iB and let F be any point in a sufficiently short forward germ. The second shifted corner of (B,F) equals

    F+i(F−B) = Y+(1+i)F.

Consequently an entire forward germ, translated by any of the vectors (1+i)F, stays in the closed complement of the left domain.

**Why this translation is impossible.** Take Fₙ→0 along the forward germ with unit directions tending to e. The translating vectors tend to zero with unit directions tending to w=(1+i)e/√2. Since det(e,w)>0, there is a fixed oriented subarc in the forward germ with endpoints U,V satisfying det(V−U,w)>0. First take V along this sequence, then U still closer to 0.

Rotate coordinates so w points up. The subarc travels a net positive horizontal distance. Choose a vertical strip with both side lines strictly between the endpoint abscissae. From the last left-side hit before the first right-side hit take the simple crossing between those lines. Close it above by the side segments and a high horizontal segment. This positively oriented Jordan loop has its interior locally on the same side of the crossing as the original left domain. The part of the crossing in the closed middle third of the strip has positive distance from the rest of the original curve outside the open crossing by compactness and injectivity.

Take a line parallel to the nth translating vector through a fixed point on the strip midline. For large n the crossing meets this line, and all its intersections lie in the middle third, by boundedness of the crossing and convergence of the directions. At its highest intersection, a short translation along that line lies inside the capped loop. Indeed the segment up to the high horizontal edge misses the crossing and the sides for all large n. For large n the translation also misses every other piece of the original boundary by the positive distance just proved. Starting locally on the left, it stays in the left domain. This contradicts the asserted closed-complement translations.

This proves the two strict right-angle tests and hence the connected paired family by the pairing rule. The sign change is between two different triangles with the same right vertex. The other leg endpoints can still differ. This does not prove a square.

## Simultaneous strengthening · three triangles at one vertex (paper proof)

Keep the sign convention of the m>0 argument. Write R± for a common anchor used as a right angle and A± for one used as an acute vertex. For every η>0 the preceding arguments give compact connected families of triples of triangles with respective roles

    {R+, A−, R−}        and        {R+, A−, A+}.

Each family ranges over a nontrivial arc of common anchors and has a positive lower leg bound depending on that family. The two families need not share their intervals. The triangles within each triple are distinct since the signs differ or the role at a given vertex differs.

Here are the extra details about equality cases. The pairing rule accepts a weak endpoint inequality, or even two weak inequalities, if they hold uniformly on a closed anchor interval. Add a short collar in the free parameter at each end and linearly interpolate from −1 to the lower endpoint value and from the upper value to +1. The resulting strict family has no new roots outside the original interval. Pull back one test at a time over the connected family already constructed, always keeping the same anchor projection.

For the right-angle proof suppose only that the first triple family fails. Two different good labels at one fixed endpoint would traverse four axes strictly, so the two endpoint label uniqueness statements remain valid. If either bound on the increasing intermediate lift failed strictly, one of the two fixed-endpoint paths would strictly traverse three successive rays. In increasing order from the low initial label these are 1/4, 1/2, 3/4. In decreasing order from the high terminal label they are 1, 3/4, 1/2, all relative to the lower integer. The roles at the respective fixed endpoints are R+, A−, R− in both cases. Three crossing rectangles over a common anchor interval and successive pullback give the forbidden family. Thus the weak bounds still hold.

Now each interior good chord of the low label gives a strict R+ test and at least a weak A− test at its initial endpoint by comparing to the outer high chord. The high label gives the same two tests at its terminal endpoint via the outer low chord. These inequalities persist on an open interval of anchors because the good-chord condition is open and the intermediate bounds hold for **every** such comparison, including equality. Such intervals have dense union. A strict R− test anywhere would persist into one of them and give the first triple by pullback. So the entire row and column argument and the final translation contradiction still apply.

For the acute proof work temporarily in the m<0 convention. Suppose the triple {A+, R−, A−} fails there. From the higher initial label j the descending row crosses j, j−1/4, j−1/2 if the lower bound fails. From the lower terminal label k the ascending column crosses k+1/4, k+1/2, k+3/4 if the upper bound fails. Both lists have exactly these roles. The descending bounds therefore hold, and the dense open intervals now carry a strict A+ test and a weak R− test. The inner connected negative-contact family has a varying acute projection meeting one such interval, as proved above. Restrict it and pull back both tests. Returning to the m>0 convention reverses both signs, giving the second displayed triple.

These are contacts on three different triangles. One cannot identify their second vertices by connectedness. The two proofs give separate families. Their conclusions alone supply neither a common diagonal nor a square.
