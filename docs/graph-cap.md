# Forcing a square by supporting corners or by marked arcs

December 28, 2026 · Square Peg research · Paper proof with partial Lean verification

**Two ways to force a genuine square**

- The first theorem uses two supporting corners and permits one arm at each to fold arbitrarily.
- Section 8 uses finite marks and gives a graph-free theorem for curves in an obtuse triangle. The proof controls the location of the second endpoint when the first is an anchor.

**Main result.** Let $\Gamma$ be a Jordan curve. Suppose two distinct points of $\Gamma$ each have a closed right angle based there containing the whole curve. At each of the two points, suppose **one** of the incident arms is locally a graph over a unit direction in its right angle, with Lipschitz constant

$$
0\le m<\sqrt 2-1.
$$

Then $\Gamma$ contains a square with four distinct vertices. The frames, chosen arms and constants may differ. The opposite arms may fold arbitrarily often. No condition on the rest of the curve is needed beyond containment in the two right angles and the Jordan property.

For example, it suffices that one arm at each support be regular $C^1$ up to the vertex. Use its outgoing geometric tangent as the axis, reversing the arm parameter if necessary. This direction belongs to the closed angle by passage to the limit. The slope on a sufficiently short piece can then be made arbitrarily small.

Section 7 treats supporting rays. Section 8 gives the finite-mark and obtuse triangle theorems. Section 9 distinguishes the paper argument from the Lean theorems. **The unrestricted conjecture remains open.**

## 1. What the earlier fourth contacts gave

| Result | Four distinct boundary points | Remaining condition |
|---|---|---|
| [Exchange length](../research/2026-12-15-c4-lifted-side-turns.md) | On a hypothetical square-free curve, a rectangle with short side $e>0$ on an exchange carrier. Separate acute and obtuse rhombi also occur. | The rectangle's adjacent side is strictly longer. The rhombi lack a right angle. |
| [Joined motions](joined-motions.md) | Under the motion hypotheses, either a square or four contacts with equal perpendicular diagonals and all six distances at least $\eta/2$. | In the second case the midpoint distance is $\sqrt{(a^2+b^2)/2}$. Both overhangs must vanish together. |
| [Protected transfers](protected-transfers.md) | At a fixed gap band one can protect a square of the correct shape and obtain either of two three-contact families. | Each family has its own inside corner. A common single base mark does not identify the other base mark. |
| Present result | Within the stated class, the same four points lie on the curve and form a nondegenerate square. | The localization and graph hypotheses restrict the class. |

The earlier positive-size contacts are genuine. They do not give all the equalities on one quadruple. For example, the joined-motions nonagon has minimum total overhang $33/85$ along its constrained paths, even though there is a square elsewhere. There is no need to force an intersection of two preselected families. The proof below uses a different fourth-contact test.

## 2. Why one specific corner must receive small placements

Give $\Gamma$ its positive orientation and write $\gamma:\mathbb R/\mathbb Z\to\Gamma$ for a parametrization. Let $\Omega$ be the bounded domain and $\rho$ signed distance positive in $\Omega$. For marks $B=\gamma(x)$ and $U=\gamma(x+\tau)$ with $0<\tau<1$, put

$$
P=B+i(U-B),\qquad Q=U+i(U-B).
$$

The square is $B,U,Q,P$ in that order. Call the placement balanced if $\rho(P)=\rho(Q)>0$. Assume from now on that there is no inscribed square.

By [Hugelmeyer's odd winding lemma](https://arxiv.org/pdf/2301.01340) and the [balanced crossing argument, §§2–3](protected-transfers.md), each band $\delta\le\tau\le 1-\delta$ with $0<\delta<1/2$ contains a compact connected set of balanced placements meeting both faces. Only this finite-band assertion is needed.

Neither supporting point can be a base mark of a balanced placement. The closed domain is contained in each right angle, by convexity of the angle and the fact that the closed domain lies in the convex hull of its boundary. At an apex the vectors to the other base mark and to the adjacent interior vertex would be perpendicular. The first is nonzero with nonnegative coordinates and the second has strictly positive coordinates. Their dot product is positive.

Remove the two supporting points. Each mark of a connected crossing stays in a single open arc of the complement. For sufficiently small $\delta$ the two arcs occupied must be different. Indeed, within one open arc the linear order of distinct marks cannot change, so either $\tau$ or $1-\tau$ is bounded by that arc's parameter length, strictly less than one. Take a sequence $\delta\downarrow0$ with the same ordered assignment of arcs. At $\tau=1-\delta$ the short forward arc from $U$ to $B$ crosses one fixed supporting point $A$. At $\tau=\delta$ the other supporting point plays this role in the opposite order. Thus near the first end $B$ is outgoing at $A$ and $U$ is incoming.

The connected projections contain every point of their respective open arcs when we take the union over this sequence. Each fixed point is between projected endpoints for small enough $\delta$. Moreover as $B\to A$ through these placements, necessarily $U\to A$. Otherwise a convergent subsequence would leave a distinct partner, and the limiting readings would be equal and nonnegative. A positive reading contradicts exclusion of $A$, and zero would give a square. The same assertion holds with the roles exchanged.

This proves a useful generalization. In place of supporting right angles one can use **two points forbidden as either mark of any balanced placement**, each with a supporting half-plane $t\ge0$ in the direction of its graph. In a supporting right angle any unit direction belonging to the angle has this half-plane property.

## 3. A local bound without iterating a shrinking transfer

Place $A$ at the origin. Use coordinates $(t,v)$ represented by $t-iv$, with $t$ measured in the chosen direction. Choose the transverse sign so that the other arm lies on the side $v>g(t)$ of the graph arm, where $g(0)=0$ and $|g(x)-g(y)|\le m|x-y|$. This is possible because the other punctured arm is connected, stays in $t\ge0$ and cannot meet the graph locally. Compactness and the embedding exclude all distant portions of the curve from a small chart. The function $g$ may have either sign.

The side $v<g(t)$ is locally exterior. In a small box it connects to $t<0$ above the graph without meeting the boundary. One may extend $g$ by zero on $t<0$ for this argument. Near each punctured graph point the side $v>g(t)$ is locally interior, since the graph is the only boundary there and both domains approach it. Positive traversal of the graph is therefore toward $A$. If the coordinate choice reflects the plane, simultaneously reverse the traversal and exchange $B,U$. Indeed reflection anticommutes with multiplication by $i$, so $P,Q$ exchange as well, balance persists and the positive parameter gap is unchanged.

We have reached the following **local input**. For every sufficiently near point $B=(t,v)$ of the other arm there is a graph partner $U=(u,g(u))$ with $P,Q\in\Omega$, and the partners can be chosen to tend to $A$ as $B\to A$. This requires no continuous selection. Write

$$
h=v-g(u),\qquad s=u-t,\qquad P=(t-h,v-s),\quad Q=(u-h,g(u)-s).
$$

Since $P,Q$ are inside and near the origin,

$$
h<t,\qquad s<g(u)-g(u-h)\le m|h|,\qquad v\le h+mu.
\tag{1}
$$

If $h\le0$ then $v\le mt+(1-m^2)h\le mt$. For $h>0$ one gets $v\le mt+(1+m^2)h\le (1+m+m^2)t$. This initial bound holds also on the graph. It extends locally to the closed domain since the open wedge above the upper bound on $v$ connects horizontally to $t<0$ without meeting the curve. Together with $v\ge g(t)\ge-mt$ it confines the local closed domain to $|v|\le(1+m+m^2)t$.

Cut the closed domain by a small closed ball about $A$ and by $t\le D$. For all sufficiently small $D>0$ the resulting compact set $K_D$ misses the sphere by the initial bound. In particular points of this cap approach $A$ uniformly as $D\downarrow0$. Choose $D$ so small that placements from the other arm in the cap stay in the chart and their predictions are inside the ball.

**Claim.** Throughout $K_D$ one has $v\le mt$.

Maximize $v-mt$ on $K_D$. A positive maximum is impossible on the graph or at $A$. It is impossible in the domain, since a slight increase in $v$ at fixed $t$ stays in the cap, even on its vertical face. At a remaining boundary point (1) forces $h>0$. Then $P\in K_D$ and

$$
(v-s)-m(t-h)=(v-mt)+(mh-s)>v-mt,
$$

a contradiction. This single maximization replaces an infinite chain of potentially shrinking moves.

## 4. An area-preserving map made from two points on the graph

Following the square construction in the [signed area argument, §3](../research/2026-12-27-paired-depths/SquarePeg_Signed_Area.md), extend $g$ constantly at each end of its closed local interval $[0,R]$. It remains $m$-Lipschitz and is zero on $(-\infty,0]$. Given $u,r\in\mathbb R$ put $w=u-r$, $b=g(r)-g(u)$ and

$$
X(u,r)=(u+b,w+g(u)),\qquad Y(u,r)=(r+b,w+g(r)).
$$

Together with $(u,g(u))$ and $(r,g(r))$ these are the vertices of a square whenever $u\ne r$. The two edge vectors from $(u,g(u))$ are $(-w,b)$ and $(b,w)$. Each has length $\sqrt{w^2+b^2}$ and their dot product is zero. The opposite vertices have the same midpoint as the other diagonal pair.

**Invertibility.** On a horizontal row of second coordinate $y$, the two first coordinates are given by

$$
L_y(u)=u+g(u+g(u)-y)-g(u),\qquad
R_y(r)=r+g(r)-g(y+r-g(r)).
$$

Every secant slope of either row function is $1-\beta+\alpha+\alpha\beta$ for suitable slopes $\alpha,\beta$ of $g$ at the two $r$ and two $u$ values, respectively. For $L_y$ one uses $\Delta r=(1+\beta)\Delta u$, and for $R_y$ one uses $\Delta u=(1-\alpha)\Delta r$. Thus the slopes are at least $j=1-2m-m^2>0$. Both row functions are onto because their difference from the identity is bounded. Each inverse varies Lipschitz continuously in both coordinates since the row functions change by at most $m|\Delta y|$ when the row changes. Recovering the other variable by the displayed row substitutions proves that $X,Y$ are bi-Lipschitz homeomorphisms of the plane.

**Area.** At almost every $(u,r)$ the two determinants are identical, with value

$$
-\big(1-g'(u)+g'(r)+g'(u)g'(r)\big).
$$

Indeed, the derivative matrices have first rows $(1-g'(u),g'(r))$ and $(-g'(u),1+g'(r))$, and second rows $(1+g'(u),-1)$ and $(1,g'(r)-1)$, respectively. By the change-of-variables formula for bi-Lipschitz maps the two images of any compact set have the same area. Equivalently, apply Fubini and one-dimensional substitution on each row, then the substitutions $y=u-r+g(u)$ at fixed $u$ and $y=u-r+g(r)$ at fixed $r$. Both yield the integral of the same absolute determinant. In particular

$$
H=Y\circ X^{-1}
$$

preserves area, even for a cap whose boundary may have positive area.

The vertical clearances of $X$ and $Y$ from the extended graph differ from $w$ by at most $m|b|\le m^2|w|$. Consequently $H$ fixes the graph, preserves each side and strictly decreases the first coordinate on $v>g(t)$, by exactly $w>0$.

**Genuine contacts.** Suppose $B=X(u,r)$ is on the punctured opposite arm close to $A$, and $H(B)=Y(u,r)\in\Gamma$. Then $w>0$. The inverse is continuous and takes the origin to the origin, so $u,r$ are small. By §3 the second coordinate of $Y$ is at most $m$ times its first, hence

$$
(1-m^2)w+g(r)\le mr.
$$

If $r\le0$, then $g(r)=0$, impossible. Thus $0<r<u<R$. Both marks are on the actual graph and the side length is at least $w>0$. This rules out a false fourth contact from the extension.

Under square exclusion, the image under $H$ of a sufficiently short punctured opposite arm must therefore lie wholly in $\Omega$ or wholly in the exterior, by connectedness. We exclude both possibilities.

## 5. The image cannot stay inside

We use the following local consequence of the [Jordan–Schoenflies theorem](https://www.math.stonybrook.edu/~mlyubich/Archive/Topology/Jordan.pdf). Within any given neighborhood of a boundary point there is a smaller open neighborhood of it whose intersections with the interior and the exterior are each connected. Transport a small disk centered at a point of a round circle by a planar homeomorphism.

Suppose $H(B)\in\Omega$ throughout the punctured opposite arm near $A$. Then $H(\Gamma)$ near $A$ lies in $\overline\Omega$, since $H$ fixes the graph and $H^{-1}$ is continuous at $A$. In a sufficiently short neighborhood of the kind just described, its exterior part misses $H(\Gamma)$. This connected exterior part contains $(-\varepsilon,0)$ for small $\varepsilon>0$, fixed by $H$ and exterior to $\Gamma$. Its inverse image is therefore wholly exterior to $\Gamma$. It follows that $H$ maps all sufficiently near closed-domain points into the closed domain.

Now shrink $D$ in §3. Continuity keeps $H(K_D)$ within the chart and the ball, and the first coordinate never increases. Hence $H(K_D)\subset K_D$. Choose an interior point $z$ of $\Omega$ at $t=D$, slightly below the graph. It belongs to the closure of the interior of $K_D$. No point of $K_D$ can map to $z$, since the graph is fixed and at every other point the first coordinate strictly decreases. The image is compact, so it misses a neighborhood of $z$ meeting the interior of $K_D$ in a nonempty open set. This contradicts equality of areas.

## 6. The image cannot stay outside

Suppose instead that $H$ sends the punctured opposite arm into the exterior. Now $H(\Gamma)$ near $A$ avoids $\Omega$. As in §5 take a connected interior part in a small neighborhood. It contains a point of $H(\Omega)$. Indeed choose a punctured graph point in that neighborhood, then move a sufficiently small distance below it. The graph point is fixed and the region immediately below is interior. Continuity of $H^{-1}$ and preservation of the side of the graph place the inverse in that same interior region. Connectedness gives

$$
H^{-1}(z)\in\Omega\qquad\text{for every sufficiently near } z\in\Omega.
\tag{2}
$$

Choose $k$ with $m<k<(1-m)/(1+m)$, possible because $j>0$. Return to a placement in §3 and put

$$
r=u-h,\qquad \lambda=g(u)-s-g(r)>0.
$$

Write $Y(u+b,r+a)=P$ and $B'=H^{-1}(P)=X(u+b,r+a)$. Here $a,b$ are parameter increments. Let $\alpha,\beta$ be the secant slopes of $g$ from $r$ to $r+a$ and from $u$ to $u+b$ respectively, taking zero for a zero increment. Subtracting the two coordinates of $Y(u,r)$ from $P$ gives precisely $(\lambda,\lambda)$. Hence

$$
(1+\alpha)a-\beta b=\lambda,\qquad b-(1-\alpha)a=\lambda.
$$

It follows that $2a=(1+\beta)b$ and $(1+\alpha-\beta+\alpha\beta)b=2\lambda$. The coefficient is at least $j$, so $b>0$. Substituting into $X$ gives

$$
B'-B=(b-a,a)=\tfrac b2(1-\beta,1+\beta).
$$

**Both the first coordinate and the score $v-kt$ strictly increase**, since the displacement has slope at least $(1-m)/(1+m)>k$. This step uses the two inside vertices of a single placement.

Fix a cap $K_D$ as in §3. By (2) and the convergence of partners, there is $0<d<D$ such that at every opposite-arm point with $0<t<d$ in the cap one can arrange $B'\in K_D$. Indeed $P$ and $B'$ tend to the origin and $B'$ is interior. Choose $\delta$ with $0<\delta<d$ and $(k+m)\delta<(k-m)d$. Maximize the score on the compact set $K_D\cap\{t\ge\delta\}$. At $(\delta,g(\delta))$ it is at least $-(k+m)\delta$. At every point with $t\ge d$ it is at most $-(k-m)d$. Thus the maximizer has $\delta\le t<d$. Increasing $v$ slightly at fixed $t$ excludes interior and graph points. At a maximizer on the opposite arm, the preceding inverse step stays in the cap, increases $t$ and strictly increases the score. This is impossible.

The two cases exhaust the connected image unless it meets the curve. Such a meeting is a genuine positive-size square by §4. The contradiction proves the main result. The proof gives a positive length for a witness, with no uniform numerical lower bound across curves.

## 7. A second application using supporting rays

Take an interior point $O$ and finitely many distinct rays from $O$ with successive angular gaps at most $\pi$. Suppose each ray meets $\Gamma$ exactly once, at a point $E$, and the line through $E$ perpendicular to that ray supports $\Gamma$. Measure depth $t$ from $E$ toward $O$, with transverse coordinate $v$.

**Ray theorem.** Require a graph only at the selected points passing both of these tests.

1. The widths of the two sectors adjacent to the ray sum to **strictly more than** $\pi$.
2. The two incident arms lie locally on opposite sides of the axis with $0<|v|<t$ away from $E$.

At each such point require one of the arms to be a graph over $t$ with Lipschitz constant $m<\sqrt 2-1$. Then there is a nondegenerate inscribed square. Two opposite rays are allowed. For example, the endpoints of a diameter whose open segment lies in the domain give two supporting rays from any $O$ in that segment.

**In particular, two different lines through an interior point, each supplying both opposite supporting rays as above, force a square with no graph assumption.** The gaps alternate between $\alpha$ and $\pi-\alpha$, so each adjacent sum equals $\pi$. The two lines need not be perpendicular.

Here are the selection details. Under square exclusion use the balanced crossings of §2. Lift the polar angle of $\gamma$ about $O$ to a continuous function $\phi$ of the real parameter, with $\phi(x+1)=\phi(x)+2\pi$ by positive orientation. Put

$$
\theta=\phi(x+\tau)-\phi(x).
$$

This is continuous on the cylinder and tends uniformly to $0$ and $2\pi$ at its respective ends. For each sufficiently large $n$, choose a crossing on a sufficiently wide band and trim it to a compact connected set spanning $\pi\le\theta\le 2\pi-1/n$. For this trimming, if no component of the intersection met both target levels, compactness and the equality of components and quasi-components in a compact metric space would split the intersection into two disjoint compact pieces containing the respective level sets. Adjoining the lower and upper tails to the respective pieces would disconnect the original crossing.

Put $\beta=2\pi-\theta$. The translation $i(U-B)$ has components $|U-O|\sin\beta$ and $|B-O|\sin\beta$ along the respective outward unit radii at $B$ and $U$. These are nonnegative. A mark on a selected ray would therefore put the adjacent prediction on or beyond its supporting line, incompatible with strict interior membership. Hence each mark stays in a fixed open sector. At $\beta=\pi$ they occupy different sectors, since the directions are opposite. Pass to a subsequence with a fixed ordered sector pair. As $\beta\downarrow0$ they approach the same selected ray, from opposite sides. Indeed the positive short angular interval runs from $U$ to $B$ across a sector boundary, and for sufficiently small $\beta$ it can cross only one. The order determines the boundary even for two opposite rays. Compactness and the unique intersection on that ray give uniform convergence to its point $E$.

These same sectors contained antipodal directions at $\beta=\pi$. The angular distances of these directions from the shared ray sum to $\pi$ and are each strictly less than the corresponding sector width. This proves the first test. If no adjacent sum exceeds $\pi$, the contradiction is already complete.

Trim again to $1/n\le\beta\le\beta_1$ for a sufficiently small fixed $\beta_1>0$. At the upper endpoint both marks are bounded away from $E$. Otherwise one would converge to $E$, with the other at a distinct angular direction. The limiting adjacent prediction at $E$ would be strictly beyond the support line since $\sin\beta_1>0$. At the lower endpoint both marks tend to $E$. In a small chart the two punctured arms avoid the axis by uniqueness on the ray. The selected marks lie on opposite arms, and connectedness of the projections covers a short initial segment of each. Making $\beta_1$ arbitrarily small gives placements with partners as close to $E$ as desired for all sufficiently near marks. For example take a decreasing sequence of cutoffs and nested initial portions of the arms tending to $E$, using the corresponding placement on each difference of portions.

In the coordinates of §3 the outgoing mark is below the axis and the incoming one above it. The inward depths of both marks exceed the sum of their absolute heights since the translation subtracts exactly that sum from both depths and the predictions are interior. Thus both arms satisfy $0<|v|<t$ near $E$. By hypothesis one arm is a graph. Reflect and exchange marks if needed. We have exactly the local input of §3, so §§3–6 give the contradiction. This argument uses the supporting-ray selection of the [earlier area proof](../research/2026-12-27-paired-depths/SquarePeg_Signed_Area.md) with equal positive readings throughout.

## 8. A graph-free test using any finite set of marks

Here is a separate route from the balanced crossings of §2. It gives control of both base marks without requiring a supporting corner, a common center or any graph. Its geometric hypothesis concerns specified arcs of the actual curve.

Choose $N\ge3$ distinct anchors $A_0,\ldots,A_{N-1}$ in positive cyclic order, with indices taken modulo $N$. Write $[A_i,A_{i+1}]$ for the closed intervening arc of $\Gamma$. For $2\le k\le N-1$, say an ordered pair $(B,U)$ is **at rank $k$** when the positively oriented arc from $U$ to $B$ has

$$
\#\{\text{anchors in the open arc}\}<k\le
\#\{\text{anchors in the closed arc}\}.
$$

At least one endpoint is an anchor. If $B=A_i$, then $U\in[A_{i-k},A_{i-k+1}]$. If $U=A_i$, then $B\in[A_{i+k-1},A_{i+k}]$. This follows by listing the successive anchors in the arc, allowing both endpoints to be anchors.

**What winding forces on any hypothetical counterexample.** For any finite set as above there is a *single* compact connected set of balanced placements, with a common positive lower bound on side length and both interior readings, realizing every rank $2,\ldots,N-1$. The witnesses for different ranks may differ.

Indeed choose the end gap $\delta$ smaller than the least circular spacing of the anchor parameters. At the small-gap face $\tau=\delta$, the reverse open arc from $U$ to $B$ contains at least $N-1$ anchors. At the opposite face the reverse closed arc contains at most one. On a connected crossing, having at least $k$ anchors strictly inside is relatively open. So is having fewer than $k$ on the closed arc. These sets are disjoint and nonempty, so some point is in neither. It realizes the rank. This argument handles a simultaneous hit at both endpoints. In Lean the continuous test for an anchor at angular distance $t$ forward from $U$, with $B$ at angular distance $\ell$, is

$$
4\sin(\ell/2)\sin(t/2)\sin((\ell-t)/2).
$$

The sign distinguishes the open arc, endpoints and complement. This counts prescribed marks, without counting squares.

**Square theorem.** Choose just one such $k$. Suppose at each $A_i$ there is an outward unit normal $n_i$ for which the curve lies in $n_i\cdot(z-A_i)\le0$. Write $y_i(z)=(J n_i)\cdot(z-A_i)$, where $J$ is the counterclockwise quarter turn. Require

$$
y_i\le0\quad\text{on }[A_{i-k},A_{i-k+1}],\qquad
y_i\ge0\quad\text{on }[A_{i+k-1},A_{i+k}].
$$

Then the curve inscribes a nondegenerate square. At the forced rank, at least one endpoint equals $A_i$. In either role $n_i\cdot J(U-B)=y_i(B)-y_i(U)\ge0$. The adjacent prediction at $A_i$ therefore cannot be strictly inside, contrary to balance. Lean proves this implication in the equivalent form using the rank inequalities directly, with the same external winding input as in §2.

**Example.** Take five regularly spaced points on a circle and any Jordan curve contained in the closed disk, visiting them in their positive order, whose five intervening arcs stay in their respective closed $72^\circ$ sectors about the center. Use the radial normals and $k=2$. The relevant arcs have polar angles relative to the anchor in $[-144^\circ,-72^\circ]$ and $[72^\circ,144^\circ]$. The two sign tests hold even if an arc doubles back many times. This argument needs no uniqueness of intersection along the rays.

### A finite route with exact third contacts

For fixed $k$ the rank pairs form a closed loop consisting of $2N$ one-mark motions. At $B=A_i$ move $U$ from $A_{i-k}$ to $A_{i-k+1}$. Then hold $U=A_{i-k+1}$ and move $B$ from $A_i$ to $A_{i+1}$. Repeat in cyclic order. Both marks traverse the curve once. Since the ordered-pair cylinder retracts onto the first mark's circle, the loop is a generator. If $\sigma$ is the minimum parameter spacing, the gap from $U$ to $B$ is at least $(k-1)\sigma$ and the other gap at least $(N-k)\sigma$. Thus all six corner distances throughout the complete loop are at least

$$
\min_{\sigma\le\tau\le 1-\sigma,\ x\in\mathbb R/\mathbb Z}
|\gamma(x+\tau)-\gamma(x)|>0.
$$

Under square exclusion take the same nonzero-degree component test $R_O$ from [protected transfers, §2](protected-transfers.md) for every choice of anchors and rank. Its restriction to this loop has nonzero degree. Start where $R_O=1$. In a real lift in turns, take the first change of one unit in either direction and the last return to the initial level before it. Between these points the lift misses the integers and the placement lies in $O$. There $R_O$ is the fourth power of the original phase in the open first quadrant, so the two endpoints are on opposite axes. One has $P$ on the curve with $Q$ interior and the other has $Q$ on the curve with $P$ interior.

This gives a finite passage with protected size for **every** rank, even without the supporting inequalities. The passage can span several edges. Its two endpoints need not come close. Indeed let $\lambda>0$ be the minimum of $\sqrt{\rho(P)^2+\rho(Q)^2}$ on the compact gap band above. Each predicted corner moves at least $\lambda$ between the endpoints, since one of its positions is on the boundary. From $P=(1-i)B+iU$ we have $\max(|\Delta B|,|\Delta U|)\ge\lambda/(1+\sqrt2)$. Thus trying to make the two endpoint pairs coalesce on a fixed band would itself require breaking square exclusion. The bound can deteriorate as the partition is refined.

### The partner intervals can vary

On paper the same loop argument works with a nondecreasing integer sequence $j_i$ satisfying

$$
j_{i+N}=j_i+N,\qquad i+2-N\le j_i\le i-1.
$$

With $B=A_i$, move $U$ from $A_{j_{i-1}}$ to $A_{j_i}$ in the positive direction, allowing a stationary step for equal indices. Then with $U=A_{j_i}$ move $B$ from $A_i$ to $A_{i+1}$. The index bounds leave at least one full anchor interval in each gap. Both marks again make one turn. A square follows if there are supporting normals as before and on every moving step

$$
y_i\le0\ \text{along the motion of }U,\qquad
y_{j_i}\ge0\ \text{along the motion of }B
$$

for the respective fixed anchors. Indeed either the adjacent $P$ or the adjacent $Q$ is then excluded from the interior on every edge, contradicting the forced passage. Constant rank corresponds to $j_i=i-k+1$. This extension is a paper proof.

### Why this support test alone is not universal

Take any nondegenerate triangle. Replace each side by the two segments joining its endpoints to the midpoint of that side moved one tenth of the way toward the centroid. The resulting simple six-sided polygon lies in the triangle. Simplicity follows by using the three triangles with common vertex the centroid and bases the original sides. Its convex hull is the original triangle and the only supporting points are the three original vertices.

Thus a test requiring every distinct anchor to be a support has at most three anchors here. For $N=3$ the bounds force $j_i=i-1$ and $k=2$. Both sign conditions at a given anchor apply to the same opposite arc. Using one normal per anchor would put that whole arc on the normal line through the anchor, making the three original vertices collinear. This is impossible. This example refutes universal availability of that particular support certificate. It makes no claim of a square-free curve.

### A weaker test and an application to obtuse triangles

The supporting direction may in fact depend on the pair. For a fixed rank it suffices that, for every pair of that rank, some unit normal $n$ satisfy

$$
\max(n\cdot P,n\cdot Q)\ \ge\ \max_{z\in\Gamma}n\cdot z.
$$

Neither endpoint has to be a support for this inequality. The inequality prevents both predictions from being strictly interior. This is the Lean theorem **square_of_rank_separation**.

**Obtuse triangle theorem.** Let a Jordan curve lie in a triangle and pass through its three vertices. Place the obtuse vertex at $A=(0,0)$ and the opposite endpoints at $D=(-l,-h)$ and $E=(r,-h)$, with $l,r,h>0$. Write $L=\max(l,r)$. A sufficient condition for a nondegenerate square is that the entire arc from $D$ to $E$ avoiding $A$ stay within perpendicular distance

$$
\boxed{\ \frac{h^2}{h+L}\ }
$$

of the base line. There is no graph assumption anywhere. If $h=1$ and $l=r=2$, the permitted strip has width $1/3$. In particular the six-sided example above with these vertices qualifies. Its greatest inward departure from the base along the opposite arc is $1/30$.

**Proof.** At rank two with these three anchors, one endpoint is an anchor. The two acute base vertices have supporting right angles, so §2 excludes them as endpoints of a balanced pair. Hence one endpoint must be $A$ and the other must be on the open arc from $D$ to $E$ avoiding $A$. Equivalently $D,E$ are on opposite open arcs between the two marks. This is the sign test in [RankThree.lean](../SquarePeg/RankThree.lean).

Write the other mark as $(x,-t)$ in ordinary Cartesian coordinates. The closed triangle lies in $y\ge-h$ and $h|x|\le -Ly$. Both inequalities are strict at interior points. If $B=A$, the predictions are

$$
P=(t,x),\qquad Q=(x+t,-t+x).
$$

Interior membership would imply $ht<-Lx$ and $t-x<h$. If $U=A$, the predictions are $P=(x-t,-t-x)$ and $Q=(-t,-x)$, giving $ht<Lx$ and $t+x<h$. In either order we obtain

$$
t(h+L)<hL,\qquad h-t>\frac{h^2}{h+L}.
$$

The strip assumption rules this out, even at equality. This proves the theorem by contradiction. The calculation uses both predictions at the same configuration. The [Lean conclusion](../SquarePeg/OppositeStrip.lean) is slightly more general. It takes the containing cone and lower support inequality, the two supporting right angles and the opposite arc bound directly, together with the defining function, the embedding and the external winding implication.

**What would have to fail.** In the same triangle any hypothetical square-free curve would have a point of the opposite arc strictly deeper into the triangle than this strip allows. The earlier nonobtuse case needed no strip restriction. This proof does not treat all possible opposite arcs of an obtuse triangle.

### A single interval if the opposite arc goes farther in

Even without the strip assumption, a hypothetical counterexample in this triangle must satisfy a stronger paper conclusion. Use the six-step rank-two loop at $A,D,E$. On every step holding $D$ or $E$ fixed the two predictions cannot both be interior. At a junction between steps both marks are anchors, so one is necessarily $D$ or $E$. Hence the open passage obtained above lies within **one single motion holding $A$ fixed**, with the partner moving along the opposite arc. Its closed subinterval joins two different genuine three-contact configurations. The square shape and a positive minimum side length persist along the whole interval.

For $B=A$ throughout that open passage, the partner coordinates satisfy

$$
t-h<x<-\frac{ht}{L}.
$$

For $U=A$ throughout they satisfy

$$
\frac{ht}{L}<x<h-t.
$$

The weak versions hold at the two endpoints by continuity. Since $t>0$ on the compact opposite arc, the entire interval is strictly on a single side of the altitude. These conclusions keep the same moving mark, the same fixed apex and the same ordering. The missing step is to exclude such an interval, or to force a square elsewhere, when the arc enters this region. The endpoint contacts alone do not achieve that.

## 9. Verification and the remaining work

| Part | Status |
|---|---|
| Winding and balanced crossings | [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340) is external. The earlier [transfer results](protected-transfers.md) verify consequences in Lean with an explicit winding input. |
| The cone bound | [GraphCone.lean](../SquarePeg/GraphCone.lean) checks the initial inequality, a successive improvement, and the direct compact maximum argument with abstract successors. |
| Inverse map and score | [GraphInverseStep.lean](../SquarePeg/GraphInverseStep.lean) checks existence and uniqueness of the inverse for $Y$ and both strict improvements without assuming a preimage. |
| Four genuine contacts | [GraphContact.lean](../SquarePeg/GraphContact.lean) checks positivity of the graph parameters and a nonzero centered square from actual contacts. |
| Compact contradictions | [GraphCap.lean](../SquarePeg/GraphCap.lean) checks the maximum argument with the inverse inclusion as input, and the inward contradiction with compactness, area and retreat inputs. |
| Finite marks and the support test | [AnchorCount.lean](../SquarePeg/AnchorCount.lean), [AnchorScore.lean](../SquarePeg/AnchorScore.lean) and [AnchorBands.lean](../SquarePeg/AnchorBands.lean) check the threshold, angular signs, simultaneous ranks and square implication given winding. The loop passage and varying intervals are on paper. |
| Obtuse triangle application | [RankThree.lean](../SquarePeg/RankThree.lean), [VertexStrip.lean](../SquarePeg/VertexStrip.lean) and [OppositeStrip.lean](../SquarePeg/OppositeStrip.lean) verify the implication in coordinates with the external winding assumption. |
| Passage to a selected corner, chart geometry, area identity, connected neighborhoods, domain inclusions and the ray selection | Paper arguments. Neither full class theorem has been formalized end to end. |

The [Lean audit](../scripts/lean/GraphChecks.lean) covers the new public declarations. No computational search over approximate squares is used.

**Next objective.** In an obtuse triangle, control the excursion of the opposite arc past the stated strip. At a balanced pair with the apex, the horizontal coordinate must have a particular sign and magnitude. Determine whether the same connected crossing forces a return contradicting those inequalities. More generally, determine when a finite choice of partner intervals can avoid simultaneous interior predictions. The six-sided example shows why the test must allow more than a single fixed support normal per anchor or must use another obstruction. On the local route, remove the one-graph requirement at a selected end. A proof must recover an actual inverse displacement, or an adequate substitute, at a maximizing mark when the same depth has several preimages. A signed sum of areas alone does not locate such a preimage. Independently, the unrestricted problem still needs a localization that works without two excluded marks or supporting rays. A circle, for example, has no supporting right-angle vertex. The proof gives no implication that a hypothetical counterexample must satisfy either test.
