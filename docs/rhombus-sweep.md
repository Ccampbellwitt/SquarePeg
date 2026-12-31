# One connected family of centered rhombi at positive size

December 29, 2026 · Square Peg research

**Result.** For the separated arcs and end caps specified below, one compact connected family of ordered inscribed rhombi realizes every diagonal ratio in an interval about one. All four marks stay distinct. Every side is at least $m>0$. This proves a square in that class without a prescribed change of width. The general Jordan curve conjecture remains open.

## 1. The exact question

Write a plane point as a complex number. The four labels $X,Y,Z,W$ follow the positive parameter order. Impose
$$
 X+Z=Y+W,\qquad W-Y=it(Z-X),\qquad t>0.
$$
If the marks are distinct, the equal midpoints and perpendicular diagonals give a rhombus. The ratio $|YW|/|XZ|$ is $t$. The target is one connected family with $t<1$ somewhere and $t>1$ elsewhere. It then contains a square at $t=1$.

The strict crossing is stronger than square existence. On a circle, an inscribed rhombus is a cyclic parallelogram, so its opposite angles are equal and supplementary. Every such rhombus is already a square. A general contradiction argument should therefore assume there is no square before demanding strict signs.

Fixing a side can also obstruct a crossing. In $[0,10]\times[0,0.8]$ use $X=(2+d,0.8), Y=(1+d,0.8), Z=(1,0), W=(2,0)$ with $d=\pm0.6$. Both are ordered unit rhombi. The squared diagonals are $2+2d$ and $2-2d$. A unit square has vertical span at least one, so no connection on the unit rhombus locus joins these two. This rectangle has smaller squares.

## 2. Geometry of the two arcs

In orthonormal coordinates suppose the curve has heights in $[0,M]$. Choose $0<m\le M$ and $T>1$. Write $R=TM$. In positive order the curve consists of the following four arcs, joined at their endpoints.

* The upper arc $U$ goes from horizontal coordinate $B$ to $A$ inside $[A,B]$.
* The left cap lies in $[A-c,A']$ horizontally.
* The lower arc $D$ goes from $A$ to $B$ inside $[A,B]$.
* The right cap lies in $[B',B+c]$ horizontally.

Here $A\le A'<B'\le B$, $c\ge0$. Neither the arcs nor the caps have to be graphs. We require
$$
 B'-A'>R,\qquad c<m-(T-1)(M-m). \tag{1}
$$
For an upper and a lower point at horizontal distance at most $R$, their upper minus lower height must be at least $m$. At either endpoint of the upper arc, all upper points within horizontal distance $R$ must have height less than the endpoint height plus $m$. At either lower endpoint, all lower points within $R$ must have height greater than the endpoint height minus $m$. Only horizontal distance is used here. Section 5 gives an alternative without these endpoint height tests.

**Theorem.** Under these hypotheses one compact connected set of genuine ordered centered rhombi projects onto $[1/T,T]$ in the ratio $t$. All four sides are at least $m$. Both diagonals are at least $\sqrt2\,m/T$. The family contains a square with side in $[m,M]$.

For instance, take $A=0$, $B=12$, $M=3$, $m=2$, $T=3/2$, $c=1$, $A'=2$ and $B'=10$. The upper and lower arcs may fold within the height ranges $[2.5,3]$ and $[0,0.5]$, respectively. The end caps may fold within their indicated boxes, subject to forming a Jordan curve. The same family then contains ratios $2/3,1,3/2$. No smoothness, monotonicity or width order is assumed.

## 3. A boundary calculation with a moving side

Use four independent parameters with the indicated closed ranges along the curve. Require cyclic order, initially allowing equality of neighboring parameters.

| Mark | Allowed consecutive arcs |
|---|---|
| $X$ | right cap, upper |
| $Y$ | upper, left cap |
| $Z$ | left cap, lower |
| $W$ | lower, right cap |

For precision use lifts with the four arcs $U$, left cap, $D$, right cap occupying $[0,1],[1,2],[2,3],[3,4]$. Use $X$ in $[-1,1]$, $Y$ in $[0,2]$, $Z$ in $[1,3]$, $W$ in $[2,4]$, and $X\le Y\le Z\le W\le X+4$ in these parameter coordinates. The parameter domain is a compact four-dimensional polytope.

For small $\epsilon>0$ consider the four real equations
$$
 X+Z-Y-W=i\epsilon,\qquad W-Y=it(Z-X),\qquad 1/T\le t\le T. \tag{2}
$$
The auxiliary perturbation is used to compute degree. The final connected family will have $\epsilon=0$ throughout.

Write $x,y,z,w$ for the horizontal coordinates, and put
$$
 r=x-y=w-z,\quad p=w-x=z-y,\quad
 Q_R=X_y-W_y,\quad Q_L=Y_y-Z_y,
$$
$$
 q=(Q_R+Q_L)/2,\qquad h=(X_y+W_y-Y_y-Z_y)/2.
$$
Thus $Q_R-Q_L=\epsilon$. The two remaining equations say
$$
 r+p=t(q+h),\quad q-h=t(r-p),\qquad
 q+h=X_y-Z_y,\quad q-h=Y_y-W_y. \tag{3}
$$
Since $|q|+|h|\le M$, we have
$$
 |r|+|p|=\max(|r+p|,|r-p|)\le TM.
$$
This bounds the entire horizontal span, even before we know the sign of $r$. By (1) the two caps cannot both be visited. If the left cap is missed, $Y,Z$ are on the two ordinary arcs. If the right cap is missed, $X,W$ are on them. Thus
$$
 Q_R,Q_L\ge m-\epsilon,\qquad q\ge m-\epsilon/2.
$$
In particular one always has a vertical separation between each of these two pairs. Also
$$
 2r=(t+t^{-1})q+(t-t^{-1})h,
$$
so
$$
 r\ge m-\epsilon/2-(T-1)(M-m+\epsilon/2)>c. \tag{4}
$$
We used $t+t^{-1}\ge2$, $|t-t^{-1}|\le 2(T-1)$ and $|h|\le M-q$. Choose $\epsilon$ small enough for (4) and smaller than $m$ and the margins in the four strict endpoint tests. Those margins are positive by compactness.

No adjacent parameters coincide. The faces $x=A$ or $w=A$ would require a point strictly to the left of $A-c$. Similarly $y=B$ or $z=B$ forces a point beyond $B+c$. At the other four parameter endpoints, order forces the paired mark to be on the same ordinary arc. For example if $X$ is at the lower end of the right cap, $W$ precedes it on the lower arc, contradicting $Q_R\ge m-\epsilon$ and the lower endpoint test. The same argument applies to $Y$ at the lower seam and to $W,Z$ at the upper seams with the signs reversed. All boundary faces are therefore free of roots.

### Degree and the flat model

First interpolate just the heights to $M$ on the upper arc and $0$ on the lower, with affine height traversals on the caps. Horizontal coordinates stay unchanged. Each required vertical gap interpolates toward $M$ and each same-arc height difference toward zero. Next straighten the horizontal coordinates to affine traversals on the ordinary arcs and vertical caps at $A,B$. All bounds continue to hold. The intermediate parametrizations need only be continuous maps because the parameter polytope and the boundary exclusions are fixed.

In the flat model set $t=T$. Since $Q_R-Q_L=\epsilon>0$, the left pair cannot both be on the ordinary arcs. Thus the right pair is ordinary, $Q_R=M$, $Q_L=M-\epsilon$, and $|h|\le\epsilon/2$. Equations (3) imply
$$
 2p\ge T(M-\epsilon)-M/T>0
$$
if $\epsilon<M(1-T^{-2})$. As $z>y\ge A$, only $Y$ can be on the left cap. Its height is $M-\epsilon$. The unique solution has
$$
 y=A,\quad z=A+p,\quad x=A+r,\quad w=A+TM,\qquad
 r,p=\tfrac12\big(TM\mathbin{\pm}(M-\epsilon)/T\big)
$$
where the plus sign gives $r$. Each parameter is interior to its own straight segment. The root is simple. The vertical midpoint equation fixes the height of $Y$, the diagonal equations fix $w-y$ and $x-z$, and the horizontal midpoint equation then fixes $x+z$. These independent affine equations give degree one modulo two.

The degree of (2) remains odd on our curve for all $t\in[1/T,T]$. To see why a **single** component spans the interval, consider the compact zero set in the polytope times this interval. If no component met both ends, compactness and equality of components and quasicomponents would give a clopen separation of the end sets. Isolate the part containing the first end by an open neighborhood with root-free relative boundary. Its mod-two degrees on the end slices agree by continuation, yet they are one and zero. This contradiction gives a compact connected crossing.

Take a Hausdorff convergent subsequence of such crossings as $\epsilon$ decreases to zero. The limit is compact and connected, still meets both ends and solves (2) with $\epsilon=0$. Every member satisfies $Q_R,Q_L\ge m$ and (4) with $\epsilon=0$. This limit passage is crucial. It supplies exact centering on the entire family.

## 4. The square and the size bound

The midpoint equation gives opposite sides equal as vectors. The two equations in (3) give $r^2+h^2=p^2+q^2$ by multiplying the first by $r-p$ and the second by $q+h$. Thus adjacent sides have equal length $s\ge q\ge m$. The squared diagonal lengths sum to $4s^2$ and their ratio of lengths lies in $[1/T,T]$, so the smaller diagonal has length at least $2m/\sqrt{1+T^2}\ge\sqrt2\,m/T$. These inequalities apply simultaneously at every member and exclude all collisions.

The ratio projection of the connected set contains both endpoints, hence every intermediate value. At $t=1$ equations (3) give $r=q$, $p=h$, and $s=\sqrt{q^2+h^2}\le |q|+|h|\le M$. This is a square of the claimed size. The argument gives a connected set, without assuming any continuous parametrization of its members.


### A family with exact coordinates

For the accompanying diagram the two tracks are $[0,6]$ at heights $2$ and $0$. The end caps lie to the left of $0.2$ and to the right of $5.8$ respectively and extend outward by less than $0.7$. We may use $m=M=2$ and $T=3/2$. For $2/3\le t\le3/2$ put $r=t+1/t$ and $p=t-1/t$. Take
$$
 X=(3+1/t,2),\quad Y=(3-t,2),\quad Z=(3-1/t,0),\quad W=(3+t,0).
$$
All four marks are on the indicated arcs and their diagonal midpoints are $(3,1)$. The common side is $r\ge2$, and $|YW|/|XZ|=t$. This example even has a continuous parametrization. The general two-cap theorem only uses connectedness.

## 5. A longer strip without endpoint height tests

The four endpoint tests can be dropped with more room along the strip. Let $d\ge0$ bound horizontal backtracking. On $D$ an earlier point has horizontal coordinate at most that of a later point plus $d$. On $U$ the inequality is reversed, with the same allowance. Put $N=\lfloor 2M/m\rfloor$. Replace the first inequality in (1) by
$$
 B'-A'>R+2(NR+d).
$$
Keep the cap extension bound, the local upper to lower gap, and the height range. The same centered crossing follows.

For the first allowed parameter of $X$, start at the right endpoint of $D$ and move backwards on $D$ to any earlier point within horizontal distance $R$ whose height is at least $m/2$ lower, while such a point exists. After at most $N$ moves the process stops. Extend the range of $X$ backwards to that parameter. The entire added tail has horizontal coordinate at least $B-NR-d$. For $W$ extend forward from the right endpoint of $U$, moving to later points at least $m/2$ higher. For $Y$ extend forward on $D$ from the left end, descending, and for $Z$ extend backwards on $U$ from the left end, ascending. Both left tails have horizontal coordinates at most $A+NR+d$. The left and right enlarged regions are still more than $R$ apart.

The previous span estimate guarantees that at most one enlarged end is used. Consequently at least one of the pairs is ordinary, and both $Q_R,Q_L$ are at least $m-\epsilon$. At the new start of $X$, parameter order puts $W$ earlier on $D$ at horizontal distance at most $R$, where its height cannot be lower by $m/2$. This excludes the face when $\epsilon<m/2$. At the new end of $Y$ the lower point $Z$ would have to be later and lower. At the new end of $W$ the upper point $X$ would have to be later and higher, and at the new start of $Z$ the upper point $Y$ would have to be earlier and higher. The same stopping rules exclude these possibilities. The four unchanged faces are still excluded by (4).

Flatten heights first. The stopping comparisons are preserved since horizontal coordinates do not change and same-arc height differences shrink. Once the ordinary arcs are flat, the added tails cannot carry a root. For example, $X$ on the lower tail forces $W$ on the lower arc by order, so $Q_R=0$. The other tails work the same way. Excision therefore returns the degree calculation to the original polytope. Straighten the horizontal coordinates and apply §§3–4. This argument permits many direction reversals on either ordinary arc.

## 6. What survives on an arbitrary Jordan curve

This section is a separate paper argument under **square exclusion**. It does not assume strips, caps or any bound on oscillation. The component obtained after adding collapsed configurations can be invariant under cyclic relabeling. The positive-size components we obtain within it can still have constant diagonal order.

### A. Equal local counts for the two signs

Use a positive period-one embedding $\gamma$. Set
$$
 m_*=\min_{x,\ 1/4\le g\le 1/2}|\gamma(x+g)-\gamma(x)|>0.
$$
For side $0<L<m_*$ each successive parameter gap of a rhombus is less than $1/4$ or greater than $3/4$. Thus exactly one gap is greater than $3/4$. Normalize the labels by making it $W\to X$, and send $X,W$ to $0,1$ by a direct similarity. Write
$$
 y=e^{-i\theta},\quad z=1+y,\qquad 0<\theta<\pi,\quad t=\tan(\theta/2).
$$
Keep the canonical lifts of the arguments of $XY,XZ,YZ,YW,ZW$ relative to $XW$. In radians these are
$$
 (-\theta,-\theta/2,0,(\pi-\theta)/2,\pi-\theta).
$$
The lift on the ordered chord strip and its exchange law are as in [the earlier inward argument](inward-passage.md), §4. Cyclic rotation replaces $\theta$ by $\pi-\theta$ and preserves this selection. Indeed its new base has relative argument $\pi-\theta$, and each reversed chord contributes a half turn on the lift. On the root set the integer offsets are locally constant, so the canonical selection is clopen.

The fixed-length mod-two rectangle degree on the canonical lifts is one by [the fixed-base argument](normal-sweep.md), §2, with the lift restriction of the inward argument, §4. In this input the targets are $(-i(1+s),1-i(1+s))$ for $s\ge0$. The half-gap square count can use these lifts because the terminal ellipse orbit is canonical and the lift restriction is invariant under all cyclic shifts. A square-free initial curve has no root at $s=0$.

For the first half of the angle interval vary $0\le\theta\le\pi/2$ and use
$$
 (y,z)=(e^{-i\theta},1+e^{-i\theta}-is),\qquad s\ge0.
$$
For the second half vary $\pi/2\le\theta\le\pi$ and use
$$
 (y,z)=(e^{-i\theta}-is,1+e^{-i\theta}).
$$
At $\theta=\pi/2$ one can interpolate between shifting both targets down and shifting only the indicated target. The large $s$ end is free uniformly at fixed $L$ by boundedness. The other angular ends give $Y=W$ or $Z=X$, impossible by order since adjacent coincidences are excluded. Throughout, the three short-arc consecutive chords are nonzero by the formulas. At the angular endpoints where an opposite chord vanishes, truncate a free collar before continuing its argument. Thus the boundary degree gives odd count at $s=0$ separately for each strict imbalance. Here and below a count means degree, even for an infinite root set.

There is a useful local version. Choose any finite list of tangencies to open disks contained in the Jordan interior. They cut the parameter circle into cells. For sufficiently small $L$, neither $Y$ nor $Z$ can be at a cut during these deformations. On the canonical lifts the change of argument of the long arc about $Y$ is $(\pi-\theta)/2$ when $y$ is unshifted, and about $Z$ it is $\theta/2$ when $z$ is unshifted. The shifted point in the first deformation has real part at least one and the shifted point in the second has real part at most zero. Each sees an angle at most $\pi/2$, also during the initial shift comparison. These are real changes on the chosen lifts, by continuity from the square.

For the exclusion, the complementary short arc has diameter $\eta(L)\to0$ uniformly by inverse continuity. At a tangency with disk radius $a$, its rays from the contact point lie in a sector facing away from the disk center of aperture at most $\pi+2\arcsin(\eta(L)/(2a))$. Replace the short arc by a path in that sector inside its small ball, avoiding the contact and the radial segment to the disk center. The new loop retains winding one at the center by deformation inside the ball. The radial segment misses the new loop, so its winding at the contact is one too. The argument change along the long arc is therefore at least $\pi-2\arcsin(\eta(L)/(2a))$, greater than $\pi/2$ at small scales. This contradicts the preceding bounds.

Consequently the two counts agree modulo two for **each ordered pair of cells containing $Y,Z$**. Both equal the same restricted rectangle count. This includes the case in which a cut separates the two middle marks. The counts are constant as $L$ varies in any sufficiently small closed positive band. The whole construction uses the stated square exclusion.


### B. A compactification that remembers the place of collapse

Use all canonical positively ordered rhombi, with both signs allowed. Write $\tau$ for cyclic relabeling by one step. Temporarily identify tuples differing by $\tau^2$. This leaves a twofold involution induced by $\tau$, exchanging the inequalities.

Take nested finite lists of disk cuts with mesh tending to zero. They exist by taking interior centers arbitrarily close to boundary points and their nearest boundary contacts. Retain the usual compact coordinates of the first parameter and the four gaps, modulo $\tau^2$. For each list also record the two cell indices of the middle marks **after** placing the unique long gap at $W\to X$. Use a separate coordinate vector for each pair of indices, multiplied by a continuous function of side length that equals one near zero and vanishes before the list ceases to be safe. Set the record to zero beyond that range. These are continuous functions on the genuine locus.

Close this graph in the countable compact product, omitting the ratio $t$ as a coordinate. At positive side the added closure gives no new tuples. Indeed equal positive adjacent lengths exclude adjacent coincidences, order excludes opposite coincidences, and centered perpendicular diagonals on distinct marks give a genuine rhombus. Canonical lifts persist. At side zero exactly one gap is one, the parameters coincide on the circle, and the data consist of the landing parameter, the parity of the long gap, and the nested pairs of cell indices. The latter determine the landing parameter by the mesh bound. The ideal set is therefore zero-dimensional. The involution is free on it since it switches gap parity.

For use below, every clopen subset of this compactification is determined, at sufficiently small positive sides, by gap parity and some **finite** list of cell pairs. Otherwise take two sequences with sides tending to zero, the same parity and matching records through longer and longer lists but opposite membership. Subsequence limits would have the same ideal data and opposite membership. For an invariant clopen subset the parity can be omitted since $\tau$ switches it and preserves the records.

### C. Why a single invariant component carries both signs

For an invariant clopen block $D$ let $\nu(D)$ be the mod-two count at a sufficiently small side $L$ of the $t>1$ roots in $D$ with a specified long-gap parity. This count exists on the half-turn quotient. One can use the unique representative with its long gap in a specified slot of that parity. By cyclic relabeling the other parity corresponds to the $t<1$ count in the original normalized slot. Part A and the finite-list property imply equal counts for the two parities, even separately in every sufficiently fine cell pair. In particular $\nu$ is independent of which parity was used and of sufficiently small $L$. It is additive and the whole space has value one.

The following boundary rule explains the role of the quotient. On the region of genuine $t>1$ solutions with side at least $L$, any relatively clopen piece has total boundary count zero modulo two at side $L$. For example adjoin a side variable $\ell$ on $[L,D_0]$ with $D_0$ greater than the diameter and use five equations
$$
 X+Z-Y-W=0,\quad W-Y-it(Z-X)=0,\quad
 \ell^2-\tfrac14\sum_{\text{edges}}|\text{edge}|^2=0.
$$
There are six variables before fixing a boundary face. On the half-turn quotient the first and third readings are invariant and the second negates, defining a real rank-five bundle near the free root locus. One may equivalently use the two local labelings. At actual roots all four sides equal $\ell$, and on the lower face the last reading can be replaced by the single side test by interpolation, since the first four equations already give equal sides. On this compact positive band no square, angle endpoint, repeated adjacent parameter or opposite collision is possible. Thus the ratio is bounded and separated from one, and the upper face is empty. Isolate the prescribed clopen piece, then approximate the section transversely, also on the boundary. The compact one-manifold of zeros has an even number of ends. This proves the rule for continuous embeddings without assuming a regular rhombus locus.

If $D$ splits into two exchanged clopen pieces, restrict this rule to the first piece with $t>1$. For each sufficiently fine pair of cells it selects exactly one parity among the two whenever $D$ is present there, since membership near zero depends only on the finite records and parity. The localized counts for those two choices agree. Thus its boundary count is $\nu(D)$, which must be zero.

Enumerate the invariant clopens, which are countable in a compact metric space. Split successively by them, retaining a nested invariant clopen block of value one each time. The intersection is one orbit of components. Indeed distinct finite orbits of components can be separated by invariant clopens, by clopen separation of individual components and taking finite unions and intersections of their translates. Two exchanged components would have disjoint exchanged clopen neighborhoods inside an invariant neighborhood of the orbit. A sufficiently late block would then split into exchanged pieces, impossible. Hence the intersection is a **single invariant component** $C$.

There is a useful quantitative refinement. For each block, take the localized counts by cell pairs at each level of the nested lists. They stabilize at small side and add under refinement. By successive finite subsequences through the blocks choose a nested sequence of cell pairs that have odd count for arbitrarily late blocks at every fixed level. This is possible because the sum is odd, and an odd parent has an odd child. Their closures converge to one physical site for both middle marks, since genuine small rhombi have all four parameters arbitrarily close.

Fix a selected list and any closed positive band $[a,b]$ sufficiently small for its cuts. In every late block with odd localized count, that count persists on this band by continuation, separately for both signs in the same normalized long-gap slot. The block is clopen on the entire genuine root set, so the band need only be small for the chosen list. For each side in the band take the product of the two isolated systems at the **same** side. Its degree is odd by multiplication. The clopen argument in §3 gives a connected crossing of pairs of genuine rhombi. Taking Hausdorff limits of these crossings over the nested blocks puts both coordinates in $C$. Thus in every neighborhood of the chosen site there are such matched pairs over every sufficiently small closed positive band, with the labels in the same order.

There is no need to lose labels permanently. The full labeled preimage of $C$ is connected. The quotient by $\tau^2$ is a two-sheeted covering here, including at the ideal points where the two labeled gap slots differ. A clopen separation of the lift would have locally constant fiber counts, hence two single sheets over $C$. The map $\tau$ would permute the two connected sheets, so its square would preserve both, in conflict with the deck transformation. This proves the claim.

### D. A positive-size consequence and its precise limitation

At every $0<L<m_*$ the part of $C$ with $t>1$ and side at least $L$ contains a compact connected subset meeting **both long-gap parities at side $L$**. To see this, first use any of the nested invariant blocks of value one. The two boundary counts remain odd at the specified $L$ by continuation from smaller sides. The unique long gap persists throughout that lower band. If no component touched both parities at $L$, separate the two compact end sets by clopens. This contradicts the boundary rule in part C. Now pass to Hausdorff limits of the selected compact crossings. Their limits consist of genuine rhombi since the side stays at least $L$. A connected component of the two-sheeted lift maps onto the crossing, by the clopen fiber argument above. One can therefore keep the labels. The two different parity slots are adjacent among the four edges.

This positive-size crossing changes **which edge carries the long parameter gap**. It keeps the same diagonal longer. Reindexing one end by one step changes the diagonal inequality there, but gives no connection to that reindexed member in the positive-size locus. In the full compactified component both signs are present. Removing its zero-size points may disconnect them. No limit through those points is counted as a square.

## 7. Status and next work

The separate mechanisms are now explicit. In §§2–5 the horizontal span excludes visiting both caps, which keeps at least one actual pair separated. In §6 a positive lower bound can be retained for a change in the long gap, while both diagonal signs have been tied together only after admitting collapse. The remaining problem is to exclude that type of transfer as the sole connection, or to find another region with a positive separation estimate and an odd ratio crossing.

[RhombusSweep.lean](../SquarePeg/RhombusSweep.lean) verifies the coordinates, span, lower bounds, flat algebra, equal sides, diagonal comparisons and the implication from a connected ratio crossing to an inscribed square. The construction of the connected sets, localization, degree comparisons, compactification and endpoint selection are paper proofs. The earlier [fixed-base](normal-sweep.md) and [inward](inward-passage.md) arguments supply the stated inputs. This work does not claim a complete Lean proof of the geometric theorems or a resolution of the general conjecture.

**Review.** The lead developed the two-cap continuation and exact ratio calculation. Independent work covered the shifted width argument, fixed-length counterexamples, degree and localized components. Separate reviews checked the cap faces, flat root, label quotient, lift bounds, and the longer-strip extension. The team combined the geometric, topological and adversarial roles across two rounds. A separate ten-person session was not run.
