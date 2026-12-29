# Square Peg · Finite transfers and the limit at zero side length

December 28, 2026 · Research checkpoint for Ccampbellwitt/SquarePeg, following the slanted support selection.

**A square theorem.** Every Jordan curve contained in a nonobtuse triangle and passing through all three vertices inscribes a nondegenerate square. More generally, three supporting right angles suffice. Section 7 gives the proof.

**The general conjecture remains open.** Suppose a Jordan curve has no inscribed square. We obtain the following consequences.

- On a fixed range of separated configurations we can choose a finite route with a positive minimum distance between every pair of corners. Arbitrary local transfers can still cycle.
- On the full open cylinder, we can arrange that both ends of a route converge to individual points on the curve. The side tends to zero there.
- A separate argument gives one connected family with **three genuine boundary contacts** at every parameter gap between zero and one. Away from at most two exceptional points, the two base marks cover the curve locally at positive size. The remaining corner is inside.

The full-cylinder and exact limiting arguments are paper proofs. Section 8 identifies the Lean results and external inputs.

## 1. What keeps all four vertices distinct

Let $\gamma:\mathbb R/\mathbb Z\to\mathbb C$ be an embedding, with image $\Gamma$. Let $\rho$ be signed distance to $\Gamma$, positive in its bounded complementary domain. Use the open cylinder $D=S^1\times(0,1)$ of ordered distinct parameters. For $(s,h)\in D$ put

$$
 B=\gamma(s),\quad U=\gamma(s+h),\quad L=|U-B|,\quad
 P=B+i(U-B),\quad Q=U+i(U-B).
$$

The corners $B,U,Q,P$ form a square. The six distances are four copies of $L$ and two of $\sqrt2 L$. Thus **a lower bound for $L$ protects all six distances**. The marks $B,U$ are always on $\Gamma$. Test the other corners by

$$
 p=\rho(P),\qquad q=\rho(Q),\qquad F=p+iq.
$$

A solution requires $p=q=0$ at the same point of $D$. Suppose there is no solution. Then $z=F/|F|$ is continuous on $D$. By [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340), its winding on a generator is odd. Reversing both distance signs does not change this. We only need that the half-turn loop $h=1/2$ admits no continuous real argument for $z$.

In an earlier transfer, a jump on one side of a parameter rectangle, together with zero net jump on the opposite side, forced a jump on a lateral side. That rule has no built-in direction of progress. For example, the abstract phase

$$
 \exp\big(i\pi+2\pi i(1-u)(1-v)\big),\qquad 0\le u,v\le 1
$$

has a jump on the bottom and left edges, with zero jumps on the other two. Starting from the bottom forces the left, and starting from the left forces the bottom. This tests the logic of the rule alone. No realization by a Jordan curve is assumed.

## 2. One component carries winding

Set $V=\{p>0,\ q>0\}\subset D$. Each component $O$ is open and path connected. Define

$$
 R_O(x)=\begin{cases}z(x)^4 & x\in O,\\ 1 & x\notin O.\end{cases}
$$

At a frontier point in $D$, the two readings are nonnegative and exactly one vanishes. There $z^4=1$, so $R_O$ is continuous.

**Selection.** At least one $R_O$ has nonzero degree. On the compact half-turn loop, cover the set where $z=e^{i\pi/4}$ by finitely many components of $V$ and form the product $R$ of their tests. Outside them $z/R$ misses $e^{i\pi/4}$ by construction. Inside one of them, $z=e^{i\theta}$ with $0<\theta<\pi/2$ and $z/R=e^{-3i\theta}$, which also misses that value. Thus $z/R$ has a real argument. If all factors had arguments on the loop, so would $z$. Fix an essential component $O$ once and for all.

**Degree refinement on paper.** Every nonzero component degree is $+1$ or $-1$. On the universal cover of $D$, lift $R_O$ in turns to $r$. A deck shift adds its degree $d$. If $d\ne0$, the image of $r$ is all of $\mathbb R$ by connectedness and unboundedness in both directions. On each component over $O$, $r$ stays in one interval $(k,k+1)$ because $R_O\ne1$ there. Deck shifts act transitively on those components by path lifting in $O$. Every half-integer must occur over $O$, so every integer $k$ occurs in a single residue class modulo $|d|$. Hence $|d|=1$. All nonzero factors hit the middle angle on the half-turn loop, so only finitely many occur. Their signed degrees sum to the winding of $z$.

## 3. Uniformly many motions at positive size

Use the marked phase $M=-R_O$. Its level $M=1$ consists exactly of configurations in $O$ with $p=q>0$. Call these configurations balanced.

In a rotated frame $(X,Y)$ take $U$ maximizing $X$ and $B$ maximizing $kX+Y$. The earlier slanted support argument gives a negative $k_0$ and a positive $\varepsilon$ valid for every $k\le k_0$. At support pairs the original readings avoid the closed first quadrant. The new phase is therefore constantly $-1$ there. Apply the same support sweep to $M$, which still has nonzero winding. A gap is a one-mark motion between consecutive support contacts on the arc avoiding the fixed mark. The selected gap has $L\ge\varepsilon$ throughout and a nonzero change of lifted argument of $M$ between its ends.

Before the first change of one full turn in either direction, take the last occurrence of the initial lifted value. Between these occurrences of $-1$, the phase never returns to $-1$. Hence the open passage lies in $O$. The argument of $z$ there lies between $0$ and $\pi/2$ and extends to the endpoints in the closed quadrant. Since $M=-z^4$ on the passage, the lifted change of one full turn forces opposite endpoint axes. The passage starts and ends strictly inside the gap since the support pairs avoid the closed quadrant. In one order or the other it goes through

$$
 (p=0,\ q>0)\quad\longrightarrow\quad(p=q>0)
 \quad\longrightarrow\quad(p>0,\ q=0).
$$

These are two genuine third contacts at different configurations. This argument selects a jump of the component test. Other components may cancel it in the original net jump on that particular gap.

**Finite moves.** Fix $x\in O$ and any $\delta>0$. All balanced points of $O$ with $L\ge\delta$ form a compact set $K$. Indeed $L\ge\delta$ cuts out a compact subset of the parameter torus away from the diagonal, and $M=1$ is closed there. Write $m=\min(L,p,q)$. Every point of $K$ is joined to $x$ inside $O$ by a compact path on which $m$ has a positive minimum. The open path components containing $x$ in $\{m>r\}$, for small $r>0$, increase to cover $K$ as $r$ decreases. Compactness gives one $r>0$ sufficient for every point of $K$.

Cover this open region by products of open path-connected arcs. A step between two points in the same product can move the first mark with the second fixed, then the second with the first fixed. Every intermediate pair stays in that product. The set reachable from $x$ in finitely many steps is open and relatively closed in its component, because a product meeting the reachable set lies wholly in it. Sets reachable within $n+1$ steps are open and increasing, allowing a repeated point. Compactness of $K$ gives a common $n$.

Thus any two points of $K$ can be joined through $x$ in **at most $4(n+1)$ single-mark motions**, with $L,p,q>r$. In particular take $\delta=\varepsilon$ for all the selected tilted passages. Their contact endpoints can be joined to the chosen balanced points along the original passages with $L\ge\varepsilon$. One reading vanishes at a contact, so the strict interior margin is claimed only on the connecting product motions. Balance need not persist during those motions. Neither $r$ nor $n$ is asserted to be independent of $\delta$.

**Prescribed angles.** More generally let $T$ be a compact connected metric space and $g:T\times S^1\to D$ continuous, with one slice equal to the half-turn loop. For any continuous $a:T\times S^1\to(0,\pi/2)$, one compact connected set of parameter pairs projects onto all of $T$, lies over $O$ and satisfies $z(g)=e^{ia}$. The three quantities $L,p,q$ have a common positive lower bound there. Apply the earlier spanning-level theorem to $M(g)e^{-4ia}$ at $-1$. The exponential correction has a real argument, so essentiality persists. In $O$ the fourth power is injective on the open quadrant. In particular $g(h,s)=(s,h)$ works on every closed gap band containing $1/2$, in the cylinder coordinates of Section 1.

## 4. How to follow signed jumps without cycling

**From an ordinary jump to a component.** Consider a generator loop whose visits to the closed first quadrant occur on disjoint open one-mark arcs with endpoints outside that quadrant. Count full passages through $V$ from one axis to the other, with sign $+1$ for increasing angle and $-1$ for decreasing angle. Excursions returning to the same axis contribute zero. Only finitely many component intervals of the preimage of $V$ hit the middle angle, since they give a disjoint open cover of that compact level. Thus the signed count is finite even if there is backtracking within an interval.

Make a bipartite graph of the participating one-mark arcs and components of $V$, with a signed edge per full passage. The sum on each arc is its ordinary corrected jump in turns, using a cut at the middle angle. Moving that cut to angle zero leaves the difference unchanged at the safe endpoints. The sum at each component is the winding of its $R_O$ on the loop, by the fourth-power formula. The total is nonzero. Some connected part therefore has nonzero sum, so it contains both an arc with nonzero ordinary jump and an essential component. They are linked by a finite path. Traversing an arc may leave $V$. Between visits to the same component one can use Section 3 at the balanced points. This connects the two selection rules without identifying their chosen gaps.

One can construct such a loop from the convex hull. Here are details to avoid a regularity assumption. In positive hull order, choose one contact at each of a fine cyclic mesh of outward normals and discard consecutive repetitions. The angular width of every normal cone is bounded by $\beta<\pi$, uniformly, since the hull contains a disk and has finite diameter. Take mesh spacing $d$ with $\beta+2d<\pi$, sufficiently fine that there are at least three distinct chosen contacts $v_i$. The order of all contacts on the curve agrees with hull order up to reversal. Otherwise disjoint arcs would join alternating boundary points of a disk, which planar separation forbids. Extra boundary touches can be moved slightly inward on disjoint compact arcs while keeping the four endpoints fixed.

Run $(U,B)$ from $(v_i,v_{i+1})$ to $(v_i,v_{i+2})$ to $(v_{i+1},v_{i+2})$ using the corresponding simple arcs on $\Gamma$, then repeat cyclically. Each mark traverses the curve once without collision, giving a generator up to orientation. The last sampled normal at $v_i$ and first at $v_{i+2}$ are separated by at most $\beta+2d$. Intermediate hull contacts admit supporting normals in that ordered interval by convexity. Whenever both marks are on the hull the normals can therefore be taken in order, separated by $0\le\alpha<\pi$.

With $U$ on a right support, write $s'=X(U)-X(B)\ge0$, $b'=Y(B)-Y(U)$. For $0<\alpha<\pi$ set $k=\cot\alpha$. Support at $B$ gives $b'\ge ks'$. If both predictions are in the hull, applying the right support to $Q$ and the other support to $P$ gives $b'\le0$ and $s'+kb'\le0$. For $s'>0$ this is impossible for either sign of $k$. For $s'=0$ it forces identical marks. If $\alpha=0$, the order along the right face gives $b'>0$, also impossible. The remaining visits are on open recessed arcs of the moving mark with safe endpoints, as required.

**Transport between loops.** Two equally oriented generator loops in $D$ are homotopic there, by interpolating real lifts of their first coordinates and their gap coordinates. The homotopy image is compact and has $L$ bounded below. Tile its parameter annulus finely. On each oriented edge lift $R_O$ in turns to $r$ and put

$$
 J(e)=\lfloor r(\mathrm{end})-1/2\rfloor-
       \lfloor r(\mathrm{start})-1/2\rfloor.
$$

This is independent of the lift. Reversal negates the jump, subdivision adds jumps, and a nonzero edge contains an exact balanced point, even if it occurs at an endpoint. Each closed tile admits one lift, so its boundary sum telescopes to zero. Tiles meeting the balanced level map into $O$ for sufficiently fine mesh, by compactness.

Use one graph vertex per tile and one for each boundary circle. Give each tile's outgoing dual edges the jumps of its oriented boundary. Opposite incidences cancel. Orient the two boundary vertices as source and sink according to the sign of the net flux. If the reachable set omits the sink, summing its divergences leaves a positive outgoing edge. Each expansion therefore adds a vertex. With $N$ vertices the sink is reached in **at most $N-1$ positive steps**. Only the finite graph argument and telescoping are formalized here.

To keep full passages at the ends, split each boundary at the ends of the finitely many intervals of visits to $O$ hitting the middle angle. Insert a vertex per such interval and connect it to its boundary vertex by the signed sum on the interval. Complementary pieces have zero flux across the cut. An interval with a nonzero sum is a full passage. A simple source-to-sink route begins and ends with these. At intermediate visits one can connect active points within the interval or tile. This proves existence of a finite route after cancellation. It makes no assertion that each possible sequence of local choices terminates.

## 5. A route across the full cylinder

This and the next section are paper arguments. Fix a continuous request $a:(0,1)\to(0,\pi/2)$ and put

$$
 W=R_O e^{-4ia(h)},\qquad C=W^{-1}(1).
$$

The set $C$ is relatively closed in $D$, lies in $O$, and solves $z=e^{ia(h)}$. Let $N$ be any open neighborhood of $C$ contained in $O$. There is a continuous path in $N$, parametrized by $\mathbb R$, with $h\to0$ at one end and $h\to1$ at the other. It visits exact hits in successive tiles. Between hits the path may depart from the requested angle.

Partition the cylinder into compact horizontal strips with seams accumulating only at $0$ and $1$, including the seam $h=1/2$. Tile each strip finitely and finely enough that any closed tile meeting $C$ lies in $N$. This is possible by compactness within each strip. Subdivide common edges at all neighboring vertices. The resulting tiling is locally finite. Use the signed jumps of Section 4 for $W$, now with cut at $1$, so take differences of $\lfloor r\rfloor$.

Replace each nonzero dual edge by as many oriented units as the absolute jump. At each tile the numbers entering and leaving agree. Match them bijectively. The resulting orbits are cycles or doubly infinite trails with no unit used twice. A compact band meets finitely many tiles and units, so each infinite tail eventually leaves every compact band. Adjacent tiles share an edge, hence a tail tends to one of the two ends.

Across the central seam the signed total is $\pm1$ by Section 2. Only finitely many units cross that seam. On each orbit the signed crossing count telescopes as the change in the indicator of the upper half. Cycles and trails returning to the same end contribute zero. Some trail must go from end to end. Join selected cut hits on its successive edges within each closed tile. The resulting path has the asserted limits. Each compact segment in a tile can, if desired, be replaced by finitely many one-mark moves in product neighborhoods inside $N$. Choose the neighborhoods within that strip and its two neighbors to preserve escape at the ends.

Since $L$ tends uniformly to zero as $h\to0,1$, only finitely many of these moves meet any fixed region $L\ge\delta>0$. All corners are distinct at every finite time. One can insert a finite detour inside $O$ to any chosen balanced configuration and back without changing the tails, allowing the detour to leave $N$.

## 6. Preventing the shrinking ends from wandering

We now choose the angle and neighborhood in Section 5. At each end independently we can approach either contact type. Consider $A=\{q=0,p>0\}=\{z=1\}$, closed in $D$. Its configurations give genuine right-isosceles triangles $B,U,Q$ on $\Gamma$.

**Disk barrier.** For each $\eta>0$ there is a cutoff $\lambda>0$ such that $A\cap\{L\le\lambda\}$ has a finite relatively clopen partition with both base parameters in a common arc of parameter length less than $\eta$ on each part. We recall the [earlier argument, Section 5](https://github.com/Ccampbellwitt/SquarePeg/blob/869838df76830e111cfdabdbc326c2532bc02aeb/research/2026-12-15-c4-paired-level.md).

For small legs the three parameters lie on a short arc by uniform continuity of $\gamma^{-1}$. Start their local order after the unique gap greater than half a turn. Translate the middle vertex to zero and call the other two vectors $v,w$. They satisfy $v\cdot w\ge0$. Follow the long positive curve arc between the outer vertices and close it by a straight chord. The loop misses zero. Its winding about zero is locally constant because near each triangle the order is fixed and the loops vary continuously away from zero.

If a disk with center $c$ and radius $|c|$ is tangent at this middle vertex and disjoint from $\Gamma$ in its interior, suppose the short arc lies in the open ball of radius $|c|$ about zero. The long arc misses $[0,c]$. The closing chord misses the ray towards $c$. Indeed, if $av+bw=tc$ with $a,b,t\ge0$ and $a+b=1$, dotting with $v$ and using $2v\cdot c\le |v|^2$ yields $2a\le t$. Likewise $2b\le t$, so $t\ge1$, impossible by the radius bound. Move the winding reference point to $c$, then replace the closing chord by the short arc inside the ball about zero. This gives the winding of the entire Jordan curve at $c$.

Interior and exterior disk tangencies are both dense, by taking nearest points to centers approaching any boundary point from the chosen domain. Choose finite lists of each kind with parameter gaps less than $\eta/4$. Take $\lambda$ small enough that the short arcs have parameter lengths less than $\eta/4$ and diameters below all the chosen radii. The zero-winding class avoids the interior list at the middle vertex. The nonzero class avoids the exterior list. Partition by local order, zero versus nonzero, and complementary interval of the missed list containing the middle vertex. These choices are locally constant. Enlarging each interval at both ends by the short-arc bound proves the claim.

**Extension off the contact set.** Take $\eta_j=2^{-j}$, with decreasing cutoffs $\lambda_j\to0$. For each $j$ the finitely many parts are closed in $D$. Give them disjoint open neighborhoods $N_{ji}$ in $D$ still keeping both marks in their assigned open short arcs. This uses normality of the metric space and the strict slack in the arc lengths. Put

$$
 V_*=\bigcap_j\left(\{L>\lambda_j\}\ \cup\ \bigcup_i N_{ji}\right).
$$

This is an open neighborhood of $A$ because around any point of $D$ only finitely many conditions matter. Along a continuous tail in $V_*$ with $L\to0$, for each $j$ the entire sufficiently late tail belongs to a single $N_{ji}$ by connectedness. Both parameters therefore converge to the same point. The other axis uses the triangle $B,U,P$ and the same argument.

On each compact strip the portion outside $V_*$ is compact and its $z$-image misses $1$. Thus sufficiently small positive requested angles force all exact hits on this strip into $V_*$. Near an end, choose seam values smaller than the tolerances of both adjacent strips and tending to zero, then interpolate linearly. For the other axis apply this to $\pi/2-a$. One may set $a=\pi/4$ on a central band with transitions on unused strips. Choose $N$ inside $O$ imposing the appropriate neighborhoods on closed end bands. It may also impose $a/2<\arg z<2a$ near a zero-angle end, or the corresponding inequality for $\pi/2-\arg z$ near the other axis.

Section 5 now gives a route whose two ends **each converge to a single point of $\Gamma$**. These two points may differ. In particular an endless chain of moves on this route cannot keep a fixed positive side length, or keep circling $\Gamma$ while shrinking. At either end all four corners merge. The route passes through configurations with strict interior readings, so this limiting equality by itself gives no inscribed square.

## 7. At most two missed points and a square theorem

**Two short arcs suffice.** Let $K$ be any connected subset of the ordered-pair cylinder meeting both $h=\delta$ and $h=1-\delta$, where $0<\delta<1/2$. Choose one pair at each of these two levels. Every parameter missed by both base projections of $K$ is in one of two open arcs of length $\delta$.

Indeed a missed parameter cuts the circle at a place where neither mark ever appears. The order of the two marks in this cut circle cannot change on $K$ since they remain distinct. The cut therefore lies either in every forward arc from $B$ to $U$, or in every reverse arc. In the first case use the chosen pair at $h=\delta$, in the second the pair at $h=1-\delta$. This gives the two claimed arcs. Lengths here are fractions of a parameter turn, with no arclength assumption.

**Three supporting right angles force a square.** Suppose there are three distinct points of $\Gamma$ such that, for each point, a closed quadrant based there contains the entire curve. The three quadrants may be rotated independently. Then $\Gamma$ inscribes a nondegenerate square.

To prove this, apply Section 3 under square exclusion with $a=\pi/4$ on $[\delta,1-\delta]$. Choose $\delta$ smaller than the least circular parameter distance between the three points. The two short arcs can omit at most two of them. Thus one of the points occurs as $B$ or $U$ at a balanced configuration with $p,q>0$.

A quadrant containing the curve contains its closed Jordan domain. At its vertex, the two adjacent sides of our square are perpendicular. One adjacent vertex is the other base mark and the second is a strictly interior prediction. In quadrant coordinates the vector to the first has nonnegative coordinates and is nonzero. The vector to the second has both coordinates strictly positive. Their dot product is positive, contradicting perpendicularity. This proves the theorem.

For example, this applies to **every Jordan curve contained in a nonobtuse triangle and passing through all three vertices**, regardless of the behavior of the curve between those vertices. The input about the winding in Section 1 is external to Lean. No priority claim is made.

### One connected family of exact three-contact configurations

Here is a separate paper consequence. Fix the same $O$ as before. On every band $[\delta,1-\delta]$, use the prescribed-angle conclusion with constant $a_n\downarrow0$. In the compact band take a Hausdorff-convergent subsequence of the compact connected sets. The limit is compact and connected, meets every level of the band, and lies in the relative closure of $O$. Continuity gives $z=1$ throughout the limit. Since $F\ne0$ on $D$, we have **$q=0$ and $p>0$**. Thus $B,U,Q$ are on the curve and $P$ is strictly inside. Both $L$ and $p$ have strictly positive minima on this band family. Taking angles tending to $\pi/2$ gives the complementary result with $P$ on the curve. The two limiting families need not meet.

We can keep a single connected family over all scales. Set $\delta_j=2^{-j-2}$ for $j\ge1$ and write $D_j$ for the band $[\delta_j,1-\delta_j]$ with its circle factor. For each $n$ choose one compact connected exact crossing in $D_n$. Inside it choose a compact connected crossing of $D_{n-1}$, and continue down to $D_1$.

For this restriction step, intersect a compact connected crossing with the smaller closed band. If no component meets both faces, the intersection splits into two disjoint compact pieces containing the respective face sets. Indeed, in a compact metric space components are intersections of their clopen neighborhoods. For each point on the first face choose such a neighborhood disjoint from the second face by compactness, then take a finite union covering the first face. Adding the portions below and above the smaller band to the corresponding pieces would disconnect the original crossing. This is impossible.

For each fixed $j$ take a Hausdorff limit on $D_j$ by a diagonal subsequence in $n$. The resulting crossings $K_j$ still satisfy $K_j\subset K_{j+1}$ because inclusion is closed under simultaneous Hausdorff convergence. The union $K$ is connected, is made of exact three-contact configurations, and has every $0<h<1$. This gives a connected set without asserting it admits a path through all levels.

Write $H_j$ for the **union** of the two base parameter projections of $K_j$. Put

$$
 E=S^1\setminus\bigcup_j\operatorname{int}(H_j).
$$

For $e\in E$ choose $e_j\notin H_j$ tending to $e$. On an infinite subsequence these points always lie in the forward arcs of every pair in $K_j$, or always in the reverse arcs. By nesting, each fixed pair in $K$ eventually belongs to every $K_j$. Passing to the limit, $e$ belongs to every closed forward arc in $K$, or to every closed reverse arc. The first intersection has at most one point since $h$ can approach zero, and the second has at most one since $h$ can approach one. Therefore $|E|\le2$.

Every compact subset of $S^1\setminus E$ lies in one $H_j$, by the increasing open cover. Its points occur as one or the other base mark in this same family with **uniformly positive side length and fourth-corner distance** for that compact subset. The bound may shrink as the subset expands.

If two distinct exceptions occur, call the forward one $e$ and the reverse one $f$. All marks converge to $e$ at the $h\to0$ end and to $f$ at the $h\to1$ end, since the corresponding closed arcs shrink around those fixed parameters. The first mark stays on the closed positive arc from $f$ to $e$, and the second on the complementary closed arc. Connectedness and the two limit positions force each projection to contain the entire open arc on its side. The argument does not require that either exception is actually absent at every positive size.

## 8. Verification and the remaining problem

| Scope | Evidence |
|---|---|
| Selection of an essential component, uniform positive margins and finite moves | Lean modules QuadrantComponent, UniformBridges and FiniteTransfers |
| Localized gap, opposite third contacts and the common reference configuration | ComponentPassage and ProtectedTransfers, including the theorem protected_passages |
| Compact connected prescribed angles and balanced bands | PrescribedTransfers |
| Finite signed-flow bound and cell telescoping | SignedTransfers. Construction of the geometric flow is on paper |
| Two-arc coverage, balanced occurrence of one of any three marks, right-angle exclusion and the resulting square | ThreeMarks, RightAngleSupport and ThreeSupports, culminating in square_of_three_supports |
| Component degree refinement, ordinary-jump comparison, tilings, stationary tails and exact three-contact limits | Paper arguments in Sections 2 and 4–7 |

The formal statements take a continuous embedding, a continuous defining function with the indicated zero set and compact nonnegative region, and the stated nonliftability hypothesis where used. The square theorem takes nonliftability under square exclusion. The Jordan-domain interpretation and Hugelmeyer's winding theorem remain external. Hugelmeyer's proof of Theorem 1 already gives an end-to-end path with the other two corners inside. Sections 5–6 address the choice of angle, component and limiting behavior of such a path.

**What remains.** The positive bounds control specified compact ranges. A general curve need not have three supporting right angles. The argument still allows the two axis families to remain disjoint at every positive size while both predicted distances approach zero as the base shrinks. To complete this route one must rule out that separation for the same Jordan curve, or find a positive-size configuration where both readings vanish. A sequence of shrinking three-contact configurations does not establish that step.
