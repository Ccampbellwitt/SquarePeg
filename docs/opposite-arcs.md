# Simultaneous equations on opposite boundary arcs

December 28, 2026 · Square Peg research

**At a prescribed positive base length we can force the diagonals to be equal and perpendicular at the same placement.** The construction moves two of the four contacts. This can separate the diagonal midpoints. A square requires all three conditions together. The unrestricted conjecture remains open.

## 1. What stays fixed

Let $\Gamma$ be a continuous injection of the circle into the complex plane. Assume for contradiction that its image contains no square. For every sufficiently small prescribed $r>0$ the [previous theorem](connected-contacts.md) supplies a compact connected set $S$ of ordered parallelograms $X,Y,Z,W$ on the curve. Write
$$
q=Z-Y=W-X,\qquad |q|=r,\qquad p=Y-X=Z-W .
$$
The side length stays fixed. The two endpoints $Y,Z$ can vary between members of $S$. On $S$ the phase of
$$
U=|q|^2-|p|^2+2i\operatorname{Re}(p\bar q)
$$
has no continuous real argument. The test $U=0$ **on $S$** would give the requested square.

Our [new theorem](../SquarePeg/ArcBalance.lean) produces a sign $a\in\{i,-i\}$ and another compact connected family $T$. Each member comes from an original member of $S$ by inserting two actual points $B,C$ in the cyclic order
$$
Y,\ Z,\ C,\ W,\ X,\ B .
$$
The four marks we test are $B,Y,Z,C$. Their six distances have one positive lower bound on $T$. The same $a$ and length $r$ work throughout. Define
$$
P=Y-aq,\qquad Q=Z-aq,\qquad L=Y-B,\qquad R=Z-C,
\qquad D=R-L=Z+B-Y-C.
$$
Here $P,Q$ are the two predicted square corners. The vector $D$ is twice the difference of the diagonal midpoints.

| Coefficient $c$ | What is forced somewhere in the same $T$ |
|---|---|
| $0$ | $B=P$, so $B,Y,Z$ are three exact square corners. |
| $1$ | $C=Q$, so $Y,Z,C$ are three exact square corners. |
| $1/2$ | $B+C=P+Q$, so the opposite edge has the prescribed midpoint. |
| $(1+a)/2$ | $B-Z=-a(C-Y)$, so the two actual diagonals are simultaneously equal and perpendicular. |

Every row is an instance of
$$
(1-c)L+cR=aq. \tag{1}
$$
At any solution, $B=P+cD$ and $C=Q-(1-c)D$. In particular, **if $D=0$ at even one member of $T$, the square follows**. A common midpoint for the diagonals is different from the edge midpoint condition in the third row. In the last row a direct expansion gives the displayed diagonal relation. On this larger set $L$ and $R$ may differ, so the identity between the diagonal errors and the original side errors cannot be used without checking $D=0$.

## 2. Why the same rotation works

On $S$ put $F_a=(p-aq)\bar q$. The factorization
$$
 r^2 U=-F_i\,\overline{F_{-i}}
$$
implies that at least one $F_a$ has no continuous argument. Otherwise the difference of the two arguments plus $\pi$ would lift the phase of $U$. Neither factor vanishes on $S$ under square exclusion. Select that $a$ once, before asking for any coefficient.

For each original member, move $X$ forward to $Y$ through a fraction $t$ of its parameter gap, giving $B_t$. Move $W$ backwards to $Z$ through the same fraction, giving $C_t$. The continuous gap and periodic translation construction in [OrderedDeformation](../SquarePeg/OrderedDeformation.lean) makes this a continuous motion on $[0,1]\times S$, even at the parameter seam. The two open arcs are disjoint. At $t=0$ the two arms agree with $p$, and at $t=1$ they are zero.

Allow the coefficient $c$ to depend continuously on the placement. The complex function
$$
 H=((1-c)(Y-B_t)+c(Z-C_t)-aq)\bar q
$$
starts at $F_a$ and ends at the nonzero constant $-ar^2$. If $H$ never vanished, its unit direction would deform a phase without a real argument to a constant. This contradicts [homotopy invariance](../SquarePeg/RelativePhase.lean). Neither endpoint is a zero. Thus both real equations in (1) hold at one interior placement. This step does not require a path through $S$.

## 3. One connected family for two independent requests

Use
$$
 c(u,v)=\tfrac12((1+a)u+(1-a)v),\qquad 0\le u,v\le1 .
$$
The four rows of the table correspond to $(0,0),(1,1),(1/2,1/2),(1,0)$. Keep the compact image of the motion where (1) holds for some pair of parameters. It is compact by projecting the closed solution set including the two parameters. It avoids both endpoint faces in the motion. Every continuous pair of requests $u,v$ depending on the placement still has a witness there, by §2.

Take a minimal compact subset with that property. For each request its witness set is closed, so decreasing chains preserve the property by compactness. If the minimal subset split into two disjoint nonempty compact parts, paste a failing request on each part into a continuous request on the ambient space. The combined request would fail everywhere on the subset. This is the [connected selection proof](../SquarePeg/ForceComponent.lean). The result is $T$. Compactness and strict order give a positive lower bound on all six distances. The proof works for any continuous complex coefficient map of the parameter square, with the same $S,a$ and a possibly different $T$.

Under square exclusion $|D|$ even has a positive minimum on this selected $T$. Indeed a zero would force $B=P,C=Q$ by (1). The lower bound depends on the selected family. Sending the coefficient to infinity in other families need only make the two residuals nearly equal, which need not make either one small.

## 4. What would close the argument

The old and new sets carry different constraints.

| Family | Exact throughout | Missing at a potential square |
|---|---|---|
| Original $S$ | Common diagonal midpoint | Equal and perpendicular diagonals at one placement |
| New $T$ | One of the simultaneous matches in (1) | Common diagonal midpoint |

A way to finish at this scale would be to find an ordered pair of chords $YZ,BC$ with the same vector $q$ and $B=P$. Then $C=B+q=Q$ automatically. Equivalently, for the fixed vector $q$ write
$$
 A_q=\{y\in\Gamma:y+q\in\Gamma\}.
$$
The missing condition is $Y,Y-aq\in A_q$ for the same $Y,q$. The next section tightens what a failure of this condition would require on the **original** family.

## 5. A constraint on the original family, proved on paper

**Repeated parallel chords.** At every sufficiently small fixed $r$ we may choose the original winding family so that for some *single vector* $q$, two configurations have their $Y$ marks in different connected components of $A_q$, or two have their $X$ marks in different components of $A_q$. There must be at least three distinct components of $A_q$ at this vector. This conclusion uses square exclusion.

The proof below is separate from the Lean statement. A component of $A_q$ may be a single point. Requiring the same vector includes both direction and length.

### Choose short forward gaps

Use the parameter chart $\gamma$ of period one from the previous proof. In [the spacing path](../SquarePeg/PhysicalLevel.lean) the sum $\beta$ of the two forward gaps $Y\to Z$ and $W\to X$ increases from a positive number to $1/2$. In the proof of [the winding alternative](../SquarePeg/ContactTurn.lean) keep just the fixed-length roots on this actual path. This restricted set is compact by projection of the compact trace with $|q|=r$. If its phase lifted, extend the lift to the ambient tuple space and request the negative of its exponential on this path. The fixed-side crossing gives a contradiction on the restricted set itself. The compact component argument therefore still gives $S$ with nonliftable phase.

Both gaps are at most $1/2$. Fix $0<\delta<1/4$. By uniform continuity of the inverse embedding, for sufficiently small $r$ every chord of that length has forward gap either less than $\delta$ or greater than $1-\delta$. Hence the two forward gaps above are short. In $A_q$, the forward $+q$ chord starting at $Y$ has short gap, while the one starting at $X$ has long gap, since $W\to X$ is short. The two types cannot lie in the same connected component, by continuity of the gap. Thus a split in either role gives the third component.

Let $w>0$ be the minimum width of the curve over all directions. The width is continuous and vanishes only for a curve in a line, impossible for an embedded circle. Choose $\delta$ so that the modulus of continuity $\omega(\delta)$ of the periodic parametrization is less than $w/8$. Shrink the upper bound on $r$ also to make $2r<w/2$.

### Suppose neither role splits

For each attained $q$, enlarge the $Y$ projection of its fiber in $S$ to the component $J_q$ of $A_q$ containing it. Enlarge the $X$ projection in the same way to $K_q$. These sets are points or compact arcs, since $A_q$ is a proper compact subset of a Jordan curve. If the whole curve translated by $q$ lay on the curve, iteration would contradict boundedness.

The enlarged sets have closed graphs. To see this, take a converging sequence of directions and points in the corresponding enlarged components. Pass to a Hausdorff convergent subsequence of those components in the compact curve and also take convergent representatives of the original fibers in $S$. The limit continuum lies in the limiting translation intersection and meets the limiting projection. It belongs to the selected limiting component. This proves closedness. The graph of $K_q+q$ describes the reversed short chords $W\to X$ of vector $-q$.

### If the directions miss a point

The attained vectors form a compact interval of angles, possibly a point. Over this interval take the compact graph with fibers $J_q\times K_q$. Each point $(q,Y,X)$ gives actual boundary contacts $Y,Y+q,X+q,X$. The formula for $U$ in §1 with $p=Y-X$ is nonzero on the whole enlarged graph. A zero would give $p=\pm iq$ and a genuine square of side $r$, irrespective of parameter order.

The phase has a continuous argument on each fiber because a product of two arcs or points is contractible. Each such argument extends over the graph above a neighborhood of its angle. Extend the real function continuously by Tietze extension and correct it by the principal argument of the quotient between the actual phase and its proposed lift's exponential. That quotient is one on the fiber, so compactness keeps it off the cut above a small angle interval. Subdivide the full interval into finitely many closed subintervals carrying lifts. At each joint the lifts differ by a constant multiple of $2\pi$ on the connected fiber. Adjust by that constant and paste in order. This gives a real argument on the enlarged graph and hence on $S$, a contradiction.

### If the directions cover the circle

Fix any attained $q_0$ and any $Y_0\in J_{q_0}$. Put $n=iq_0/r$ and $H(s)=n\cdot\gamma(s)$. We claim that
$$
 n\cdot Y_0\le \min H+\omega(\delta).
$$

Write $q=r\exp(2\pi i\theta)$ and follow one full interval $[\theta_0,\theta_0+1]$ of angles starting at $q_0$. On the enlarged graph a continuous real start parameter is
$$
 s=\theta-\chi(Y,Y+q),
$$
where the [chart identity](../SquarePeg/ChartBundle.lean) is $\exp(2\pi i\chi(Y,Y+q))=(q/r)/\alpha(Y)$ and $\alpha(\gamma(s))=\exp(2\pi i s)$. Thus $\gamma(s)=Y$. The value at $Y_0$ at the end is the starting value $s_0$ plus one. Choose any lifted value $s_1$ at the half turn.

Over each closed half turn the graph is connected. A separation of the compact graph would project to disjoint nonempty closed sets covering an interval, since every fiber is connected. Hence every real number between $s_0$ and $s_1$ is a start admitting a short forward step with nonnegative change in $H$. Every real number between $s_1$ and $s_0+1$ admits a short forward step with nonpositive change.

On the first interval, for any $u<v$ in it, iterate available forward steps from $u$ until reaching or passing $v$. The fixed positive chord length gives a positive lower bound on step size by uniform continuity. The final overshoot is less than $\delta$. Consequently $H(v)\ge H(u)-\omega(\delta)$. On the second interval $H(v)\le H(u)+\omega(\delta)$. An interval of length at least one with either estimate would have oscillation at most $2\omega(\delta)$, by comparison with the two equal endpoint heights of a full period. That contradicts the minimum width. Therefore $s_0<s_1<s_0+1$. The first estimate from $s_0$ and the second up to $s_0+1$ prove the claim.

Apply the same proof to the short chords $W\to X$ with vector $-q$, using the connected fibers $K_q+q$ and the opposite normal $-n$. At every original placement this yields
$$
 |W-Y|\ge n\cdot(W-Y)\ge w-2\omega(\delta).
$$
Here the argument starts at that placement's vector. But $S$ has an equal-sided placement, since the phase of $U$ cannot omit the imaginary direction. There $|W-Y|\le2r$, which contradicts the chosen bounds. This rules out the second case too and proves the split.

**What the split leaves open.** Multiple components of a curve intersecting a translate can occur. The argument forces the split within one winding family, but does not give the spacing $aq$ between two starts. No bound uniform as $r\to0$ was used for the separation of the four moving contacts.

### Can the two equations hold on the original family after averaging?

Here is a further paper consequence for that same $S$. Use the sign $a$ chosen in §2. Either there are at most three original configurations, all with exactly the same vector $q$, such that
$$
 \lambda_1 p_1+\cdots+\lambda_m p_m=aq,\quad
 1\le m\le3,\quad \lambda_j>0,\quad \sum_j\lambda_j=1,
$$
or **each of the four vertex projections of $S$ covers the whole curve** and the phase of $F_a$ is the phase of an integer power of $q/r$ times a phase with a real argument. The exponent in that alternative is nonzero. In particular a winding family confined to a proper arc satisfies the averaging conclusion.

To prove this, suppose $aq$ is outside the convex hull of the $p$ values at each fixed $q$. The hull is compact. A closest point to $aq$ gives a strict separating direction, so all values of $F_a$ on that fiber lie in one open half-plane through zero. By compactness the same strict test works over a neighborhood of $q$. Combine finitely many local unit normals using continuous weights supported in their respective neighborhoods and summing to one. For instance use normalized distances to the complements in the space of attained vectors, using constant weight one before normalization for a neighborhood equal to the entire space. At each vector the result has positive dot product with every corresponding $F_a$. Normalize it to a continuous unit vector $N(q)$. Then $F_a/N(q)$ lies in the right half-plane and has a continuous argument.

If the attained vectors miss a direction then $N$ lifts on their interval, which is impossible. On the full circle, lift $N$ over a turn, subtract its integer increment times the angle, and descend. This expresses $N$ as $(q/r)^k$ times a phase with a real argument. Since $F_a$ has no lift, $k\ne0$ and $q/r$ itself has no lift. If any vertex missed a point of the curve, that vertex would have a real start parameter on $S$. Adding successive continuous parameter gaps would give a real start for $Y$, and the chart identity would lift $q/r$, a contradiction.

In the convex hull case the bound of three follows by elementary affine dependence in the plane. Any positive convex combination with more terms has a nontrivial affine dependence. Adjust its coefficients along that dependence until the first coefficient reaches zero and repeat. The same reduction shows compactness of the hull, as the image of a compact set of triples and weights. One term alone gives the square. With two or three terms the average need not be an actual chord displacement. An averaging result at a common vector therefore narrows the problem without settling it.

## 6. A polygon that answers all the requests yet misses the target on every selected base

This example tests how much of the original winding information we can discard. Join the following vertices in order and close the polygon.
$$
 (-1/2,0),\ (3/2,0),\ (3/4,3/4),\ (3/4,5/4),\ (1,3/2),\
 (0,3/2),\ (0,3/4).
$$
The left and right sides are disjoint graphs of horizontal position against height, so this is a Jordan polygon. Fix $a=-i$. For any $c=s+it$ in the coefficient square of §3 we have $0\le s\le1$, $|t|\le1/2$. Identify coordinates with complex numbers. Take
$$
 Y=-s/4,\quad Z=1-s/4,\quad X=3i/2,\quad W=1+3i/2,
$$
$$
 B=i(1+t/4),\qquad C=3/4+i(1+t/4).
$$
The original four marks form a parallelogram. The six marks occur in the required cyclic order. All six distances among the four moving contacts are at least $3/4$. Direct substitution gives
$$
 q=1,\qquad D=1/4,\qquad (1-c)L+cR=-i.
$$
Every requested coefficient is realized continuously. Even a continuous pair of requests depending on the placement is met. Compose those requests with this explicit parametrization by $(u,v)$ to get a self-map of the closed parameter square. Brouwer's fixed point theorem gives a match.

At $c=(1-i)/2$ the actual diagonals are equal and perpendicular, yet their midpoints differ by $1/8$. In fact no selected $YZ$ supports a square on this polygon. The other two corners would have height $1$ or $-1$. At height $1$ the only points on the curve are $3/4$ apart, and at height $-1$ there are none.

This example only tests the conclusions about the moved family. The original parallelograms here form an interval with a continuous error argument. We do not impose the synchronized parameter fractions of the motion in §2. The polygon contains squares on other bases. For example, the four points with horizontal coordinates $0,3/4$ and vertical coordinates $0,3/4$ form one. The [earlier polygon](connected-contacts.md#7-why-winding-and-distinctness-alone-cannot-close-the-gap) separately tests the inference from winding alone on the original set.

## 7. Verification and next step

The Lean entry points are `ArcBalance.square_or_simultaneous` and `ArcBalance.square_or_sweep`. They start with continuity and injectivity of a circle map. The proof of `midpoint_finish` checks the square implication at any coefficient. The [audit](../scripts/lean/ContactChecks.lean) includes all eighteen theorems of the new module and the strengthened motion theorem in OrderedDeformation. The identities and uniform separation in §6 are formalized. The polygon placement, the fixed point application and §5 are paper arguments.

The next target is to force a single actual displacement $aq$ where the averaging alternative currently gives up to three. The full-coverage case also requires an argument. An intermediate value argument on the union of these components is invalid. A proof must supply a connection on which the other required chord equation remains true, or a separate obstruction to that split.

The team combined the planned roles into four assignments. The lead developed the moving-arc construction, integrated the proofs and formalized them. The filling assignment independently tested complex coefficients, the chord assignment developed the component split, and the rigidity assignment explored finite anchor restrictions. The split uses no anchor hypothesis.
