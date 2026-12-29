# Why successive sharp bends cannot cross a good two-ray scale

December 28, 2026 · Square Peg research · Paper proof with selected Lean checks

**Conclusion.** The single-arm alternative in [the earlier two-ray test](arms-at-small-scales.md) is impossible. At one selected landing of a hypothetical square-free Jordan curve, every sufficiently small scale fails that two-ray test. This needs no clean mark, length bound, graph, or supporting corner. There is also a version allowing radial backtracking at every scale. A complementary result [matches opposite signs](matched-ends.md) and forces four distinct boundary contacts at prescribed small sizes for a family of parallelograms. The unrestricted conjecture remains open.

## 1. The global input and the excluded configurations

Write $i$ for positive quarter turn. Suppose a Jordan curve $\Gamma$ has no inscribed square of positive side. Use the [leg selection argument](arms-at-small-scales.md#selecting-a-point-from-a-global-crossing), which uses [Hugelmeyer's odd winding lemma](https://arxiv.org/pdf/2301.01340). There is an increasing union of compact connected families of genuine triples with an end approaching some $p$ in the order below. In the notation of [the matching argument](matched-ends.md), use $A=Y,B=Z,C=X,Q=W$. Take the inside sign for positive cyclic order and the outside sign for negative cyclic order. Traverse the curve positively in the first case and negatively in the second. Then locally, near the selected end,
$$
 A,B,C\ \text{occur in this order},\qquad
 C=A+i(B-A),\qquad Q=B+C-A.
$$
The three genuine marks are distinct, $B$ is an acute vertex, and $Q$ belongs to the component on the **left** of this traversal. We use a sequence of such triples converging to $p$ and one fixed triple away from $p$ in the same exhaustion. The sequence need not be a path.

Measure the two arms from $p$, and call their respective parameter directions toward and away from $p$ incoming and outgoing. Translate $p$ to zero. We exclude each of the following possibilities at this selected point.

1. **Ordered approximations at arbitrarily small scales.** In units of $R$, the two arms have outward labels $s\in[0,6]$ and lie within $\varepsilon$ of $s e_-$ and $s e_+$ respectively at each label. The rest of the curve misses the closed disk of radius 4. With $e_\pm$ unit vectors, put $\sigma=|e_--e_+|/2>0$ and require $0<4096\varepsilon\le\sigma^2$. This is precisely the earlier approximation hypothesis.
2. **Radial approximations at every sufficiently small scale.** On two fixed local arms, at every sufficiently small $R>0$, there are unit vectors and $\varepsilon,\sigma$ as above such that
$$
 |z-|z|e_\pm|\le\varepsilon R
 \quad\text{for each mark on its corresponding arm with }|z|\le4R.       \tag{1}
$$
There is no ordering requirement on the radii. All visits count. The vectors and tolerances may vary with $R$.
3. **A shared direction with one controlled arm.** Both arms approach the same limiting direction and at least one is locally a Lipschitz graph over it of constant less than $\sqrt2-1$. The other may fold. More generally, on the graph arm it suffices that all chords oriented away from $p$ in arm order lie in a fixed sector of aperture strictly less than $\pi/4$.

In particular if **every** point of the curve passes at least one of these three tests, there is a positive-side inscribed square. The tests can vary from point to point. Distinct limiting outward directions suffice in (1) by uniform convergence on the punctured arms. For a turning example, take directions at radius $r$ with angles $b\sin(\log\log(1/r))\pm\eta/2+o(1)$, with $b>0$ and $0<\eta<\pi$. The error in (1) divided by $R$ tends to zero. First use the trivial bound $2a$ for $r<aR$, then uniform small angular changes on $[aR,4R]$ for fixed $a>0$. Both directions may fail to converge.

## 2. A winding obstruction on one embedded arm

Consider a simple arc, and a connected family of triples in it with $B$ between $A$ and $C$ in arc order. Add a fixed return from the end to the start, avoiding all the middle marks. For each triple follow this closed curve with the short subarc between $A$ and $C$ containing $B$ replaced by its straight chord. Its winding $N$ about $B$ is an integer constant on the family. Indeed the chord misses $B$ by the strict acute angle, the remaining parts miss $B$ by injectivity and the return condition, and the loops and reference points vary continuously. This argument uses no regularity or length.

Let $b$ be any center with $B$ nearest on the arc. Suppose the return misses $[B,b]$. The new chord also misses $[B,b]$. To see this, translate $B$ to zero and write $v=A-B,w=C-B,c=b-B$. A hit gives
$$
 a v + d w = t c,\qquad a,d\ge0,\qquad a+d=1,\qquad 0\le t\le1.
$$
The empty open disk gives $2v\cdot c\le|v|^2$ and $2w\cdot c\le|w|^2$. Dot with both endpoints and use $v\cdot w>0$. This gives $2a\le t$ and $2d\le t$. Both would have to be equalities with $a=d=1/2$, where both inequalities are strict. In particular the segment exclusion itself needs **no radius bound**. The rest of the arc after replacement misses the segment since its points are distinct from $B$ and outside the open disk.

Move the winding reference from $B$ to $b$. If the short subarc can be deformed to the chord fixing its endpoints and avoiding $b$, we recover the winding of the original closed arm about $b$. Thus two such centers with different windings, whose respective nearest marks occur as $B$ in one connected family, are impossible. The argument also works after an orientation-preserving homeomorphism for the last deformation and winding comparison. The nearest-point calculation itself is made in the original metric.

## 3. Closing the ordered two-ray case

Take an arbitrarily small ordered approximation from §1, in its scaled coordinates. The [previous sign and continuation proof](arms-at-small-scales.md#a-triangle-spanning-the-center-has-the-wrong-sign) gives a compact connected crossing on one fixed arm. Its maximum label covers $[1/2,1]$ and the outer labels differ by at most $4\varepsilon$. The middle label consequently covers $[1/2,1-4\varepsilon]$ by connectedness. This is exactly where the previous argument allowed arbitrarily many short bends.

Rotate that arm's model ray to the positive real axis. Close the arm from label 6 by a short segment to 6, then along the other three sides of a rectangle with top at height 2, back to zero. Use the two centers
$$
 b_\pm=3/4\pm i/8 .
$$
The rectangle return avoids all middle marks. The original closed arm has winding numbers differing by one at the centers, by straightening it within the strip $|\Im z|\le\varepsilon$ and contracting the short joining segment at the far end. Each nearest mark has label $u$ satisfying
$$
 |u-3/4|\le1/8+2\varepsilon,
$$
by comparison with the mark at $3/4$. It belongs to the swept middle interval. Its center segment misses the return and its entire short arc and chord lie in the strip, so straight interpolation avoids the center. Now §2 gives incompatible values for $N$ on the same connected set. This rules out the crossing on either arm regardless of its length.

## 4. A triangle spanning two turning arms

Assume (1) at every sufficiently small scale. Suppose the parameter interval from $A$ through $B$ to $C$ contains the tip. For $B\ne0$ let $D$ be the outer mark on the arm of $B$. For $B=0$ use either outer mark. We claim
$$
                              |B|>|D| .                                  \tag{2}
$$
Suppose $|B|\le|D|$. Normalize by $R=\max(|A|,|B|,|C|)$ so one outer radius is 1. Ideal marks at radii $s,t$ on the two model rays have squared distance $\sigma^2(s+t)^2+(1-\sigma^2)(s-t)^2$. Thus $L=|A-C|=|B-A|\ge\sigma-2\varepsilon$ and $L^2\ge256\varepsilon$ in scaled units. Since the model $B$ lies between zero and the model $D$, one has $|B-\lambda D|\le2\varepsilon$ for some $0\le\lambda\le1$.

The [determinant calculation](arms-at-small-scales.md#a-triangle-spanning-the-center-has-the-wrong-sign) now gives
$$
 [C,A]>200\varepsilon,\quad [C,Q]<-200\varepsilon,\quad [A,Q]<-200\varepsilon.
$$
Here brackets denote oriented area. Replacing $A,C$ by the model points costs less than $5\varepsilon$ in each bound. The counterclockwise sector from the model $C$ ray to the model $A$ ray has aperture less than $\pi$. It misses $Q$, which is farther than $\varepsilon$ from both model lines. Its unit bisector point $J$ has the same clearance.

For the winding comparison move each mark to its model point at the same radius by straight interpolation out to radius $7/2$. Taper this displacement continuously to zero by radius 4. This misses both reference points since $|Q|\le3$. The fixed complementary arc misses this disk for sufficiently small $R$.

On each arm consider the first and last visits to radius $7/2$ starting at the tip. The deformed path between them is closed. It lies on a single ray inside the disk of radius $13/4$, so it contributes zero to the winding **difference** between $J$ and $Q$. Indeed those points can be joined in that disk off this one ray. The initial portion up to the first visit can be straightened along the ray by interpolation of radii. The portion after the last visit is outside the test disk. These observations allow arbitrary radial backtracking, including excursions beyond the larger disk.

The two radii now give winding at $J$ minus winding at $Q$ equal to one, by crossing the outgoing radius once into the sector on its left. For our chosen traversal the winding values are $0,1$ or $-1,0$, with the larger value in the left component. This puts $Q$ on the right, a contradiction proving (2).

## 5. Extracting the roles at the selected point

In the common-direction case both arms are eventually in a cone of aperture less than $\pi/4$, so no genuine mark can be zero. In case (1) we have excluded $B=0$. If an outer mark were zero, the other two would lie on the same arm. Their radii have ratio between $1/\sqrt2$ and $\sqrt2$, and their angle at zero is at least $\pi/4$. At the scale of the larger radius, (1) puts their unit vectors within $2\sqrt2\varepsilon$ of each other, impossible.

Fix a short local parameter chart centered at zero. Let $q$ be the maximum absolute parameter of the three genuine marks, extending the absolute parameter constantly beyond the chart. Choose $q_0>0$ sufficiently small for the previous arguments and below the value of the fixed large triple in §1. Put each member of the sequence approaching zero and that fixed triple in a compact connected member of the exhaustion. Take the component through the small triple in its intersection with $q\le q_0$. It meets $q=q_0$, since otherwise a clopen neighborhood of the component in the compact intersection would avoid that face and disconnect the initial continuum. The linear order stays fixed because marks are distinct. No genuine mark can cross zero. Pass to an infinite subsequence with the same assignment of arms.

Each role covers a punctured initial parameter segment of its arm in the union of these compact families. Indeed at $q=q_0$ all three parameters are uniformly away from zero. Otherwise a limit would have a mark at zero and another at absolute parameter $q_0$. The equations then give a noncollapsed genuine triple with the same order and sign, since square exclusion keeps the fourth mark off the curve. This was just excluded. Connectedness of each projected interval proves coverage. The same compactness argument shows that all vertices converge to zero whenever a prescribed mark tends to zero in this union.

For a split assignment in case (1) take a maximum of the radius over a short closed initial segment covered in role $D$ away from zero. The maximum is positive. Prescribe that maximizing $D$. The associated $B$ is earlier in outward arm order, hence still in this segment. This contradicts (2).

For a split assignment in the common-direction graph case the coverage and convergence give exactly the inputs to [the local cap proof](landing-cap.md), which excludes this split. For the alternative chord condition rotate the sector bisector to the horizontal axis. Strictly positive projections of ordered chords make that arm a graph of constant less than $\tan(\pi/8)=\sqrt2-1$. The common limiting direction belongs to the closed sector. Shrinking the chart puts both arms in $|y|\le m x$ for some $m<\sqrt2-1$ above that graph constant, as required in the cone variant of the cap proof.

## 6. Excluding a single arm even when it folds back in radius

Here we complete §5. On the arm in question put $\delta=1/4096$. Under (1), for every sufficiently small $R$ we have a unit vector $e_R$ with
$$
 |z-|z|e_R|\le\delta R\quad\text{for }|z|\le4R
$$
on this fixed arm. The same is true for one arm with a limiting direction, by shrinking the arc. We will use an auxiliary closure of this arm alone. In particular the separation from the opposite arm may be arbitrarily small.

First construct a continuous choice $u(r)$ of approximate directions for $0<r\le r_0$. At consecutive dyadic radii $s,2s$ interpolate $e_s,e_{2s}$ linearly and normalize. For $s\le r\le2s$ both vectors are within $2\delta$ of the direction of any actual mark at radius $r$. Such marks exist by continuity. Thus the interpolation is nonzero and normalization puts $u(r)$ within $4\delta$ of each such direction. For $R/2\le r\le2R$ it follows that $|u(r)-e_R|\le6\delta$. Extend $u$ constantly for larger radii. The map
$$
 H(0)=0,\qquad H(z)=z/u(|z|)
$$
is an orientation-preserving homeomorphism. The inverse multiplies by $u$ at the same radius. A continuous argument on the positive radius interval gives an isotopy by fractional rotations, continuous at zero by preservation of radius.

Take the arm from the tip to its first exit at radius $r_0$, chosen within the domain of these estimates. In the $H$ plane this arm lies in $|\Im z|\le\Re z/16$. Close it around the outer circle to $-r_0$ and back to zero along the negative axis. Use the inverse image of this fixed return in the original plane. Choose the cutoff $q_0$ of §5 small enough that all the triangles under discussion have marks strictly before this arm exit and all estimates apply. In the single-arm case either all three marks occur in outward order or all three in reverse outward order, which gives the same winding comparison in §2 by using the outward traversal.

Fix $R$ sufficiently small and take original-plane centers
$$
 b_\pm=R e_R\pm (R/4)i e_R .
$$
The nearest distances to the truncated arm are at most $(1/4+\delta)R$ by testing a mark of radius $R$. Thus the nearest marks have radii between $0.7R$ and $1.4R$ and are in the swept initial segment for small $R$, by inverse continuity. They are strictly away from the centers by the model estimate. One compact connected family from §5 covers both of these specific middle parameters. Indeed the middle mark at the large face stays uniformly away from the tip in parameter, and the starting middle mark tends to it.

For either triangle at such a nearest mark $B$ let $M$ be the largest of its three radii. In the frame of $e_M$ both perpendicular legs have transverse components bounded by $2\delta M$, hence all three mutual distances are at most $4\delta M$. This gives $M<1.5R$. In particular every chord point is within $6\delta R$ of $B$ and stays in the shell $[R/2,2R]$. Its direction differs from that of $B$ by at most $24\delta$ using
$|x/|x|-y/|y||\le2|x-y|/|x|$. The direction of $B$ is within $2\delta$ of $e_R$. Consequently the chord after $H$ lies in $|\Im z|\le\Re z/16$, just like the short arc. Both transformed centers have $|\Im z|\ge0.24R$ and positive real part since $|u(r)-e_R|\le6\delta$ in this shell. The original center segments also stay in the shell and have positive real part after $H$, so they miss the return.

The chord can therefore be replaced by the short arc in the narrow convex cone of the $H$ plane without crossing the appropriate center. The two transformed centers see winding numbers of the closed arm differing by one. To verify this last assertion, deform the whole transformed arm in the cone to the straight segment from zero to its fixed exit. The segment joining the transformed centers crosses that straight segment once, transversely, away from the return. Orientation preservation carries this winding comparison back to the original plane. The contradiction in §2 finishes the single-arm case.

## 7. Scope

The obstruction uses only a selected global end, with no supporting corners. It also applies when the curve passes the three local tests in different ways at different points. It does not cover arbitrary common-direction cusps or arbitrary direction changes. The separate [degree localization](odd-interval.md) gives a point simultaneously carrying the opposite signs at matched lengths and failing the ordered approximation test. We do not identify this point with a preassigned global end.

[The winding and radial lemmas](../SquarePeg/BendBarrier.lean) check the acute chord exclusion, the label inequality, the integer winding contradiction and the maximum argument. The earlier determinant computations are in [RayTriangle](../SquarePeg/RayTriangle.lean). The topological selection, winding comparisons and area argument are on paper.
