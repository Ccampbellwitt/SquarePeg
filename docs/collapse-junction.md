# Can the two diagonal orders meet only at zero size?

December 29, 2026 · Square Peg research

**Answer for the local data.** Yes. A single embedded double spiral carries two ordered, exactly centered rhombus families at every sufficiently small common side, approaching the same point. The two diagonal orders stay strictly separated. No positive square lies anywhere on these arms. Even the canonical local degrees of the two signs are odd. The arms can be included in a Jordan curve. A square elsewhere on that curve is allowed.

**Global result.** Compare two different geometric orientations using the same cyclic order of the parameters. Equality of two mod-two counts at one small cutoff, with no square exactly at that cutoff, forces either a connected crossing of centered rhombi above the cutoff or a connected family of squares there. In particular, a square-free curve cannot concentrate its entire obstruction at locally half-turn-symmetric sites. We obtain a positive square for the classes of spiral tips in §5, including perturbations. A single $144^\circ$ tip on an otherwise regular boundary even forces a strict crossing and squares of both orientations. For an arbitrary Jordan curve we have yet to exclude the pair $(a,b)=(1,0)$ when no square exists.

## 1. The two orientations

Orient the Jordan curve positively and write its four points in forward parameter order $X,Y,Z,W$. For $B=W-X\ne0$ and a complex number $u$ with $|u|=1$ use the equations
$$
 F=Y-X-uB=0,\qquad G=Z-W-uB=0.
$$
Then $W+Y=Z+X$, and $W-Y=(1-u)B$, $Z-X=(1+u)B$. In particular the sides are equal, the diagonals perpendicular, and
$$
 |W-Y|^2-|Z-X|^2=-4\operatorname{Re}(u)|B|^2.
$$
The values $u=1,-1$ are impossible in the ordered chamber or on its boundary at positive side. One opposite pair would coincide, forcing an adjacent coincidence, and every adjacent distance is $|B|$. At $u=-i$ we have a positive square, at $u=i$ a negative square. The orientation here refers to the straight polygon. The curve parameters always proceed in the same order.

For the positive order write $u=e^{-i\theta}$ with $0<\theta<\pi$. Its ratio $|YW|/|XZ|$ is $\tan(\theta/2)$. The [preceding construction](rhombus-sweep.md), §6, makes the two strict signs coexist after adjoining ideal zero-size tuples. The next example explains why discarding just those tuples can disconnect the signs.

## 2. A local counterexample with the required order

Let
$$
 k=2\pi/\log 2,\qquad f(s)=s e^{-ik\log |s|}\ (s\ne0),\quad f(0)=0.
$$
The two arms are the image of $[-1,1]$. They are simple because modulus determines $|s|$ and the two signs give antipodes. Joining $f(1)$ to $f(-1)$ along the upper unit semicircle gives a positive Jordan curve, as is seen by applying the radial twist to the boundary of a half disk. The square-free assertion concerns only the arms.

### The square exclusion used here

We used the repository's [spiral reduction](../research/2026-12-16-c4-spiral-degrees.md), with opening $\pi$ and both signs of $k$, and reran its integer interval checks. For clarity, an earliest square vertex $A$ and its two neighbors in parameter order give an ordered right-isosceles triple. After reflecting and reversing parameter order if necessary, the two pitch signs and the two middle orders in that reduction cover the possibilities. The middle prediction is $(1+i)A-iC$ for ordered endpoints assigned to $A,C$. A fourth point would have to be $Q=B+C-A$ on one of the phase rays. The phase of $z$ is the argument of $z e^{ik\log|z|}$. The interval enumeration fixes the larger endpoint modulus, checks all ordered middle roots and excludes that fourth phase. It also handles endpoint zero and the outward tail by the estimates in the cited reduction. Thus the assertion covers the entire unbounded double spiral. The archive includes the reduction, interval arithmetic and tests. This part uses a mathematical reduction and certified computation, without a Lean verification of the interval enumeration.

### Two actual transverse rhombi

Normalize $X=-1$ and set
$$
 W=e^{(-1+ik)a},\quad Y=-1+e^{-i\theta}(W+1),\quad
 Z=W+e^{-i\theta}(W+1).
$$
Use $P(z)=z e^{ik\log |z|}$ and solve $\operatorname{Im}P(Y)=\operatorname{Im}P(Z)=0$. The following are centers of certified boxes of radius $10^{-8}$ in both coordinates. All displayed bounds in the last two columns are strict.

| $a$ | $\theta$ in radians | $|XW|^2$ | $|YW|/|XZ|$ |
|---|---|---|---|
| 0.204148856444 | 1.640175167830 | (1.214, 1.216) | (1.071, 1.073) |
| 0.339795325810 | 1.463228307362 | (0.085, 0.086) | (0.897, 0.899) |

The [new test](../tests/test_junction_spiral.py) multiplies the two equations by the adjugate of the center derivative. Up to the common determinant sign, on each coordinate face the diagonal derivative contribution strictly dominates the off-diagonal term and center residual. Interval enclosures of the mean-value formula prove the opposite boundary signs, so the Poincaré–Miranda theorem gives a zero in each box. Strict diagonal dominance also certifies transversality. The signs of the real parts of $P$ give the respective negative and positive arms for $Y,Z$, and the parameters satisfy
$$
 -1<-|Y|<|Z|<|W|<1.
$$
Both use the same canonical chord lifts. In fact, for $s<t$ on the spiral an argument of $f(t)-f(s)$ is $-k\log\max(|s|,|t|)$ plus the principal argument of one minus the ratio of the smaller-modulus point to the larger. The corrections lie strictly between $-\pi/2$ and $\pi/2$, and agree at equal moduli. The interval test checks the reference angle differences against the five targets of the preceding proof. The errors are multiples of $2\pi$ strictly between $-2\pi$ and $2\pi$, hence vanish.

For either solution put $d=|XW|$. For every $0<L\le 1/4$, scale all four parameters by $\lambda=L/d<1$. Since
$$
 f(\lambda s)=\lambda e^{-ik\log\lambda}f(s),
$$
this gives continuous families at exactly the same physical side $L$. They use two marks on each arm, retain both midpoint equations, have perpendicular diagonals, and converge to the same pivot. Each family stays a fixed relative distance from ratio one. The union of the two families with their common collapsed tuple is connected, and removing that tuple separates the two signs. Even allowing all other ordered rhombi on the arms cannot bridge them, since the continuous ratio would have to equal one. No assertion is made that the two families are joined only at collapse in the full closed curve.

### Even the local mod-two count can be odd on both sides

Here is the extra computation behind this refinement. Use the shifted fourth point $Z=W-ir(W-X)$ for $r>1$, retaining $Y=X-i(W-X)$. The existing interval enumeration with positive pitch gives 22 ordered triples $X,Y,W$. Exactly six pass the canonical lift tests, each with $X=-1$ in the larger-endpoint normalization. For those six, $|W-X|>1/4$ and an admissible $Z$ has modulus at most one. Hence $r<8$. On $[1,8]$ the new test subdivides until it has an exclusion or a strictly monotone phase equation with a certified crossing, the correct parameter order and the continuing lifts. The six counts are
$$
 2,\quad 1,\quad 0,\quad 0,\quad 1,\quad 1.
$$
There are five transverse hits. Transversality of the triples comes from the earlier calculation, changing scale has nonzero side derivative, and the last ray equation has nonzero derivative at the counted roots.

To see that this is a local count, use the two angle deformations in §6A of the preceding proof. The map $z\mapsto z e^{-ik\log |z|}$ and its inverse have bounded derivatives off zero and are continuous at zero, so they are Lipschitz by subdivision of line segments. Thus a chord of length $L$ bounds its parameter span by a constant times $L$, and all auxiliary shifts in units of $L$ are bounded for ordered roots. The parameters must themselves be $O(L)$. Otherwise along a subsequence the entire short arc is on one arm with tangent variation tending to zero. All forward chords of that arc make acute angles with each other. In the first angular deformation the scalar product of $W-Z$ with $W-X$ is nonpositive, and in the second that of $Y-X$ with $W-X$ is nonpositive. The initial shift comparisons have perpendicular chords. This contradiction localizes every root. The terminal faces require an opposite collision and the square face is empty by the arm calculation. Mod-two continuation now gives the odd local degree of each canonical sign. This does not furnish the global invariant component of the preceding proof.

## 3. A global parity test at a positive cutoff

Use period one and put $m_*=\min_{x,\ 1/4\le g\le 1/2}|\gamma(x+g)-\gamma(x)|>0$. Fix $0<L<m_*$. If a square of side $L$ already occurs we have the desired positive size. For the rest of this section assume no square has exactly that side.

At side $L$ there is exactly one gap greater than $3/4$, since each successive gap is below $1/4$ or above $3/4$. Put that gap at $W\to X$. Count roots of $(F,G,|W-X|-L)$ modulo two, once in each of two open sectors of the unit circle:
$$
 A:\ \operatorname{Re}u<0,\ \operatorname{Im}u<0,\qquad
 B:\ \operatorname{Re}u>0,\ \operatorname{Im}u>0.
$$
Write their degrees as $a,b$. These are ordinary isolated-region mod-two degrees, with **no restriction on the chord lifts**. They are defined even for infinite root sets. These opposite quadrants are chosen because the local symmetry below exchanges them. They are different tests from the two positive-order signs in §2.

Let $p,n$ be the mod-two counts of positive and negative square orbits, respectively, with side strictly greater than $L$, counted modulo cyclic relabeling. Then
$$
 p+a=1,\qquad n+b=0\pmod 2. \tag{1}
$$

**Proof.** In the product of the first parameter circle and the gap simplex, keep the region with mean squared side at least $L^2$. Use the square equations for one orientation, quotient by cyclic rotation, and isotope the embedding to an ellipse. For this argument it is convenient to choose a continuous positive cutoff along the isotopy, starting at $L$ and always smaller than the corresponding $m_*$. For example keep the ratio to $m_*$ constant. The minimum varies continuously and is uniformly positive on the compact isotopy. At a root repeated labels imply complete collapse, which is excluded. A square with all gaps at most half a period has a gap in $[1/4,1/2]$, so its side is strictly above the cutoff. At a root on the moving size boundary one long gap is unique, so use the single representative with that gap at $W\to X$.

The test given by midpoint equality and the corresponding signed quarter-turn of the diagonals is equivariant, with a free action near the roots. Its two complex readings are equivalent to $F,G$ at the square parameter by an invertible linear change. The terminal positive ellipse has one transverse square orbit in its positive parameter order and no negative one, as in [the fixed-base calculation](normal-sweep.md), §2. Antipodal opposite labels ensure the ellipse square has side at least its $m_*$. Thus the initial degree plus the moving cutoff face degree equals one or zero according to the orientation.

To identify that face degree, use the same isotopy, now with the extra variable $u$ on the closed quadrant $A$ or $B$, and append the moving side equation. Use only the long-gap representative. The real endpoint of the quadrant requires an impossible collision. The imaginary endpoint is the previous square face. The terminal ellipse has no rhombus at this cutoff. Indeed every nondegenerate parallelogram inscribed in a centered ellipse is centered at its center, by subtracting opposite quadratic evaluations. Opposite points are antipodal in the standard positive ellipse parametrization, so no gap is greater than half a period. The remaining boundary degree is precisely $a$ or $b$. This proves (1).

For continuous data the boundary count can be done by adjoining a nonnegative slack variable for the mean-square cutoff inequality, making its equality a coordinate face. Near each size-face root the gap condition is automatic. Near every other root one can excise the inactive cut. The mean squared side test can be replaced by $|W-X|^2$ on the rhombus equations by interpolation. In compact isolating neighborhoods use transverse approximation, also on the faces, and count the ends of the resulting compact one-manifold modulo two. This procedure avoids assuming differentiability of the initial embedding.

**Positive-size consequence.** If $a=b$, (1) gives $p+n=1$. More generally, it suffices that $a=0$ or $b=1$. In either case at least one orientation has odd square-orbit degree above $L$. Either that orientation has a connected component of squares invariant under cyclic rotation, or a single compact connected family of rhombi realizes both strict diagonal inequalities above the same cutoff.

Indeed in the absence of an invariant square component, the square locus modulo half-turn has no component fixed by the induced involution. Otherwise its labeled lift is connected by the two-sheet argument in the preceding proof, since the quarter-turn exchanges the sheets after squaring. Choose one of each pair by a clopen partition. Indeed every point has a clopen neighborhood disjoint from its translate by separation of components. Take a finite cover by these and refine by all translates. The atoms come in exchanged pairs. On this selected half-turn quotient the square equations have odd degree, because it maps one-to-one onto the cyclic quotient near the zeros. The equations for a diagonal ratio close to one are a continuous perturbation of these equations there. To be precise, use $W-Y=\pm it(Z-X)$ and the midpoint equality. Half-turn negates the diagonal reading and preserves the midpoint reading. Choose a compact isolator whose closure stays at side greater than $L$ on roots and has no boundary roots for $t$ sufficiently close to one. The degree is odd for a whole interval $[1-\eta,1+\eta]$ with $0<\eta<1$. Clopen separation of its end slices would contradict degree continuation. One compact connected subset therefore meets both ends. A component of its labeled lift still covers it. Ordered labels, centering and perpendicularity hold throughout, and all six distances have positive minima by compactness. The invariant alternative consists of genuine positive-size squares already. It includes the possibility of a circle, where no strict crossing is possible.

## 4. Where a hypothetical failure must occur

**Claim.** If the Jordan curve has no square, there is an accumulation site of arbitrarily small ordered rhombi at which the boundary fails local half-turn symmetry. The site can be chosen in the support of the discrepancy $a+b$. Here local symmetry at $P$ means that $H_P(z)=2P-z$ preserves the curve in a ball about $P$. Equivalently it preserves a sufficiently small open arc there. On that arc it exchanges the sides of $P$, since a strictly increasing involution of an interval is the identity.

**Localizing the discrepancy.** Assume square exclusion. Let $E$ be the set of limits of first marks of roots in either sector in §3, with the prescribed long gap and sides tending to zero. All four marks converge to the same point, in parameter as well as in the plane, by uniform continuity of the inverse embedding. The set $E$ is compact by a diagonal argument.

For any relatively clopen $K\subset E$, separate $K$ and $E\setminus K$ by open sets with disjoint closures. At every sufficiently small positive side, all four marks of each root belong together to one of those opens. Otherwise take a convergent subsequence. Define $\nu(K)$ to be the sum modulo two of the two sector degrees in the open for $K$. Continuation over any closed band of sufficiently small positive sides makes this independent of side. Spatial boundaries are free by the preceding localization, real sector endpoints are impossible and imaginary endpoints would be squares. Different isolating opens select the same roots eventually, again by compactness. Thus $\nu$ is finitely additive on clopens. Equation (1) gives $\nu(E)=1$.

Let $S$ be the complement in $E$ of the union of all clopens on which **every clopen subpiece** has value zero. Every clopen missing $S$ has value zero by finite subcover and disjoint refinement. Thus $S$ is nonempty, compact, and a union of whole components of $E$. This definition avoids using countable additivity of mod-two counts.

**A restriction on symmetric sites.** For each positive integer $j$ there are only finitely many points of $E$ with symmetry throughout the ball of radius $1/j$. Otherwise take distinct centers $P_i\to P\in E$. The same symmetry holds on the open ball at $P$ by closedness of the curve. Composing the two half-turns in either order gives translations by $\pm 2(P_i-P)$ sending curve points in the ball of radius $1/(4j)$ at $P$ to curve points for large $i$. Starting at $P$ iterate these small translations within the ball. Pass to a subsequence on which the directions converge. The mesh tends to zero, so closedness gives an entire straight segment of the curve with $P$ in its interior.

The inverse image of that segment is an interval containing the parameter of $P$ in its interior. Projection along the segment is strictly monotone there. Four forward marks sufficiently near $P$ in the long-gap normalization would have strictly monotone projections $x,y,z,w$, incompatible with $x+z=y+w$. This contradicts $P\in E$. In particular the symmetric part of $E$ is countable.

**Cancellation at an isolated site of the support.** If all points of $S$ were symmetric, the nonempty countable compact metric space $S$ would have an isolated point $P$ by the Baire theorem. Its component in $E$ is a singleton, since $S$ contains whole components. Near $P$, $H_P$ preserves $E$. Indeed reverse the marks of a sufficiently small root and apply $H_P$ to obtain
$$
 (X',Y',Z',W',u')=(H_P W,H_P Z,H_P Y,H_P X,-u).
$$
This preserves forward order and the long-gap slot in a short chart. The base vector is unchanged and the two errors become $(-G,-F)$. It swaps $A,B$.

Choose a small invariant interval $I$ with endpoints outside $E$ and $I\cap S=\{P\}$. One can choose the first endpoint arbitrarily close on one side outside $E$ because the component is a singleton, then take its half-turn mate. The transformation pairs the degrees on $E\cap I$ at the very same small side. Changes of coordinates by homeomorphisms preserve mod-two degree and the target change is invertible. Hence $\nu(E\cap I)=0$. For any clopen subpiece either it or its complement within this block misses $S$. Additivity gives value zero for every subpiece. This contradicts $P\in S$ and proves the claim.

In particular, if all possible sites of accumulation have this symmetry, collapse cannot be the sole source of the obstruction. The argument does not identify $P$ with the particular site chosen in §6C of the preceding construction. The two selections use different degrees.


## 5. A class where the positive-size conclusion follows

**Theorem.** Let a Jordan curve be regular $C^1$ except at finitely many points. At each exceptional point allow either an ordinary corner with two distinct outgoing one-sided tangent rays and regular one-sided $C^1$ charts, or a spiral tip of the following form in an increasing local coordinate $s$:
$$
 \gamma(s)=P+c\,f_k(s)+e(s),\qquad
 f_k(s)=s e^{-ik\log|s|},\quad f_k(0)=0,\quad
 k=\pm 2\pi/\log 2,\quad c\in\mathbb C\setminus\{0\}.
$$
Here $e$ is continuous, zero at zero, $C^1$ off zero, and $|e'(s)|\to0$. Then the curve admits a positive square. More precisely, for every sufficiently small cutoff the positive-size alternative of §3 holds, with all four labels retained. No exact symmetry of the perturbed tips is assumed.

**Proof.** A regular point has a neighborhood with a strictly monotone projection. This excludes localized ordered parallelograms by the projection argument of §4. Near a corner any small ordered rhombus straddling the corner has its entire parameter span bounded by a constant times its side. Indeed the two outgoing unit directions are distinct, so differences of vectors on those rays bound the sum of their lengths from below up to a positive factor. One-sided differentiability preserves this estimate for short arms, using local one-sided arc lengths. Roots on just one arm are excluded by monotone projection. Rescaling by the side would now give an ordered unit-side rhombus on two straight rays. The limiting parametrization is injective. Adjacent coincidences are impossible and order excludes opposite coincidences. Three collinear vertices are impossible in a nondegenerate rhombus. With two vertices on each ray the opposite directed edges $XY$ and $ZW$ would have to be parallel, forcing collinearity or identical rays. This proves exclusion at corners, including the case of opposite outgoing rays.

At a tip use the local homotopy
$$
 \gamma_v(s)=P+c f_k(s)+v e(s),\qquad 0\le v\le1.
$$
These charts are uniformly bi-Lipschitz on a sufficiently small interval. The radial twist and its inverse are Lipschitz as in §2, and the Lipschitz constant of the error on shrinking intervals tends to zero by integrating separately on either side of zero. In particular the parameter span from $X$ to $W$ is at most $C L$ at side $L$.

All ordered rhombi in a fixed sufficiently small tip chart satisfy $\max |s_i|\le C' L$ for small $L$, uniformly in $v$. If the quotient were unbounded along a sequence, the four marks would be on one arm with span negligible compared with their least absolute parameter. The model tangent is $c(1-ik)e^{-ik\log|s|}$. Its angular variation on this interval tends to zero, and the error derivative is uniformly small compared with its magnitude. Projection on a single direction is strictly monotone on each such interval, a contradiction. This also prevents roots escaping through the fixed ends of a chart. Outside smaller tip and corner charts compactness reduces small roots to the regular case, since the short parameter gaps tend uniformly to zero.

There is no ordered square at arbitrarily small sizes in these homotopies. Otherwise take $s_i/L$ along a convergent subsequence and divide the translated curve values by $c L e^{-ik\log L}$. On bounded rescaled intervals the new error tends uniformly to zero, since $e(s)=o(|s|)$. The limit is an actual square of side $1/|c|$ on the unbounded model, contradicting §2. Both orientations are excluded. For the original curve this gives a uniform small interval of side lengths free of ordered squares by the finite cover and the corner argument.

Now fix a sufficiently small $L$. All the roots for the two counts are localized in disjoint tip charts. In each chart the homotopy has free spatial and angular boundaries and no collisions. Only local degree continuation is being used, so the charts need no global gluing during deformation. At $v=0$ each model is symmetric under the half-turn, so §4 pairs the degrees at exactly $L$. Adding over the tips gives $a=b$ on the original curve. Section 3 finishes the proof.

This includes the semicircle completion in §2, since its two joins have distinct outgoing rays. On that particular curve any square must use at least one point off the spiral arms. The theorem does not say that a positive-size crossing must extend the two specific local branches.


### A genuinely asymmetric model

In fact the theorem admits an additional kind of tip. Write
$$
 g_{k,\delta}(s)=|s|\exp\!\left(i\delta\,\mathbf 1_{s<0}-ik\log |s|\right),\qquad g_{k,\delta}(0)=0.
$$
Keep the same two pitches and the same allowed perturbations. Here $\delta$ is the angle in the untwisted model from the outgoing ray to the incoming ray, using the positive orientation of the boundary. The previous case has $\delta=\pi$. The same conclusion holds if we replace the whole list of spiral tips by **any finite number of tips with $\delta=4\pi/5$**. More generally let $N_{144},N_{216},N_{180}$ be the numbers of tips of each indicated opening in degrees. The orientation test proves the positive-size alternative unless both
$$
 N_{144}+N_{180}\equiv0,\qquad N_{216}+N_{180}\equiv1\pmod 2. \tag{2}
$$
In particular with a single $144^\circ$ tip and no other spiral tip it gives a **strict connected crossing**. With only a single $216^\circ$ tip it leaves the question open by this test.

The localization and homotopy argument above still holds. Untwisting gives two straight rays with distinct directions and a uniform lower chord bound on their parameter span. Both $144^\circ$ cases were covered by the same earlier square-exclusion calculation, and $216^\circ$ is the reversed parametrization up to rotation. It remains to compute the two sector degrees for the local model. We give the details because the values are different.

**Converting local degree to a winding sum.** Use the two angular deformations in §6A of the earlier sweep and their complex conjugates, now without any lift selection. For the lower half-plane sector $A$ in §3, the real end $u=-1$ is excluded by $Z=X$ if the auxiliary shift is on $Y$. On the square-angle face move that shift to $Z$. One can multiply the shift by $1-v$ at $Y$ and by $v$ at $Z$ for $0\le v\le1$. The zero-shift face is empty by square exclusion. This identifies the sector degree with the shifted-ray count
$$
 A_0=X,\quad B_0=Y,\quad C_0=W,\quad Z=C_0+r(B_0-A_0),\quad r>1.
$$
The triangle satisfies $C_0=A_0+i(B_0-A_0)$ and its parameter order is $A_0 B_0 C_0$. For sector $B$ start with the upper half-plane and real end $u=1$, shifting $Z$ so that $Y=W$ remains impossible at the end. Move that shift to $Y$ on the square-angle face. Now
$$
 A_0=W,\quad B_0=Z,\quad C_0=X,\quad Y=C_0+r(B_0-A_0),\quad r>1.
$$
The same triangle equation holds, in parameter order $C_0 B_0 A_0$. In both cases the fourth mark must lie strictly between $B_0$ and $C_0$ in the parameter interval. The base is $|C_0-A_0|=L$.

These are local continuations. The bound on the parameter span by a constant times $L$ bounds every shift in units of $L$. At distances from zero large compared with $L$ all forward chords would have pairwise positive scalar products. At least one of $Y-X,W-Z$ has nonpositive product with $W-X$ in each deformation, just as in §2. This keeps the roots away from chart endpoints. The triangles are transverse by the interval reduction and the nonzero scaling derivative. Deleting the triangle variables by local degree therefore leaves just the planar degree in the fourth parameter and $r$ for each triangle. Parameter dilation matches the triangle side to $L$ uniquely.

Put $Q=B_0+C_0-A_0$. The last degree is the winding modulo two about $Q$ of the arc from $B_0$ to $C_0$ closed by the straight chord back to $B_0$. Indeed the ray starts at $Q$ and continues in the direction $B_0-A_0$. The closing chord misses that ray. The arc avoids $Q$ by square exclusion. A transverse approximation away from the endpoints computes both quantities by the same crossing parity. This works also if the arc passes through the pivot.

**Certified evaluation.** The [winding test](../tests/test_junction_winding.py) gives the following integer sums. Each entry shows the number of triangles and the sum of windings before reduction modulo two.

| Opening | Sign of $k$ | $A_0 B_0 C_0$ | $C_0 B_0 A_0$ | $(a,b)$ |
|---|---|---|---|---|
| $144^\circ$ | $-$ | 22 triangles, sum 8 | 34 triangles, sum 21 | $(0,1)$ |
| $144^\circ$ | $+$ | 20 triangles, sum 2 | 30 triangles, sum 3 | $(0,1)$ |
| $180^\circ$ | $-$ | 24 triangles, sum 11 | 24 triangles, sum 11 | $(1,1)$ |
| $180^\circ$ | $+$ | 22 triangles, sum 3 | 22 triangles, sum 3 | $(1,1)$ |

Here is why the interval test needs only endpoint reference angles. Choose a lift $\alpha$ of the argument of $-Q$. At radii below $|Q|$ the argument of $g(s)-Q$ differs from $\alpha$ by less than $\pi/2$. On each arm above $|Q|$ use the lifted argument of $g(s)$ as reference, again with error less than $\pi/2$. Add the unique multiple of $2\pi$ to this outer reference that places it within $\pi$ of $\alpha$ at the radius $|Q|$. At that radius the two vectors $-Q$ and $g(s)$ have equal length and are not opposite, so their sum bisects the shorter angle. The two prescriptions give the same lift there. Denote the resulting reference at a point by $R$. The change from $B_0-Q$ to $C_0-Q$ is $-\pi/2$ modulo $2\pi$. Thus the winding is the nearest integer to
$$
 \frac{R(C_0)-R(B_0)+\pi/2}{2\pi}.
$$
The error is strictly less than $1/2$. The code checks the strict branch choices and rounding with integer intervals. This calculation also explains why removing the canonical-lift restriction can change the integer totals.

Reversing the local parametrization and rotating sends the $144^\circ$ model to the $216^\circ$ model. Reversing the four marks changes $u$ to $-u$ while retaining the base length, exchanging the two sectors. Hence the latter contributes $(1,0)$. Summation and (1) give
$$
 p\equiv 1+N_{216}+N_{180},\qquad n\equiv N_{144}+N_{180}\pmod2.
$$
This proves the stated exception (2). If no $216^\circ$ tips occur, both congruences in (2) can still hold when $N_{144}$ and $N_{180}$ are **both odd**. Accordingly, when the two types are mixed the precise criterion is (2). With only $144^\circ$ tips we always have $p=1$.

**Why an odd clockwise degree forces a strict crossing.** A clockwise square component cannot be invariant under cyclic relabeling. Lift the arguments of successive forward chords on the strip of real start parameters and gaps in $(0,1)$. Moving the start by one adds $2\pi$, as follows by isotopy to the standard positive circle. The four successive differences in lifted edge arguments, ending at the first edge advanced by one period, sum to $2\pi$. On a clockwise square they are all $-\pi/2$ modulo $2\pi$, and each is constant on a connected component. Invariance would make all four equal, so each would have to be $\pi/2$, impossible. Thus if $n=1$ the connected crossing in §3 is compulsory, even if $p=0$. This argument keeps the labels in forward curve order. The geometric polygon on that crossing runs clockwise.

## 6. A restriction at the matching physical size

The following uses the **two positive-order signs**, with canonical lifts, from [§6A of the earlier sweep](rhombus-sweep.md). Assume square exclusion throughout this section. Fix an interior point $d$. For small $L>0$ take the component containing $d$ of
$$
 \{c\text{ in the interior}:\operatorname{dist}(c,\Gamma)>L/2\}.
$$
Write $D_L$ for its closure and $V_L$ for all nearest boundary contacts of points of $D_L$. These are compact. If $0<l\le L$, then $D_L\subset D_l$ and $V_L\subset V_l$. The maximum parameter length of a complementary interval of $V_L$ tends to zero. Indeed, pick interior points near a finite fine boundary net. Their nearest contacts approximate the net. Join those finitely many centers to $d$ by interior paths. Their minimum clearance is positive and inverse continuity converts spatial approximation into parameter approximation.

**Exclusion at the exact scale.** At sufficiently small side $L$, both $Y$ and $Z$ avoid $V_L$ throughout both angle deformations and the initial shift comparisons. To see this, replace the short arc from $X$ to $W$ by the chord $XW$, retaining the long arc from $W$ to $X$. The short parameter arc shrinks uniformly by the long-gap convention and inverse continuity. Thus the modified loop still winds once about $d$. Each point of $XW$ is at distance at most $L/2$ from the boundary, so the modified winding is one on the open component defining $D_L$ and by continuity on its closure wherever the loop is avoided.

For $P=Y$ or $Z$, the normalized coordinates in the angle deformations are respectively
$$
 (x,-y-s_1),\qquad (1+x,-y-s_2),\qquad
 x=\cos\theta,\quad y=\sin\theta>0,\quad s_1,s_2\ge0.
$$
At $P$ the dot product of the two vectors to $X,W$ in these units is $1-x$ or $1+x$, increased by $2ys_j+s_j^2$. Thus the sight angle is acute. By the canonical lifts, the long arc contributes exactly this positive angle to the argument about $P$, with no added turns. This follows first at the square targets from the lifted chord differences, then for the targets by continuity over the shifts and angles. The returning chord contributes the opposite angle. The modified winding about $P$ is zero.

Suppose $P$ were nearest to $c\in D_L$. Write $v=X-P$, $w=W-P$ and $h=c-P$. Nearest contact gives $2h\cdot v\le |v|^2$ and $2h\cdot w\le |w|^2$. A meeting of $Pc$ with $XW$ would give
$$
 av+bw=th,\qquad a+b=1,\quad a,b\ge0,\quad 0\le t\le1.
$$
Dotting with $v,w$ gives $2a\le t$ and $2b\le t$, with at least one strict because $v\cdot w>0$. Impossible. The open segment from $P$ to $c$ and the center are inside the nearest-contact disk. The long arc misses the entire segment as well. Winding at $c$ would be zero, a contradiction. The same argument works for any point on the short arc outside the closed disk of diameter $XW$ that is a nearest contact of such a center. At that point the conclusion is that the modified winding must be **one**.

**A common pair of intervals.** Fix $L$ and use the fixed set $V_L$ down to any smaller side $l>0$. By nesting, the exclusion still holds. On any closed positive band ending at $L$, only finitely many ordered pairs of complementary intervals for $(Y,Z)$ occur in the compact root sets. Indeed the interval labels are locally constant there. The auxiliary shifts are bounded on the band, and the angular end faces are free. The degree continuations of §6A of the earlier sweep therefore work separately for each pair. At size $L$ select a pair with odd count. It has odd count for **both** signs at **every** smaller positive size, by continuation in these fixed intervals.

If the intervals coincide, the closure of one gap of $V_L$ has diameter at least $L$ since $|Y-Z|=L$ at the unshifted end. If they differ, their closures meet by letting the side tend to zero. For sufficiently small $L$ the intervals are short, so there is a unique shared endpoint $R\in V_L$ and it lies on the forward subarc $Y\to Z$ at size $L$. Indeed the two intervals together have length less than half a period, while the normalized short arc has length less than a quarter period. At least one interval closure then has diameter at least $L/2$ by the triangle inequality.

There is more in the second case. The subarc $Y\to Z$ meets the closed disk of diameter $XW$. If $R$ lies outside it, the modified winding at $R$ is one by the nearest-contact argument. It is zero at $Y,Z$. Between $Y$ and $R$, and between $R$ and $Z$, the subarc must meet the modified loop. It misses the retained long arc by injectivity, so it meets the open chord, strictly inside the disk. When $R$ itself is strictly inside, we already have an interior point. In either strict case continuity gives two distinct additional contacts on the diameter circle between $Y$ and $Z$, each a right-angle observer of $XW$. If $R$ is on the circle itself, only one contact is guaranteed by this argument.

Consequently a square-free Jordan curve must leave a complementary interval of $V_L$ of diameter at least $L/2$ at every sufficiently small cutoff. Density of $V_L$ alone supplies no rate relative to $L$. A proof that every curve has a cutoff with strictly smaller gaps would require additional geometry.

## 7. Verification and open step

The [Lean module](../SquarePeg/CollapseJunction.lean) checks 27 results including reversal of the two errors, the sign and scale identities, the connected-set obstruction, the arithmetic of the parity comparison and the elementary clearance and circle estimates. The interval tests compute the spiral certificates separately. The degree, support, perturbation and winding arguments are mathematical proofs in this note. They have not been formalized in Lean.

The local example rules out inferring a positive connection from the common location, exact matched lengths and even the stated local odd counts. It does not disprove the existence of a positive-size connection somewhere on an arbitrary Jordan curve with the full global hypotheses. A remaining target is to exclude the required discrepancy globally. The $216^\circ$ tip shows that even the required pair of orientation counts can occur on a local model. A further condition must use how the rest of the boundary joins the arms. An independent route would be to exclude the persistent large gaps and extra circle contacts in §6. Neither exclusion is established here.

Review record. Three contributors tested the local junction, examined continuation on arcs, and developed the boundary clearance argument. The lead integrated their findings, handled the orientation comparison, added the winding test and checked the formal and computational results. This was a combined four-agent review in place of the full ten-role plan. Two contributors separately checked the final extension, including the reversed triangle order, winding sign and clockwise crossing argument. These internal reviews do not constitute external peer review.
