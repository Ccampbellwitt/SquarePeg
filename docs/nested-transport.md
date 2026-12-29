# Three nested triangles force a specific exterior return

Square Peg research · December 29, 2026

**Main result.** For the prescribed 216° spiral with an arbitrary Jordan joining arc, the previous alternative of two opposite-sign representations everywhere cannot by itself sustain square exclusion. A square-free completion would have to realize a 225° rise with the **smaller** radius ratio, the pivot in the role $B$, and the predicted corner **outside**. Between the two marks the curve must cross a prescribed open radial segment. The contact occurs on a connected family of three nested triangles sharing a vertex.

In particular, absence of this exterior return proves there is a positive-size square. This covers every completion whose distance from the pivot is nondecreasing up to some point and nonincreasing thereafter. Angular behavior and regularity on those portions are unrestricted. The conclusion concerns completions of the specified arms.

The individual exterior return and even a nested triple at it are possible on a curve that has squares. [The examples](nested-examples.md) explain the distinction. The arbitrary completion and the full conjecture remain open.

## 1. The exterior return theorem

Write the plane as $\mathbb C$ and orient the Jordan curve positively. In units of the terminal radius the arms, with incoming parameter negative, are
$$
 \gamma(s)=|s|\exp(i\delta\,\mathbf1_{s<0}-ik\log|s|),\quad
 P=\gamma(0)=0,\quad \delta=216^\circ,\quad k=2\pi/\log2 .
$$
Use the formula through radius one, rescaling its parameter by a positive constant for a period-one parametrization. The joining arc $J$ goes from $1$ to $e^{i\delta}$. Write $d=\min_J|z|>0$. The lift $T(z)=\arg z+k\log|z|$ along the punctured curve starts at zero on the outgoing arm. Convert the whole quantity to degrees for angular comparisons. Reflect and reverse the parametrization for the opposite pitch.

Let $E$ be the last point on a supporting line of the curve before $P$, and $F$ the first after it. The pivot is interior to the convex hull because of the spiral turns. The open arc between these supporting points containing $P$ admits real parameters $e<0<f$ with $f-e<1$. Put $W=\Gamma[E,P]$.

**Theorem.** Suppose the completion is square-free. Then in the punctured order there are marks $C,D,A$, with $A\in\Gamma(E,P)$, satisfying
$$
 C=(1-i)A,\qquad T(A)-T(C)=225^\circ,\qquad
 Q=-iA\ \text{strictly outside},\qquad D=uQ,\quad 0<u<1 .
$$
In particular
$$
 |C|=\sqrt2\,|A|,\qquad d\le |D|<|A|<|C|.
$$
Here $D\in J$. The radius must decrease strictly below the later radius $|A|$ and return to it. A single rise followed by a single descent cannot do this.

The full conclusion includes compact connected transport to such an exit, with three actual fourth contacts at unequal heights.

## 2. Three triangles with the same mark

For each triangle choose actual curve points $A,B,C$ satisfying
$$
 C-A=i(B-A),\qquad Q=C+B-A .
$$
The tested residuals are $G=\rho((B+C+i(C-B))/2)$ and $H=\rho((B+C-i(C-B))/2)$, where $\rho$ is signed distance to the curve, positive inside. At $G=0$ the predictions are $A,Q$. Use positive cyclic order $A,B,C$.

Close each of the arcs $B\to C$, $C\to A$, $A\to B$ by the straight return chord. Let $n$ be their three winding numbers about $A,B,C$ respectively. Let $w$ be their winding numbers all measured about $Q$. Use
$$
 n=(-1,1,0),\qquad
 w=\begin{cases}(0,0,0)& H<0,\\ (0,1,0)& H>0.\end{cases}
$$
The return chords avoid their observers. These labels are locally constant on the zero set under square exclusion. Nonzero $n_A,n_B$ prevent either of those vertices from being a supporting point, since the corresponding closed loop would be in a half-plane through the observer.

Take three such triangles, indexed from outer to inner in parameter order, with the **same** $C=\gamma(c)$. The signs of $H_1,H_2,H_3$ are $-,+,-$. Impose
$$
 e<a_1<a_2<a_3<b_3<b_2<b_1<f,\qquad b_3<0<b_1,\qquad
 b_1<c<a_1+1 .
$$
Here $A_j=\gamma(a_j), B_j=\gamma(b_j)$. Use the indicated real lift of $c$, so $0<c<1$. The middle $B_2$ can pass the pivot freely.

For fixed $C$, either $A_j$ or $B_j$ uniquely determines the other since $B_j-C=(1+i)(A_j-C)$. Equality between adjacent $a$ parameters or adjacent $b$ parameters would identify their predictions, contrary to opposite strict signs. The remaining equality $a_3=b_3$ would collapse that triangle.

## 3. Degree on a small positive slice

Take $c=\epsilon>0$ sufficiently small. Since $0<b_1<c$, the points $B_1,C$ approach $P$, hence $A_1$ does as well. The closed interval $[e,f]$ has length less than one, so $a_1$ tends to zero. Nesting puts every mark in the exact model. The prediction signs are determined by the arms.

Normalize $c$ to one by spiral similarity. The [integer interval calculation](../tests/test_nested_transport.py) uses the unit-gap enumeration in [the preceding proof](spiral-cancellation.md), including its analytic tail exclusion. In the reversed $144^\circ$ chart, an original start $s$ and hit parameter $h$ give $(a,b,c)=(-h,-s-1,-s)$ before division by $-s$. All selected rows have $-s>0$ and $a<b<c$. The signed crossing exponent is unchanged when passing to fixed $c$ because $b\mapsto b/(c-b)$ is strictly increasing for $c>0$.

For $w$, the endpoint argument corrections at the partner on $B\to C,C\to A,A\to B$ are $-90^\circ,45^\circ,45^\circ$. The [argument computation](../tests/test_junction_winding.py) uses the short paths between marks, with the actual long arc correction of one turn at the middle parameter vertex if $Q$ lies inside. The three short-path corrections sum to zero. This verifies the displayed $w$ values on all selected rows. Tests of nesting between opposite signs use disjoint interval enclosures.

| Configuration on the fixed slice | Number | Signed sum |
|---|---:|---:|
| Single inside | 21 | −1 |
| Single outside | 5 | +1 |
| Nested inside, outside | 21 | −1 |
| Nested outside, inside | 21 | −1 |
| Nested outside, inside, outside | 21 | −1 |
| Same triple with $b_3<0<b_2<b_1$ | 10 | 0 |
| Same triple with $b_3<b_2<0<b_1$ | 9 | −1 |

The last two rows partition the 19 triples with $b_3<0<b_1$. At fixed $c$ the three equations $G_j=0$ depend separately on $b_j$. Near each strictly nested root the allowed set contains an open product of isolating intervals. Its local Brouwer degree is the product of the three one-dimensional crossing signs. Summing gives **degree $-1$**.

## 4. Why a component has to reach a pivot contact

Work over $\epsilon\le c\le1$, retaining the weak inequalities $b_3\le0\le b_1$ for the two possible exits. We show the selected triples form a compact set with no contacts at $c=1$.

First consider a limit with a collision in any triangle. Its three points then all coincide. Since $b_i-a_i\le f-e<1$, it follows that $a_i=b_i$ in the limit. The cyclic gap $c-b_i$ tends to zero or one.

* If it tends to zero, $b_i\le b_1\le c$ forces $b_1=c$. The outer triangle collapses. Hence $a_1=b_1$, all six ordered parameters agree, and the inequalities about zero put them at zero. This contradicts $c\ge\epsilon$.
* If it tends to one, $c\le a_1+1\le b_i+1$ forces $c=a_1+1$. Again the outer triangle collapses and all six parameters tend to zero. Now $c\to1$. In the local chart $C$ is just before $A_1,B_1$ and the short row has type $HI$ by endpoint exchange. There are only two local $HI$ contacts with the required $n$ and **both have positive partner sign**, by the [earlier interval test](../tests/test_compensating_spiral.py). This contradicts the outer negative sign. The same argument excludes a limit at $c=1$ because $a_1\le0$ and $c\le a_1+1$.

The support restrictions, opposite signs and square exclusion now exclude all other losses of the strict conditions except $b_1=0$ or $b_3=0$. The argument uses compactness of the full curve and does not assume that its remaining pieces are tame.

Suppose no component connects the initial slice to these two exits. Compactness gives a clopen part containing all initial triples and missing both exits. Away from the exits this part is relatively open in the common zero set of the three $G_j$ in coordinates $(c,b_1,b_2,b_3)$. Indeed, on that set the inverse parametrization recovers the $a_j$ continuously, all relevant inequalities are strict, and the discrete labels are locally constant. It is also compact. Isolate it by a relatively open neighborhood with zero-free lateral boundary. The degree in the three $b$ variables is constant as $c$ varies. This follows by ordinary homotopy invariance and excision on neighborhoods of each compact slice, with no regularity of the zeros required. At the first end this degree is $-1$, whereas at the empty last end it is zero. This contradiction proves connected transport.

At either exit use the triangle whose $B$ is the pivot. It is triangle 1 or 3, and its $Q$ is exterior. In either case $e<a_i<0<c<a_i+1$. In the punctured order $C$ precedes $A_i$. With the index suppressed, $B=0$ gives $C=(1-i)A$ and $Q=-iA$. The actual arc $C\to A$ winds through $405^\circ$ about $B$, since its closure has $n_B=1$ and its endpoint angle is $45^\circ$. The change in the logarithmic term is $-180^\circ$. This proves the claimed $225^\circ$ rise, with no alternative at $C=P$.

The same closed arc has winding one about $P$ and zero about $Q$ by $w_B=0$. Hence **every path from $P$ to $Q$ meets it**. The chord $AC$ misses the segment $PQ$, as is immediate on dividing by $A$ where the chords lie on the lines with real parts one and zero. Thus $\Gamma(C,A)$ meets the open segment. This gives $D$. In fact it also meets the twisted ray $r e^{-ik\log r}Q$, $0<r<1$, because the return chord has radius at least $|A|$. This supplies a mark at lifted phase $T(C)+135^\circ$ modulo a turn and radius strictly below $|A|$.

Both forced hits lie in $J$. Any part of the outgoing exact arm after $C$ has radius at least $|C|$. Any part of the incoming exact arm before $A$ has radius at least $|A|$. Thus $|A|>d$ at the pivot triangle. This proves §1.

## 5. Keep all four marks on the curve throughout

The connected transport can be strengthened. With the same index $j$ choose $D_j$ on the open positive arc $C\to A_j$ such that
$$
 D_j=B_j+u_j(Q_j-B_j),\qquad
 0<u_1<1,\quad u_2>1,\quad 0<u_3<1.
$$
**One compact connected set of such augmented triples reaches an exit from the initial slice.** These are inscribed right trapezoids $A_j,B_j,D_j,C$. Their two parallel sides have ratio $u_j$. The square condition is $u_j=1$.

To prove it normalize each arc by $z\mapsto (z-B_j)/(Q_j-B_j)$. Its start and end are $1+i$ and $i$, so the return chord misses the real line. Add the imaginary part of the normalized point on this arc as a scalar equation in its arc parameter, parametrized affinely from zero to one. At zeros restrict its real part to $(0,1)$ for the exterior signs, $(1,\infty)$ for the interior sign. The oriented count of upward through minus downward through crossings of the positive ray is $n_B=1$, and on the ray beyond one it is $w_B$. This is the winding number formula for a ray, valid by approximation or a continuous argument lift. Thus each selected scalar degree is one. The excluded endpoints zero and one would respectively identify the mark with $B_j$ off the arc or $Q_j$ off the curve.

There is no new escape because the base set is compact and the arc endpoints miss the real line. The augmented degree on the initial slice is still $-1$. For each isolated base zero use an isolator for its arc roots and the product formula. One can freeze the three arcs at that base zero in this calculation since the first three equations do not depend on the arc parameters. For an ambient continuous map near the base zero, recover the $a_j$ on the closed base zero set and extend their real coordinates continuously to its neighborhood. All denominators stay nonzero there. The clopen argument of §4 now applies in six variables.

In particular on a fixed compact transporting component each of the three quadrilaterals has every pairwise distance bounded away from zero. In coordinates $A_j=0$, $B_j=1$ after similarity, the other marks are $C=i$ and $D_j=1+iu_j$. The minimum distance in the original scale is $|A_j-B_j|\min(1,u_j)$. This is positive and continuous on the compact set. The bounds depend on the chosen slice and curve. The three ratios belong to different quadrilaterals, so their opposite inequalities alone do not imply an intermediate square.

## 6. An independent signed test across both arms

Use the notation of [the previous proof](spiral-cancellation.md). This section sums over all partner windings and omits the nesting restriction. Choose a supporting point $E$ of the curve before the tip, e.g. the last one. Use increasing real coordinates in $(e,e+1)$ cut there, with the pivot parameter zero and $e<0<e+1$. Let $I_-$ and $I_+$ be the open incoming and outgoing parameter intervals from the tip to the respective first nonregular sites, truncated at the cut. Take only the portion of each open model arm before the cut in the corresponding direction. In the statement below it suffices that every point of each interval have a continuous graph chart. The cut may be placed outside both model arms by choosing a farthest point from the tip, since a square-free completion must reach radius $1.65$.

Write $U_t=(B+C+it(C-B))/2$, $V_t=(B+C-it(C-B))/2$, and $G_t=\rho(U_t)$, $H_t=\rho(V_t)$. At $e<a<b<c<e+1$ use $A=\gamma(a)$, $B=\gamma(b)$, $C=\gamma(c)$, $A=U_t(B,C)$, $Q=V_t(B,C)$. Keep the three windings $n=(-1,1,0)$ throughout. For $t=1$ and fixed $c$ write $D_+(c)$ and $D_-(c)$ for the signed one-dimensional $b$-degrees of $G=0$ at these contacts with $Q$ respectively inside and outside. Assume the completion is square-free.

**Claim.** These integers are constant separately on $I_-,I_+$ and have the form
$$
 (D_+,D_-)|_{I_-}=(j,-j),\qquad
 (D_+,D_-)|_{I_+}=(j-1,1-j)
$$
for a single integer $j$. Consequently both signs have nonzero degrees on the same entire side. On every compact subinterval of that side, each sign is carried by a compact connected set of triangles spanning the subinterval. There is also a compact connected family of genuine centered rhombi with ratio $t>1$ spanning the subinterval. All of these conclusions use positive separation on each fixed compact subinterval. No phase exclusion at the pivot is assumed.

**Why the slices are compact.** For $t>0$ the triangle is noncollinear and all the indicated orders and winding labels are locally constant on $G_t=0$. Neither $A$ nor $B$ can reach $E$, since the observer arcs would make nonzero windings after closure by their chords at a support. For fixed $c$ in a graph chart, a bounded sequence of ratios with $b\to c$ would give $A\to C$ and all three parameters in that chart. The observer $A$ then projects outside the interval of the projections of $B,C$ and the arc $B$ to $C$ closed by its chord has winding zero about $A$. This contradiction works uniformly on compact subintervals of either side for bounded ratios. All other collisions are excluded. Thus the selected set is compact and relatively clopen on the zero sheet away from collisions, also after the sign split at $t=1$. Degree conservation by isolating neighborhoods gives constancy along each side.

**The charge at a regular slice sums to zero.** Ignore the partner sign and vary $t$ from one to infinity. The nonzero winding about $A$ implies $A\in\operatorname{conv}\Gamma[B,C]$ and
$$
 \frac{\sqrt{1+t^2}}2 |C-B|=|A-B|\le\operatorname{diam}\Gamma[B,C].
$$
For regular $C$ the ratio on the right after division by $|C-B|$ is bounded, uniformly on compact regular subintervals. A graph assumption alone needs a little more care. In a small graph neighborhood of $C$, the same projection argument rules out $A$ inside it. But if $B$ tends to $C$ the displayed convex-hull inclusion already forces $A$ to tend to $C$, independently of $t$. Thus $b,c$ stay uniformly separated even for unbounded $t$, and the displayed inequality bounds $t$ on a compact subinterval. At sufficiently large $t$ there are no selected zeros. One-dimensional degree conservation in $t$ now gives $D_++D_-=0$.

**Jump across the pivot.** Fix $L\in I_-,R\in I_+$. On the strip $L\le c\le R$ retain $b\le c-l$ for small $l>0$. Use the same order $e<a<b<c$ and labels, but impose no wall at the pivot for any of the three marks. There is no escape at $E$. The only boundary pieces carrying selected zeros are $c=L,c=R$ and $b=c-l$. The last piece has only contacts within the pivot chart for all sufficiently small $l$. Indeed $|B-C|\to0$ uniformly there and the graph-chart argument excludes any accumulation elsewhere. By the interval enumeration of §3, all the selected $GO$ rows have middle parameter $B$ in the local order, hence $a<b<c$. Their signed sums on this face for increasing $c$ are $-1,+1$. The compact strip has no upper-gap degeneration since $b>e$ and $c\le R<e+1$.

Conservation on the oriented boundary gives $D_\pm(R)-D_\pm(L)=(-1,+1)_\pm$. For clarity, in coordinates $(b,c)$ the lower edge is traversed with increasing $b$, the sloping edge with increasing $c$, the upper edge with decreasing $b$. The boundary sum vanishes for a globally isolated clopen sheet, using the one-dimensional boundary degree of the scalar $G$ restricted to a relative isolator as in the preceding proof. This argument absorbs both $B=P$ and $C=P$ into the interior. It does not forbid individual 225-degree configurations. For $c<0$ the two earlier marks lie on $W=\Gamma[E,P]$. For $c>0$ the earlier marks may also lie on the initial outgoing segment. On the exact outgoing arm $A=P$ is impossible by the equal radii of $B,C$ that would be required. An all-outgoing selected triangle is a model hit, and that subset has degree zero separately for each sign. Indeed the all-outgoing rows consist of two outside hits of opposite exponents. At fixed small $c>0$, the normalized start $b/(c-b)$ is increasing in $b$, preserving the exponents. Exact dilation gives the same all-outgoing triangles for the entire open outgoing arm and square exclusion prevents any change in their partner signs. Thus on the exact outgoing arm we can insist $A\in W$ while retaining both degrees.

**Connected families.** On a compact subinterval of the selected side, a nonzero one-dimensional degree for each sign supplies a connected set spanning the two ends by the usual clopen separation argument. For the rhombi take a large enough common $T$ as above and isolate the selected $G_t$ zero sheet in $(b,t,c)$ for $1\le t\le T$, ignoring the sign of $H_t$. The planar degree of $(G_t,H_t)$ in $(b,t)$ on each $c$-slice equals, up to orientation, $D_+(c)$, by the boundary degree argument of §2 of spiral-closure.md. At $t=T$ the contribution is zero. All other side boundaries apart from $t=1$ are free of selected zeros. The nonzero degree gives a compact connected subset of the simultaneous zeros meeting the two $c$-ends. Ratios are strictly greater than one by square exclusion. The chord $|B-C|$ has a positive minimum by compactness and separation, and all six distances are at least half this minimum. The family has the prescribed common midpoint and perpendicular diagonals. The hypotheses do not yet supply an opposite ratio on that same family.

**Test for failure.** It suffices to find one regular $C$ on each side with zero signed count of one of the signs, allowing the choices of sign to differ on the two sides. The two zeros need not exclude the existence of either sign geometrically. Under square exclusion they contradict the jump. To force a strict connected crossing by the same planar degree argument, it is enough that these two test slices be free of simultaneous zeros for the selected labels, with zero degree for the same sign, and to use the strip over $[L,R]$ with the pivot cutoff $l$. Its three boundary counts have nonzero signed sum, leading to a connected crossing in the ratio parameter as in the earlier proof.

### The nested family sweeps a whole side as well

There is a separate statement for the triple. Use the cut $e<a_1<a_2<a_3<b_3<b_2<b_1<c<e+1$ without requiring the pivot to lie between the $b$ parameters. Restore the signs and all the labels in §2. The signed three-variable degree jumps by $-1$ from the incoming to the outgoing side. Thus for one of these two sides every compact subinterval has one compact connected family of nested triples covering it. The side here need not be the one selected by the single-triangle test.

Indeed on compact subintervals away from the pivot each factor is separated from collapse as before. At $c=0$ a collision of any triangle forces $b_1\to c$ and $a_1\to c$ as the cut excludes a gap of one. Nesting forces the entire triple to collapse. Isolate the compact noncollapsing slice at zero by deleting a small neighborhood of this diagonal. Such a separation exists since there is no small selected triangle at $c=0$ in the exact model, by the zero-endpoint exclusion. The surviving degree agrees at sufficiently small negative and positive $c$ by ordinary continuation. The deleted portion contributes nothing at a small negative $c$, since every local selected row has positive $c$ by §3. For small positive $c$ it contributes all 21 triples in §3, whose signed sum is $-1$. This proves the jump. On a subinterval with nonzero degree, the same clopen argument supplies the connected family, including the actual fourth marks by §5. This conclusion concerns full triples and leaves the side selection existential.

## 7. New local diameter bounds

Call $K$ a local diameter bound if each subarc in the neighborhood has diameter at most $K$ times the distance between its endpoints. In the general signed test from [the spiral closure proof](spiral-closure.md), the earlier bound $K<2$ can be replaced by
$$
 K<\frac{\sqrt2+2+\sqrt6}{2\sqrt2}=2.07313\ldots
$$
for the chosen winding vector. We include both local exclusions, as they can be used independently of the nested count.

### Short arc outside the right vertex

Suppose selected triangles shrink in local order $A,B,C$. Normalize $A=0,B=1,C=i$. The positive arc $B$ to $C$, closed by its chord, has winding $-1$ about $A$. It meets the negative real ray at $R=-u$, $u>0$, since the chord misses the ray. Travel backward from $A$ to a fixed earlier point outside the small chart. The winding of the shrinking loop there is zero, so this path must meet the loop. Injectivity forces a hit $V$ on the open chord $BC$. Inverse continuity puts $V$ locally before $A$.

The subarc from $V$ to $B$ contains $A,B$, the one from $V$ to $C$ contains $B,R$, and the one from $A$ to $R$ contains $B,R$. Hence
$$
 K|V-B|\ge1,\qquad K|V-C|\ge1+u,\qquad Ku\ge1+u .
$$
Adding gives $K\sqrt2\ge2+1/(K-1)$, yielding the lower bound on $K$ above. For order $B,C,A$ reverse traversal and interchange the endpoint roles, using the nonzero winding and the ray opposite $C$. This proves the lower-face exclusion.

### Short arc containing the right vertex

Suppose upper hits with positive triangle order and winding vector $(-1,1,0)$ shrink to one site. On the short local interval the parameter order is $C,A,B$. Then **no neighborhood of that site can have diameter constant at most $17/5$**. The sign of $Q$ is immaterial.

Assume such a neighborhood exists and use $K=17/5$. Every subarc in it has diameter at most $K$ times its endpoint distance. Normalize each small triangle by a direct similarity so $A=0,B=1,C=i$. Points at bounded normalized distance from a vertex belong to the original neighborhood for sufficiently small triangles, by continuity of the inverse Jordan parametrization.

The short arc $C$ to $A$, closed by the chord back to $C$, has winding $+1$ about $B$. It must meet the rightward ray from $B$ at $R=w>1$, since the return chord misses this ray. The local interval from $R$ to $B$ contains $A$. Therefore
$$
 K(w-1)\ge w,\qquad w\ge17/12.
$$

Take a fixed later parameter outside a small chart of the collapse site. Its image lies outside the shrinking loop from $C$ to $A$ and back along the chord. Traveling from $B$ to this parameter must change the winding of the loop from one to zero. The arc cannot meet the curve part by injectivity, so it must meet the open segment $AC$ at $V=iv$, $0<v<1$. Inverse continuity places $V$ locally after $B$. The interval $A$ to $V$ contains $B$, whence
$$
 Kv\ge\sqrt{1+v^2},\qquad v\ge 1/\sqrt{K^2-1}>3/10.
$$

The long positive arc $B$ to $C$, closed by its chord, has winding $-1$ about $A$. On the negative real ray there is a long-arc point $-t$ closer to $A$ than a short-arc point $-u$, where $0<t<u$ and the short arc is $C$ to $B$ through $A$. Indeed, the chord misses the ray and the long loop must meet it. If no such pair existed, take a point strictly between the farthest short hit (allow $A$) and nearest long hit. Compactness and injectivity permit this choice. At this point the long loop still has winding $-1$ by moving out from $A$, while the short loop has winding zero by moving inward from infinity. The two return chords cancel. The sum contradicts positive Jordan winding.

Since $-u$ is on the shrinking short arc and $t<u$, the long-arc hit $-t$ is also local, either before $C$ or after $B$. The local interval $C$ to $V$ contains $R$ and $-u$, so
$$
 w+u\le K(1-v),\qquad u<119/50-17/12=289/300<1.
$$

* If $-t$ is after $B$, then both local intervals from $A$ and $-u$ to $-t$ contain $B$. Thus $Kt\ge1+t$ and $K(u-t)\ge1+u$. These give $t\ge5/12$ and $u\ge145/144$, impossible.
* If $-t$ is before $C$, then the interval from $-t$ to $A$ contains $R$, and the interval from $-t$ to $-u$ contains $C$. Thus $Kt\ge w+t$ and $K(u-t)\ge\sqrt{1+u^2}$. The first gives $t\ge85/144$. But $K(u-85/144)-\sqrt{1+u^2}$ is strictly increasing for $u>0$ and is already negative at one, as $1003/720<\sqrt2$. This too is impossible.

This proves the threshold. Applying it to a chamber with no pivot exits excludes upper compensation whenever every possible upper site has a neighborhood satisfying this diameter condition.

Combining the two local exclusions with the degree argument in §2 of the spiral closure proof gives a compact connected crossing of the two strict diagonal inequalities for the specified tip when every other point has either a local graph chart or the improved local diameter bound. The pivot contributes $-1$ at the lower end for the inside sign and zero at the upper end. Compactness and the local exclusions remove all other end contributions for sufficiently small gaps. A nonzero planar degree forces the crossing with a positive lower bound on all six distances.

## 8. Evidence and remaining problem

The [Lean module](../SquarePeg/NestedTransport.lean) checks shared-mark rigidity, the two-side arithmetic, connected transport given a conserved count on clopen pieces, the pivot geometry, the angle and return implications, a rational diameter estimate and the cap side bound. Integer intervals check the root ordering, crossing sums and examples. The degree construction on three triangles, the lifting to actual fourth contacts, the identification of the winding classes, and the geometric conclusions here are paper arguments. The illustration uses approximate numerical positions on the local model.

A four-agent effort covered the degree across the two arms, the geometry of the upper collapse, and two independent challenges to the proposed exclusions. The lead developed and integrated the joint count and the fourth-contact extension. Two other readers checked the pivot exit argument. The full ten-role review did not run. The extension in §5 and the combined paper have not been independently peer reviewed.

**Remaining problem.** The two representations alone can no longer replace a pivot exit. It is still necessary to exclude a connected family reaching an exterior exit with all the nesting and sign information above. The example with an indentation realizes an exit configuration on a curve with squares. Its existence alone does not give the required transport. Another route is to join a short and a long parallel side on a single connected family of four distinct marks at positive separation. Then the ratio reaches one. Neither implication is proved here.
