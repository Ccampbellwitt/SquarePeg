# A second diagonal mark rules out one return order

December 29, 2026

## Conclusions

Fix a common positively supported seed of the [original marked 216° family](side-passage.md) at sufficiently small initial side. Use the positive orientation of the Jordan boundary $\Gamma$ of the disk $D$, and the supporting cut of [the two projections](double-projection.md). Suppose the increasing union of the seed components misses contact and returns at shrinking sides to $Z$. Write
$$
 C-A=i(B-A),\quad Q=B+C-A\in\operatorname{int}D,\quad s=|B-A|>0,\quad X=A+\ell(Q-A),
$$
where $0<\ell<1$, $X$ is on the positive arc $BC$ and $W_X=180$. Angles are in degrees. The following results are on paper.

* If the limiting directions at $Z$ omit **any open interval**, the order $C,A,B$ is impossible on trapped crossings from arbitrarily small sides to a fixed small side. Only $B,X,C,A$ remains, with an additional hit $Y$ after $A$ on the open segment $(X,Q)$.
* A **45° limiting gap** requires marks $P_j\ne Z$ tending to $Z$ with
$$
 \frac{\operatorname{diam}\Gamma[Z,P_j]}{|Z-P_j|}\longrightarrow\infty ,
$$
where the numerator uses the short local parameter arc. Thus a bound for this ratio just at $Z$ excludes the return. No bound for arbitrary pairs of nearby points is needed.

Every crossing below belongs to the original family. The second mark is an auxiliary lift. Positive support refers to the original clopen degrees and does not prescribe a particular simple root. Arbitrary radial folds, smaller gaps in the remaining order and unrestricted full winding are still open.

## 1. Three readings transported from the initial tip

Let $\Theta_R$ be the [disk argument about a boundary observer](angle-observer.md). Put $\delta=\arctan(\ell/(1-\ell))$. On the entire given family,
$$
 \Theta_A(X)-\Theta_A(Q)=360,\qquad
 \Theta_C(X)-\Theta_C(A)=\delta,\qquad
 \Theta_B(X)-\Theta_B(Q)=90-\delta .                         \tag{1}
$$
The differences from the asserted values are continuous multiples of 360, so the witnesses for these readings can be different members of one connected crossing.

At the starting tip $P$ write $r_U=|U-P|$. Use the initial cap crossing from the seed to a fixed collar top in [§§4–5 of the two projections](double-projection.md). On sufficiently deep crossings, $B,C$ are incoming, $r_A<r_C<r_B$, and $0<\theta_C-\theta_B<135-\epsilon$ for some fixed $\epsilon>0$. Here $\theta$ is the original spiral argument. Indeed the [integer enclosures](../tests/test_angle_lifts.py) give $r_A<0.54r_C$ and $48<\theta_C-\theta_B<125$ on all nine exact roots. Use slightly wider neighborhoods and the persistent base clusters proved there. Otherwise arbitrarily deep crossings to the fixed collar top would give a persistent cluster outside the list. No individual $X$ roots are matched through folds.

Parametrize the incoming arm outwards from $P$. The mark $X$ lies between $C$ and $B$ on this arm. Neither $r_X=r_B$ nor $r_X=r_C$ is possible. At equal radius the angle error can be made arbitrarily small on one arm, while both distances are at least $s/\sqrt2$ and all radii at most $(5+\sqrt2)s$. Both comparisons therefore have constant signs. Choose a fixed small radius below the minimum on the compact arm tail beyond the earliest possible top parameter of either mark. The low parameters tend to zero. By connectedness the $B$ projection covers the first outward hit of this radius and the $C$ projection covers the last. Those witnesses give $r_X<r_B$ and $r_X>r_C$ respectively.

At the last-hit $C$ witness, all of $B\to X$ lies outside radius $r_C$. For $R=A,C$ its turn in coordinates with $P=0$ is
$$
 \theta_X-\theta_B+\arg(1-R/X)-\arg(1-R/B).
$$
The principal corrections stay in $(-90,90)$ along the arc. By the phase bound and radial order the first difference lies between a small negative error and $135-\epsilon$ plus a small error. The turns are strictly between $-315$ and $315$. Their residues are $45$ at $A$ and $\delta-45$ at $C$, so these are the actual turns. At the first-hit $B$ witness the arc $X\to C$ stays inside radius $r_B$. Factor $U-B=-B(1-U/B)$ there. The turn at $B$ has magnitude below 180, hence equals $\delta-45$. Adding the [known readings](side-observers.md) proves (1).

Initially $B<X<C<A$ in the supporting cut. Neither $A$ nor $C$ can hit the cut by their old observer tests. Nor can $X$, since it is strictly between a boundary point and an interior point. Hence $X<C<A$ throughout the family. We allow $B$ to cross the cut.

## 2. A connected second mark

On any compact connected piece $K$ of this family parametrize the positive arc $AB$ by the unit interval. For the moving boundary observer $R$ on it put
$$
 g(R)=\Theta_R(X)-\Theta_R(Q).
$$
Neither $Q$ nor $X$ belongs to this arc. The disk parametrization gives joint continuity. By (1) the endpoint values are $360$ and $90-\delta$, so $g-180$ has signed degree $-1$. At every zero $Y$, the directions to $X,Q$ are opposite. Thus
$$
 Y=A+m(Q-A),\qquad \ell<m<1,\qquad \eta=\arctan(m/(1-m)).
$$
One compact connected set of zeros projects onto **all of $K$**. For each clopen piece of the joint zero set take the signed index of its restriction to a fiber. This is continuous in the base by [cylinder transport](turning-sectors.md), hence constant. At one base point these indices are finitely additive, nonzero on the whole set, and zero for each clopen missing any fiber. Compact clopen separation gives a component meeting every fiber. [Lean](../SquarePeg/DiagonalFibers.lean) proves this from the continuous scalar test and endpoint inequalities. Each compact crossing can be lifted separately. There is no need for a continuous choice of a single root.

## 3. Moving the interior sector

Take $Z=0$ and a maximal limiting gap $(0,L)$ in positive coordinates. By the [previous exclusion](nearest-winding.md), $0<L\le45$, and closed subsectors of the gap are interior near zero. For $0<2e<L$ the crosscut normalization of [the equality proof](turning-sectors.md) gives these ranges near zero.

| Position relative to the observer | Argument |
|---|---|
| Earlier boundary mark | $(L-e,360+e)$ |
| Later boundary mark | $(L-360-e,e)$ |
| Point of the punctured domain chart | $(L-360-e,360+e)$ |

The bounds hold at zero and uniformly for sufficiently late **nearest marks** $V$ approaching zero on either arm as in [§2 of nearest-point winding](nearest-winding.md). To check the latter assertion, take the centers in the gap at fixed angle $\beta$ from the relevant edge with $0<2\beta<L$. Directions of nearest marks approach that edge. Directions from the marks to the centers approach the inward normals $90$ or $L-90$. The interior disk radii are comparable with $|V|$. Hence rays from $V$ at angles in $[e/2,L-e/2]$ stay in the open disk for initial lengths $c_e|V|$ by uniform positivity of the dot products. Beyond this length, the sum of the edge vector and the new displacement stays in a compact interior subsector based at zero. This provides a sector based at $V$ to a uniform positive radius. Normalize the lift first on this sector. At the observer the local crosscut argument assigns the two branches. They persist on the local earlier and later arcs by avoidance of the sector. For the domain bound use a common small relative disk neighborhood of zero punctured at $V$. It is connected, and the extreme lifts are excluded by the readings along the free rays. Choose the trapping chart small after fixing $e$.

Use [the compact trapping argument](nearest-winding.md) for pieces with low marks approaching zero and reaching a fixed small side $t$. Each mark stays in a local parameter interval by localization and the side bound. Its projection either converges uniformly to zero or, on a subsequence, eventually covers each fixed sufficiently near mark on one punctured arm. Indeed its image is an interval with one endpoint or interior value approaching zero. In the second case one may prescribe a fixed sufficiently late nearest witness on that arm. We may restrict to a smaller fixed top by taking the component through the low point, which reaches that top by compact separation.

## 4. Excluding the order C, A, B for every positive gap

Suppose there are trapped crossings with order $C,A,B$ as above. We need witnesses in two roles, then a third on the connected lift.

**The apex sweeps.** Otherwise the $A$ projections shrink uniformly to zero. Since $C,B$ have distances at least $t$ from $A$ at the top, their projections cover fixed initial segments on opposite arms. Realize any fixed near mark in either role and take a limit with $A=0$. The side stays positive by its distance from $A$. The later mark $B$ and $\Theta_A(B)-\Theta_A(Q)=315$ constrain limiting directions of $B$ to $[L-45,0]$ as the fixed marks tend to zero. Those of $C$ belong to $[L+45,90]$ by the quarter turn. Here one first fixes the angular margin and then lets it decrease. Both arms would be confined in the limit to an arc of width 135, contradicting [the gap theorem](nearest-winding.md).

**The other base mark sweeps on a further subsequence.** Otherwise $B$ shrinks uniformly to zero. Now $C$ covers an initial incoming segment. Realizing each fixed sufficiently near $C$ and taking a positive-side limit gives
$$
 B=0,\qquad A=C/(1-i),\qquad \Theta_0(A)=\Theta_0(C)+45 .
$$
Indeed the two readings at $B$ relative to $Q$ are 90 and 45. The limit $A$ is incoming by order. Choose the initial radius so small that every incoming mark within it is in the covered interval. The new mark is nearer by a factor $\sqrt2$ and can be used as the next $C$. Iteration contradicts the upper bound of §3 on a single normalized lift at zero.

**Compare the same lifted component at both witnesses.** Take the connected lift of §2 on each sufficiently late crossing. Its order is $C,A,Y,B$ with $X$ earlier than $C$. At a nearest $A$, the readings of $Y,B$ are both later. The reading of $Y$ equals that of $Q$ modulo 360. Adding a turn to the latter would give a reading above $L-e>e$. Subtracting a turn gives a reading below the later range since $Q$ reads 315 below $B$. Thus
$$
 u=\Theta_A(B)-\Theta_A(Y)=315 .
$$
At a nearest $B$, both $A,Y$ are earlier, so
$$
 v=\Theta_B(Y)-\Theta_B(A)=-\eta+360k,\qquad k\ge0,
$$
since their range has width below 360. The two integer offsets are continuous on the connected lift. Hence both conclusions hold there simultaneously.

For the positively ordered triple $A,Y,B$, put $w=\Theta_Y(A)-\Theta_Y(B)$. Then $u+v+w=180$. Indeed the sum is 180 modulo 360 by the three pairs of opposite vectors. It is continuous on the connected space of positively ordered boundary triples and equals 180 on $A,B,C$ by the original opposite windings. It follows that
$$
 w\le -135+\eta<-45.
$$
But $Y$ cannot shrink uniformly to zero. In that event prescribe a fixed nonzero swept apex $A_*$ and take a limit with $Y=0$. The side stays positive since $|Y-A_*|\le\sqrt2s$, and $|B-Y|\ge s/\sqrt2$. The limit has $A_*$ earlier and $B$ later at zero. Thus $w>0$ by §3, impossible even for the weak limiting bound $w\le-45$. Consequently a subsequence sweeps a nearest $Y$, where the same contradiction $w>0$ applies directly.

This excludes this order at the level of connected passages to a fixed side. It does not exclude isolated triangles of that order.

## 5. The surviving order and the turns at C

Now the local order is $B,X,C,A$. Use the test in §2 on the subarc from $A$ to the fixed supporting cut, which is on the positive arc $AB$. At the cut the reading difference tends to zero as $X,Q\to Z$ by continuity away from the observer. Hence at sufficiently small configurations there is a mark $Y$ in $(X,Q)$ locally **after $A$**. It is local because it tends to $Z$ and the boundary parametrization has continuous inverse.

The $C$ projection must sweep. Otherwise, as in §4, both $B$ and $A$ cover initial segments of opposite arms with $C=0$ in the limiting configurations. The difference $\Theta_C(B)-\Theta_C(A)=45$ places their limiting directions in $[L,45]$ and $[L-45,0]$ respectively, contradicting the gap theorem. At a nearest $C$ the earlier and later bounds give
$$
 \delta\ge L-2e,\qquad
 \Theta_C(Y)-\Theta_C(A)=\eta-360<-270,\qquad
 \Theta_C(B)-\Theta_C(Y)>315 .
$$
Indeed $X$ is earlier, $Y$ is later, and $\eta>\delta$. The representative $\Theta_C(A)+\eta$ for $Y$ exceeds the reading of $X$, and both $A,Y$ are on the same later branch of width below 360. This determines the shift. In particular at $L=45$ we have $\liminf\ell\ge1/2$ along nearest witnesses with margins decreasing to zero. The large negative turn is on the local arc $A\to Y$. The turn from $Y$ to $B$ can use the remote arc.

## 6. Deep radial returns at equality

Let $L=45$. Use a trapped sequence with fixed small top, now necessarily in order $B,X,C,A$.

**A tiny subarc from zero to C.** If its diameter is $o(s)$, the marks $A,B,X$ lie outside it by their distances from $C$. Thus $A$ is outgoing and $B,X$ incoming. Move the observer from $C$ to zero along this tiny arc. The argument differences between the other marks change by $o(1)$, since their directions change by $o(1)$ throughout the motion and their lifts are continuous. The 45° reading and the two branch bounds at zero imply
$$
 A/s\to1,\qquad B/s\to1+i,\qquad Q/s\to i .
$$
In fact $\liminf\ell\ge1/2$ as well by (1) at $C$ and the incoming bound for $X$.

**Two barriers.** Restrict to decreasing tops. By [the nearest-center equality estimate](turning-sectors.md) there are nearest witnesses with sides $r_j\to0$ and $|C_j|=o(r_j)$. If the arc from zero to $C_j$ has diameter at least a fixed multiple of $r_j$ on a subsequence, the conclusion follows with a nearest mark already. Otherwise the preceding estimates apply. Use $A_j,B_j$ as test marks on their respective arms to construct nearest marks $D_j^+,D_j^-$ by [the two-arm construction](nearest-winding.md). Their radii are asymptotic to $r_j,\sqrt2r_j$. Write $K_j$ for the closed local arc between them through zero and $M_j$ for its diameter. Then $M_j\to0$ and $M_j\ge r_j/2$ eventually. Whenever $C=D_j^\pm$ on the crossings with sides tending to zero, $r_j/s\to0$. The chord-hit estimate for middle $C$ uses only nearestness for the constructed center, the local order and the winding labels. It applies on either arm, independently of which crossing supplied the test marks.

**Clip a later crossing.** In fixed length units choose a sufficiently late crossing of the original sequence with low $C$ strictly between the barriers and low side $o(r_j)$. At its low configuration also require $|U_R|<90$ for all observers outside the relative interior of $K_j$, where $U_R=\Theta_R(B)-\Theta_R(Q)$. For each fixed $j$ this follows by compactness of that remote set and continuity as $B,Q\to Z$. In the closed portion
$$
 C\in K_j,\qquad s\le\sqrt{r_j},
$$
the component through the low point reaches a face by compact clopen separation from the fixed top. Let $\lambda_j$ be the exit side. Then $r_j/\lambda_j\to0$ by the barrier estimate on the first face or directly on the second.

**Use the exit apex as a fixed observer.** Suppose on a subsequence that $M_j=o(\lambda_j)$. At the exit the tiny-arc estimates give $R_j=A_{\rm exit}$ with $R_j/\lambda_j\to1$. Thus this outgoing mark lies after all of $K_j$. On the entire clipped component $B<C$ and $C\in K_j$, so $B$ never meets $R_j$. The fixed-observer reading $U_{R_j}$ is continuous there. It starts below 90 and equals 315 at the exit. Connectedness gives a configuration where it equals 180, hence $R_j\in(B,Q)$.

Here $|R_j|\le M_j+\sqrt2s$ by the distances from $C$. Thus $M_j=o(s)$ and the same tiny-arc estimates give $B/s\to1+i$ and $Q/s\to i$. Every point of $[B,Q]/s$ has imaginary part tending uniformly to one with bounded real part. This contradicts $R_j/|R_j|\to1$.

Consequently $M_j\ge c\lambda_j$ eventually for some $c>0$. One barrier-to-zero arc has diameter at least $M_j/2$, while both barrier radii are $O(r_j)=o(\lambda_j)$. This proves the stated divergence **at nearest marks themselves**. Such deep excursions can still shrink in absolute diameter, so continuity alone does not exclude them.

## Verification and scope

[DiagonalFibers.lean](../SquarePeg/DiagonalFibers.lean) identifies clopen mass with the indicator jump, proves additivity and transport and obtains a compact connected lift over the entire base. The second-mark instance assumes continuous readings with the stated endpoint bounds. The module also checks selection of representatives, the three-observer arithmetic, impossibility of repeated steps on a bounded lift and diagonal inequalities. The [integer test](../tests/test_angle_lifts.py) verifies the margins in §1. The moving sectors, sweeps, Jordan geometry and scale argument remain on paper. Lean still needs the marked product formula, the orientation comparison between projections and the identification of actual cutoff rows. Extraction of a starting family for general Jordan curves also remains open.

The lead developed the second-mark test, fixed-cut selection and Lean integration. Euclid checked the initial readings via separate radial witnesses. Erdős obtained the three-observer exclusion and Gauss checked it independently. Gauss supplied the two-barrier proof. Erdős reviewed it and strengthened its final step with the fixed exit observer. Several degree, turn, connection and scale roles were combined. The full ten-person rotation did not run.
