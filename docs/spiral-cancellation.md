# What survives cancellation at a spiral tip?

Square Peg research · December 29, 2026

**Conclusion.** The distant excursion and the signed winding requirements can hold simultaneously. Even the whole compensating spiral can sit inside the distant sector. The example in §2 has an inscribed square. It disproves the proposed incompatibility of those two tests in isolation.

There are stronger restrictions. On a hypothetical square-free completion two moving vertices must each sweep an entire intervening arc. A failure of either of two viewing-angle tests on each side, before another possible collapse, forces a connected crossing of the two diagonal inequalities. A second argument confines the first passage to radius 1.65. In the absence of a specific 225° phase change the compensating triangles must sweep the complementary arc with their third vertex as well. The arbitrary join is still open.

## 1. Geometry and signed counts

Use a positively oriented Jordan curve with period-one parametrization $\gamma$. The pivot is $P=0$, the terminal radius is one, and the prescribed arms in a local increasing parameter are
$$
g(s)=|s|\exp(i\delta\,\mathbf 1_{s<0}-ik\log |s|),\qquad
g(0)=0,\qquad \delta=216^\circ,\quad k=2\pi/\log 2.
$$
Take the parameter affine in the model coordinate near each tip. The incoming arm ends at the pivot. The outgoing one starts there. Write $J$ for the compact rest of the curve, from $1$ to $e^{i\delta}$, and $d=\min_{z\in J}|z|>0$. Let $T(z)=\arg z+k\log|z|$ and $D_r z=r e^{-ik\log r}z$. Angular bounds in degrees use the corresponding conversion of the whole formula. Reflection with parameter reversal handles the opposite pitch, exchanging the roles of the two arms.

The preceding [spiral closure proof](spiral-closure.md), §6, forces either a connected family of rhombi across diagonal equality with side greater than $d/5$, or a point of $J$ of radius greater than $1.5$ with $156^\circ<T<183^\circ$ modulo a turn.

For $X=\gamma(s)$ and $Y=\gamma(s+h)$ set
$$
 U_t=(X+Y+it(Y-X))/2,\qquad V_t=(X+Y-it(Y-X))/2.
$$
Let $G_t,H_t$ be signed distances to the curve at $U_t,V_t$, positive inside. Omit $t$ at one. At $G=0$ use $(A,B,C)=(U_1,X,Y)$. At $H=0$ use $(V_1,Y,X)$. Then $C-A=i(B-A)$ and $Q=B+C-A$ is the other prediction. Write $I$ if $A$ is on the forward open arc from $X$ to $Y$, and $O$ otherwise. The winding $n_A$ is the winding about $A$ of the positive arc between $B,C$ avoiding $A$, closed by its return chord. Define $n_B,n_C$ cyclically. Record also the sign of the other prediction.

Each crossing is counted with exponent $+1$ for a change from negative to positive in increasing $s$, and $-1$ for the reverse. In general use the one-dimensional degree near the selected compact zeros. For $0<l<1/2$ the two faces of $l\le h\le1-l$ are identified by swapping endpoints. This exchanges $GO$ with $HI$ and $HO$ with $GI$ on the short-gap circle and preserves the geometric triangle and crossing exponent.

### What the interval calculation gives

For positive pitch the full list of nonzero signed sums with the other prediction inside is

| Letter | $(n_A,n_B,n_C)$ | $216^\circ$ | $243^\circ$ | $252^\circ$ |
|---|---|---:|---:|---:|
| $GO$ | $(-1,1,0)$ | $-1$ | $1$ | $1$ |
| $GO$ | $(0,0,0)$ | $1$ | $-1$ | $-1$ |
| $HO$ | $(0,0,1)$ | $1$ | $-1$ | $-1$ |
| $HO$ | $(0,1,0)$ | $-1$ | $1$ | $1$ |

The outside sums are the negatives. For negative pitch exchange the last two entries of the exceptional $GO$ vector and negate both $GO$ rows.

The [integer interval test](../tests/test_compensating_spiral.py) computes the full lists in both pitches. It uses the reduction in §3 of the preceding proof with openings $144^\circ,117^\circ,108^\circ$ before local reversal and rotation. The enumeration gives respectively 164, 154, 148 separated hits per pitch, each with partner off the two arms. In the two new cases the tail phase increments $135^\circ,225^\circ$ stay at least $18^\circ,27^\circ$ respectively from a target after allowing either starting arm. The error is below $11/255$ radians for the tail, which includes the zero endpoint limit. Thus the same tail exclusion applies. The local reversal changes the winding vector $v$ to $e_m-v$ with $m$ the middle parameter vertex, interchanges the predictions and flips the partner sign. Both parameter direction and interior side reverse, preserving the exponent.

Dilation to a unit gap would detect any square on a pair of unbounded arms. Hence each model by itself is square-free. Locality, dilation and the invariance of the winding labels under a change of positive completion give these same counts at every sufficiently small gap. The interval arithmetic and the topological reductions are separate checks.

## 2. A completion satisfying both requirements

Use the same positive pitch for two tips. Start with a disk of radius two centered at zero. Continue the first arms to radius two, then use the circular arc from $0^\circ$ to $216^\circ$. Here $D_2 z=2z$. This extends the original unit arms through the full passage of §6. On the outgoing extension the lifted phase is zero all the way to radius two.

Put $e=e^{i108^\circ}$ and
$$
 L=64\exp\left(\frac{62\pi}{180k}\right).
$$
Center a unit disk at $Le$ and use a $252^\circ$ tip there, rotated so that the midpoint of its circular closing arc faces $-e$. A $243^\circ$ tip works too. For $w=\sin 5^\circ$, cut out the middle open portion of each closing arc with transverse half-width $w$. In axes $e,ie$ connect
$$
 (\sqrt{4-w^2},\pm w)\quad\text{to}\quad (L-\cos 5^\circ,\pm w)
$$
by straight segments matching the signs. These segments are outside the open disks. In each disk radial untwisting is a homeomorphism sending the two arms to radii. The retained arcs and bridges therefore form a simple closed curve, oriented positively on both germs. There are only regular pieces and ordinary corners elsewhere.

At the second center the twisted phase is $170^\circ$ modulo $360^\circ$. On its entire unit disk the variation is at most $(1+k)/(L-1)<11/63$ radians, less than $11^\circ$, by the logarithm series. Every point of this disk has radius greater than $1.5$ and phase strictly between $156^\circ$ and $183^\circ$. The two tips cancel every signed entry for all sufficiently small gaps. The ordinary corners have zero reduced word as explained in §3.

**There is a square.** The circular square in §6 of the preceding proof has its fourth point at phase between $156^\circ$ and $183^\circ$ by the moving-branch bounds at the starting mark. Its other three points lie on the arms. Scaling by two keeps the fourth point clear of the first cut near $108^\circ$. The side lies strictly between $1.62482$ and $1.62486$ in the original units. Continuity keeps this crossing for a small interval of angles. The counterexample concerns the proposed criteria, never the Square Peg conjecture.

## 3. The order that the signed totals lose

**Theorem.** Any positive Jordan curve with a finite nonempty collection of the $216^\circ,243^\circ,252^\circ$ exact germs, either pitch independently, and regular $C^1$ arcs with finitely many ordinary corners elsewhere has a positive-size square. In fact every sufficiently nearby diagonal ratio occurs at a uniform positive size. The order argument alone does not put those rhombi on one component.

Read crossings in order, retaining prediction, $I/O$, partner sign, winding vector and exponent. Cancel consecutive inverse letters, first keeping the ends of each tip window fixed. Encode the first eleven symbols as follows, with a negative integer denoting the inverse. No $HI$ symbol is among them.

| Code | Letter and vector | Code | Letter and vector |
|---:|---|---:|---|
| 1 | $GO^-(0,0,0)$ | 2 | $HO^-(0,1,0)$ |
| 3 | $GO^+(0,0,0)$ | 4 | $HO^+(0,1,0)$ |
| 5 | $HO^+(0,0,1)$ | 6 | $GI^+(1,0,0)$ |
| 7 | $HO^-(0,0,1)$ | 8 | $GO^-(-1,1,0)$ |
| 9 | $GO^+(-1,1,0)$ | 10 | $GO^+(-1,0,1)$ |
| 11 | $GO^-(-1,0,1)$ | | |

The resulting lists, in order of increasing parameter, are

| Tip and pitch | Reduced list |
|---|---|
| $216^\circ$, positive | $-1,2,3,-4,5,-6,-7,8,5,-9,6,-5$ |
| $216^\circ$, negative | $4,-6,10,-4,-11,2,6,-4,5,-3,-7,1$ |
| $243^\circ$ or $252^\circ$, positive | $4,-3,-2,1,5,-6,9,-5,-8,7,6,-5$ |
| $243^\circ$ or $252^\circ$, negative | $4,-6,-2,11,4,-10,6,-4,-1,7,3,-5$ |

The test compares the reduced interval output with the literal lists in the Lean source. At each joint at most one pair cancels, by comparing the last two and first two entries of all sixteen ordered pairs. Each block retains its internal ten letters even after simultaneous cyclic reduction, including a code of absolute value 8 through 11. This also works for a single block.

Here is the topological reason that a square is forced. Suppose there is no simultaneous zero on the closed slab $l\le h\le 1-l$. On its compact zero sets the labels are locally constant. For each label take a disjoint narrow neighborhood and trace one oriented circle as its residual crosses a small band from negative to positive. Collapse everything outside these bands to a common base point. The continuous map to the resulting bouquet gives freely homotopic loops on both ends. On a row its cyclically reduced word is precisely the sequence above, since within each isolating interval the net number of turns is the difference of endpoint signs divided by two. This construction includes nontransverse crossings. See the [diagonal cylinder argument](../research/2026-12-16-c4-diagonal-word.md).

Regular pieces have no short right triangles by the narrow cone of their chords. At an ordinary corner deform the arms to tangent rays and then to a line, as in §4 of the preceding proof. The row cuts can be kept on regular collars with no hits, so this is a based homotopy. The exclusion of a square on two distinct rays follows because each ray would have to contain two vertices, and the two lines through disjoint vertex pairs are parallel or intersect between the vertices. Thus the corner contributes the empty based word.

Endpoint exchange would require as many $HI$ as $GO$ letters after cyclic reduction. There are none of the former and at least one of the latter. This contradiction forces a square. For sufficiently small fixed $l$ there are no simultaneous zeros on the end rows, so compactness preserves the two end words for $t$ near one. Endpoint exchange still applies at each $t$. For
$$
 m_l=\min_{s,\,l\le h\le1-l}|\gamma(s+h)-\gamma(s)|>0
$$
the square side is at least $m_l/\sqrt2$. Restricting to $1/2<t<3/2$ gives all six distances at least $m_l/2$ throughout the nearby ratio conclusion.

## 4. An entire arc must pass two tests

This section and §5 allow an arbitrary joining arc. Assume the completed curve has no square. For each sign of $Q$ separately, the following conclusion holds.

**Transport theorem.** At every sufficiently small $l$ there is a compact connected set of positive-order triangles $A,B,C$ with
$$
 C-A=i(B-A),\qquad n=(-1,1,0),\qquad l\le h\le1-l,
$$
and the prescribed sign of $Q$. It meets a gap face at the spiral and a gap face elsewhere. They can be the same face. Along a sequence $l\downarrow0$ the other end collapses to a point $Z$ of $J$, possibly an attachment. On an entire open subarc from $P$ to $Z$ every point $p$ passes **both** of these tests, possibly using different triangles.

1. With $A=p$, the forward arc $B$ to $C$ avoiding $p$ has net change of argument about $p$ equal to $-270^\circ$ and the endpoint distances to $p$ are equal.
2. With $B=p$, the forward arc $C$ to $A$ avoiding $p$ has net change $+405^\circ$ and $|C-p|=\sqrt2\,|A-p|$.

In particular the second test requires every ray from $p$ to meet the curve again. Both tests use actual triangles having the prescribed partner sign. The choice of subarc and $Z$ can depend on that sign.

**Proof.** On the slab select $G=0$, label $O$, $n=(-1,1,0)$ and the given partner sign. The resulting set $K$ is compact, since the sign cannot vanish by square exclusion. The two face windows close to the pivot together give signed difference $-1$ for the inside sign and $+1$ for the outside sign by §1. Choose their cuts on regular parts of the arms. The rest of the two faces in $K$ is compact and disjoint from those windows.

If no component met both groups, compactness and the equality of components and quasicomponents would give a clopen part of $K$ containing all pivot face hits and none of the others. Any such part is also clopen in the full $G$ zero set. Its signed face difference is zero. Indeed isolate it by a neighborhood with zero-free relative boundary and use homotopy invariance of the one-dimensional degree under variation of $h$. More explicitly, around each fixed $h$ use finitely many isolating intervals in $s$ with nonzero endpoint values. By compactness and separation the same intervals work for nearby $h$, and their endpoint signs persist. A whole zero circle has degree zero, with the same total on nearby circles. The count is locally constant, hence constant. This contradicts the nonzero window difference and proves connected transport.

At either gap face the chord length tends uniformly to zero. The inverse parametrization puts all three marks close in parameter as well. Away from the pivot the open arms are regular, so a subsequence of the other face contacts collapses to $Z\in J$. The projection of the first group converges to the pivot by the same locality.

For these triangles the cyclic order is $A,B,C$. The return chords subtract angles $90^\circ,45^\circ,45^\circ$ respectively. The actual forward turns about the three observers are therefore $-270^\circ,405^\circ,45^\circ$. The distance relations follow from the right triangle. Neither $A$ nor $B$ can be a supporting point of the entire curve, where every avoiding argument lies in a closed semicircle. Cut the parameter circle at one fixed supporting point distinct from $Z$. Such a choice exists since the convex hull has interior. Both projections now have continuous real coordinates on the connected set. Each covers the interval between its two endpoint values. Every fixed point strictly between the limiting sites in this cut is therefore covered by both projections for sufficiently large indices. No limit of zero-length triangles is used to supply the tests at that point.

**A positive-size corollary.** Take an open subarc around the tip, with a graph or local diameter bound $K<2$ at every other point of it as in the preceding proof. On each side of the tip, before leaving this subarc, suppose some point fails either angular test even without specifying the sign of $Q$. The rest of the curve is unrestricted. Then one compact connected family of centered rhombi meets both strict diagonal inequalities at positive separation.

To see this, take the full labeled $G$ zero set without the sign restriction. For small $l$ there are no selected face hits between the tip window and either chosen point, including small neighborhoods of the latter, by the graph and diameter exclusions in the preceding proof. No component can connect the tip windows to other face hits. After cutting at a supporting point, a connection in either direction would sweep the obstructing point with both projections, by the preceding interval argument. A clopen isolator for the pivot windows thus exists even in the presence of squares. In it the boundary counts with $H>0$ differ by $-1$. The planar degree of $(G,H)$ there is nonzero by §2 of the preceding proof. Continuation in $t$ gives one compact connected set meeting $1-\eta$ and $1+\eta$ for some $0<\eta<1/2$, with all six distances at least $m_l/2$. This applies, for example, with one point on each side from which some ray misses the rest of the curve. It makes no assumption on winding counts outside those two points.

## 5. A 225° phase test or two completions from the same incoming arc

Continue to suppose there is no square. Let $E$ be the last supporting point before the pivot in positive order. It exists since the supporting points form a closed set and the pivot is interior to the convex hull. Put $W=\Gamma[E,P]$, the closed incoming subarc. Along the punctured parameter interval starting after $P$ use a continuous real lift of $T$, zero on the outgoing arm.

**Dichotomy.** Either there are points $X,Y$ in that order on the punctured curve satisfying
$$
 Y\in\Gamma(E,P),\qquad T(Y)-T(X)=225^\circ,\qquad
 |Y|/|X|\in\{\sqrt2,1/\sqrt2\},
$$
or every $C\in\Gamma\setminus W$ has **two distinct** representations
$$
 C=(1-i)A+iB,\quad A,B\in W,
$$
one with $Q=C+B-A$ inside and the other with $Q$ outside. In particular
$$
 \Gamma\subset (1-i)W+iW,\qquad
 \max_{\Gamma}|z|\le(1+\sqrt2)\max_W|z| .
$$
Here the sum is the set of pointwise sums of one element from each set. For a complementary $C$ each triangle has side at least $\operatorname{dist}(C,W)>0$. Each such $C$ must see two distinct ordered pairs in $W$ at a $45^\circ$ angle and distance ratio $\sqrt2$.

**Proof.** In the selected set from §4 restrict to the cyclic order $P,C,A,B$, with $E<A<B<P$ on the incoming interval. This puts the pivot strictly on the forward arc $B$ to $C$. The support test forbids either $A$ or $B$ at $E$. Collisions among the triangle vertices are impossible on a fixed slab. The only other ways out of this chamber are $B=P$ or $C=P$, since $A$ cannot reach the pivot before $B$ without a collision.

* At $B=P$ the arc from $C$ to $A$ avoids the pivot and its argument about the pivot changes by $405^\circ$. The radius ratio $|A|/|C|=1/\sqrt2$ contributes $-180^\circ$ to the phase. Take $(X,Y)=(C,A)$.
* At $C=P$ the argument change from $A$ to $B$ is $45^\circ$ and $|B|/|A|=\sqrt2$ adds $180^\circ$. Take $(X,Y)=(A,B)$.

Thus in the absence of the prescribed pair this chamber is clopen. At $h=l$ the short arc contains $P$ so all chamber contacts lie near the pivot. The interval calculation in §1 also records the arm of each mark. With $A,B$ incoming and $C$ outgoing the lower sums are $-1$ for the inside partner and $+1$ for the outside partner. At $h=1-l$ the local contacts correspond to $HI$ on the short row. Both such local hits with this vector have $B$ outgoing. Neither is in the chamber.

For each sign the nonzero lower count and clopen conservation therefore force a component joining the two gap faces, by the argument in §4. The upper contacts collapse along a subsequence to a point of $W$ distinct from $P$, since the pivot window is excluded. On this component $C$ avoids $P$. Its real parameter begins near the outgoing side of $P$ and ends near the collapse point on $W$. Consequently each fixed $C$ in the open complementary arc occurs on this component for all sufficiently large subsequence indices. Pick an actual occurrence for each sign. These are distinct by square exclusion, and all use $A,B\in W$. The displayed containment on $W$ itself follows algebraically by taking the same point for both parameters, without claiming a triangle there.

**Link to the distant sector.** Apply this statement at a point of radius greater than $1.5$ in the original sector. Absent the $225^\circ$ pair, if that point lies off $W$, both signs must be realized from the same incoming arc. Also $\max_W|z|\ge 1.65/(1+\sqrt2)$ by §6. These requirements depend on the geometry of the joining arc between the two sites. Merely adding remote opposite counts does not establish them.

### A criterion for a connected crossing without a regularity assumption

The proof separates the two partner signs. For a fixed sign, an exit at the pivot requires an actual triangle of that sign. At the first type of exit above its partner is $Q=-iY$. At the second it is $Q=iX$. Thus for each sign separately there must be either such an exit with that sign or representations of that sign for **every** complementary $C$. Here the first type uses the smaller radius ratio and the second the larger.

There is also a robust sufficient test for a connected crossing, without assuming square exclusion. Choose a proposed sign $\sigma$ and one point $C_0$ on the open complementary arc from $P$ to $E$. Suppose

* every ordered pair in the phase test has the corresponding $-iY$ or $iX$ strictly on the side opposite to $\sigma$, and
* for every $A,B\in W$ representing $C_0$ as above, the point $C_0+B-A$ is strictly on the side opposite to $\sigma$.

An empty set of pairs or representations passes the respective test. Then there is a compact connected crossing of both diagonal inequalities at positive separation. In particular this holds in the absence of the phase pair if some complementary point sees $W$ in an angular interval narrower than $45^\circ$.

**Proof.** Retain all selected $G$ zeros without a sign restriction inside the chamber, stopping the third mark at $C_0$, so $P<C<C_0$ in the punctured order. At its lateral boundary the only possible exits are $B=P$, $C=P$ or $C=C_0$. Each has strictly opposite partner sign by the two hypotheses. At the lower face all the pivot counts of this chamber persist for small $l$. At the upper face there are no contacts in it. Indeed with period-one parameters starting at $P$, one has $c<c_0<e<b$ where $e$ denotes the parameter of $E$. Thus $1-h=b-c>e-c_0$.

The signed face difference for the designated side is therefore nonzero. To apply the planar degree argument, isolate the selected labeled sheet near the closed chamber and truncate its sides just inside the chamber in the strict opposite-sign neighborhoods. Compactness on the fixed slab permits this truncation, since no selected zero with the designated weak sign meets those sides. Equivalently take a relative neighborhood of the compact selected $G=0$, $\sigma H\ge0$ part in the chamber with no other such zeros in its closure. On its lateral boundary any $G$ zero has $\sigma H<0$. The oriented boundary calculation for $(G,\sigma H)$ is exactly that of §2 of the preceding proof. The nonzero degree continues over a small ratio interval and yields the connected crossing with the same six distance bounds as in §4.

## 6. A second forced excursion through radius 1.65

Use the hypotheses and notation of §1, including the positive pitch and terminal radius one. Along the join take the continuous **real** lift of the untwisted phase starting at zero. The following table gives radii and phase limits in degrees.

| Radius | Lower | Upper |
|---:|---:|---:|
| 1.00 | 0 | 0 |
| 1.09 | −7 | 3 |
| 1.18 | −13 | 3 |
| 1.26 | −18 | 3 |
| 1.37 | −22 | 12 |
| 1.49 | −25 | 19 |
| 1.62 | −27 | 26 |
| 1.65 | −29 | 32 |

**Claim.** Either the curve has a compact connected family of inscribed rhombi of side greater than $d/5$, meeting both sides of diagonal equality and containing a square, or every radius in the table is attained and the phase remains strictly between its bounds up to and including its **first** attainment, except at the initial row where the phase starts at zero. The result applies to a join that reverses radial direction arbitrarily often. The reflected statement for negative pitch starts at the opposite endpoint. In particular a square-free join must attain radius $1.65$ in a phase sector disjoint from the sector in §1. At that first attainment its continuous physical angle has a net clockwise change of more than $228^\circ$, since $(33/20)^{18}>2^{13}$ and hence $360\log_2(1.65)-32>228$.

**Triangle branches.** Put $B=e^{i\theta}$, with $\theta$ measured in degrees in the table, and write
$$
 A=e^{-a+i(\alpha+ka)},\qquad C=A-i(B-A),\qquad Q=B-i(B-A).
$$
These are clockwise rotations. Use $\alpha=0$ for a lower bound and $\alpha=\delta$ for an upper bound. Solve $T(C)=0$ on each of the two branches in the [integer interval test](../tests/test_spiral_passage.py). For each branch the tube has half-width $0.0025$, with center the polynomial whose ascending coefficients are the list `coeff` in clockwise branch routine `check` divided by $10^{11}$. The test verifies strict opposing face signs, positive real part after untwisting and a nonzero derivative of fixed sign by the formula
$$
 \frac{dT(C)}{da}=-(1+k^2)\frac{\Im((1+i)A\overline C)}{|C|^2}.
$$
There is a unique continuous choice in this tube, and the argument also applies jointly for rotations $e^{-i\phi}$ near $\phi=\pi/2$ by compactness. For consecutive rows $(R,L,U)$ and $(R',L',U')$, use the lower branch on $[L,U]$ and the upper branch there only when $R'>1.26$. On the root set the test proves
$$
 |A|<1/2,\quad |C|<0.7,\quad |B-A|>0.6,\quad
 \max(R'/R,R'|C|)<|Q|<1.14.
$$
On the lower branch $L'<T(Q)<40^\circ$, with $T(Q)<0$ at $\theta=0$. On the upper branch $-40^\circ<T(Q)<U'$, with $T(Q)>0$ at $\theta=0$. These representatives are continuous. The adaptive test starts with closed cells of length $1/16$ degree. It checks all applicable row transitions for each cell, discards subboxes only by a strict nonzero imaginary part of untwisted $C$, and otherwise proves the strict inequalities or subdivides.

**Proof by induction.** Assume the claim about the first passage through $R$. For the first transition the input path ends immediately at $1$. Run the $B$ mark first along the outgoing arm from radius $0.8d$ to $1$, then along the join through its first radius $R$. At each point write the mark as $D_r B$ with $\theta$ the lifted phase, zero on the arm. The predictions are $W=D_r Q$. Stop the path at the first $r|C|=1$ or at its end. This ensures that $D_r A,D_r C$ stay on the exact arms since $r\le1.62$. The predictions start at radius below $0.95d$, and finish at radius greater than $R'$ by the two strict lower bounds for $|Q|$. Stop a little earlier if needed to keep $r|C|<1$ uniformly while retaining the terminal inequality. Thus all these strict inequalities persist when the rotation angle varies slightly.

Suppose the join reaches the lower bound $L'$ before or at its first radius $R'$ (or anywhere if that radius is never reached). Use the lower branch. Take the path $P$ from radius $0.95d$ on the outgoing arm to $1$ and then along the join up to such a phase hit. Parametrize $W(u),P(s)$ on unit intervals. Compare their lifted polar coordinates by the map
$$
 F(u,s)=(|W(u)|-|P(s)|,\ T(W(u))-T(P(s))).
$$
Its first component is strictly negative and positive on $u=0$ and $u=1$, respectively. At $s=0$, whenever the radii coincide, the $B$ mark must still be on the arm since $|Q|>1$ and the join has radius at least $d$. Thus the second component is strictly negative there by the sign at $\theta=0$. At $s=1$ the second component is strictly positive everywhere by $T(Q)>L'$. For an upper bound hit with $R'>1.26$ use the upper branch, reversing both signs of the second component.

The planar degree is nonzero. Homotope the second component linearly to $2s-1$ or its negative, then the first component to $2u-1$. The preceding signs prevent all boundary zeros. The degree remains nonzero for all nearby opening angles. The compact continuation argument of §2 of the preceding proof applied to this rectangle and the opening angle yields a compact connected set of zeros meeting both angle ends. Each zero gives $P=W$ and four contacts $D_r A,D_r B,D_r Q,D_r C$ with side above $0.6\cdot0.8d>d/5$ and diagonals $2\sin(\phi/2)$ and $2\cos(\phi/2)$ times the side. If the $B$ mark lies on the arm then $P$ must be on the join since the predicted phase at zero differs from zero. In all cases the rhombi use the join and have positive separation.

For the first three upper bounds use the second fixed ray of §6 of the preceding proof. The extra interval check gives $|Q|>1.26$. If the lifted phase ever reaches $3^\circ$ during the relevant passage, the phase difference from this ray has opposite strict signs at the start and the hit. As in that proof, the strict inequalities persist for nearby angles and the connected crossing follows by the scalar degree argument, with side greater than $d/5$.

Consequently, absent such a connected family, neither bound can be reached during this passage. If $R'$ were never attained, the entire join would stay between the new bounds, impossible at its final phase $216^\circ$ modulo $360^\circ$. This closes the induction.

**Limitation.** The argument stops when the predicted $C$ reaches the terminal radius of its exact arm. To propagate the result indefinitely one would need to allow that mark to travel on the join without losing the degree and the quantitative bounds. Both forced excursions by themselves are compatible with continuing the exact arms out past $1.65$ and closing them by a circular arc. That example does have squares. The proof has not shown incompatibility with the small-gap winding requirement.

## 7. Verification and next question

The [Lean module](../SquarePeg/SpiralCancellation.lean) verifies the abstract connected transport from a conserved clopen count, the common interval for two projections, the turn arithmetic, the length ratio, a passage scale implication and finite checks on the encoded crossing lists. The passage and winding certificates are Python integer interval calculations. The topological degree constructions, interpretation of the intervals and Jordan geometry are paper proofs. Neither the conjecture nor the full geometric argument has been formalized here.

Two independent calculations found compensating germs. A separate reviewer checked the first-passage proof and certificate, another checked the two-disk construction, and a third reviewed transport and proposed the pivot-exit analysis. The lead integrated these results, proved the two-sign representation and connected crossing criteria, and prepared the Lean checks. The last extensions have not had external peer review. This was a four-agent review, with no full ten-role review.

**Next target.** For each partner sign, the pivot-exit alternative fixes the predicted fourth point to a quarter-turn of a specified mark. Otherwise the same sign has to occur above every complementary point using the single incoming arc. Test these alternatives at the outermost points reached in the two phase sectors. A failure of both alternatives for one sign, with strict margins as in §5, would force a connected crossing. No proof yet excludes both for an unrestricted join.
