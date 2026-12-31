# Interior excursions and the two signed Jordan rows

December 29–30, 2026

Keep one common positively supported seed of the [216° family](side-passage.md). Positive support means positive degree on the relevant clopen neighborhoods. It does not specify an isolated root. Use the [two projections](double-projection.md), the [surviving order](diagonal-fibers.md) and the [negative extension behind C](fold-transport.md). No replacement component is selected at a second singularity.

Let $Z=0$ be the shrinking end. On a compact lifted crossing put
$$
 m=\max |C|,\quad M=\max\{|A|,|C|,|S|,|P|\},\quad N=\max |Q|.
$$
These maxima can occur at different configurations. We have $m<M<N$. Here is what follows at a limiting 45° gap on the clipped pieces constructed below. Put $\varepsilon=(N-M)/M$.

* If $M-m>\sqrt\varepsilon M$, one connected family of predictions sweeps 60° about a farthest observer $R$, with $0<|Q-R|/s<2\sqrt\varepsilon$ throughout.
* Otherwise a point $C_*$ of radius $m$ is followed by a retreat to radius $o(m)$ and a whole outgoing boundary arc within $4(N-m)\le4(\sqrt\varepsilon+\varepsilon)M$ of $C_*$. Its directions from $C_*$ cover 30°. One connected set of joint configurations puts each point of this arc strictly between a middle mark and a prediction.

The second bound permits a collapsing side at $C_*$. Neither alternative yet gives an unconditional exclusion. The geometric deductions are on paper. The links below identify the Lean proofs.

## 1. A sector based at a fixed observer

Use the trapped compact connected crossings and supporting cut of [the fold argument](fold-transport.md). In order $B<X<C<A$ we have $Q=C+i(A-C)$ interior and $s=|A-C|=|Q-C|>0$. Write in degrees
$$
 V_R=\Theta_R(C)-\Theta_R(Q),\quad U_R=\Theta_R(B)-\Theta_R(Q),\quad
 G_R=\Theta_C(R)-\Theta_C(Q).
$$
Take the covering lifts before clipping, retaining
$$
 P=C-u(Q-C),\quad u>0,\quad V_P=360,\qquad
 S=C+v(C-A),\quad v>0,\quad G_S=90,\quad V_S>180.
$$
At $S$ the residue of $V_S$ is $-\arctan(1/v)$, so $V_S>270$. At $A$ we have $V_A=405$, $U_A=315$, $G_A=270$.

Assume at the low configuration that $|Q|<M$ and $V_R<90$ for boundary observers of radius $M$. This holds on sufficiently late crossings to a fixed top and on the pieces of §3. Strict betweenness of $C$ in $AS$ gives $|C|<M$ everywhere, hence $m<M$ by compactness. A maximizing observer $R$ is never $C$ and is $A,S$ or $P$ somewhere. Its continuous $V_R$ passes through 180, so at another configuration $R\in(C',Q')$. Thus $M<N$ by strict convexity.

Rotate to $R=M>0$. In radians the function
$$
 q=\pi+\arg(M-C)-\pi V_R/180
$$
is a continuous lift of the direction of $Q-R$. The principal argument here is strictly between $-\pi/2$ and $\pi/2$. At the maximizing configuration $q<0$. At the low configuration $q>0$, indeed $q>\pi/2$ since $\operatorname{Re} Q<M$. Apply the crossing lemma of §4 to $q-t\pi/3$, $0\le t\le1$, with the maximizing and low configurations as witnesses. On the resulting connected family covering the sector
$$
 \tfrac12 |Q-R|\le \operatorname{Re}Q-M\le N-M,\qquad s\ge |Q|-|C|\ge M-m .
$$
The exact outward ray hit satisfies $Q=R+t$ with $0<t\le N-M$ and $s\ge M-m+t$. If throughout the crossing $\operatorname{dist}(Q,\Gamma)\ge\kappa s$ with $0<\kappa\le1$, this gives $N-m\le (N-M)/\kappa$. We do not assume such uniform clearance.

At any crossing of $V_W=180$ with $|W|>m$,
$$
 |Q'-W|^2\le s'|Q'-W|\le |Q'|^2-|W|^2 .                  \tag{1}
$$
Indeed write $W=(1-t)C'+tQ'$ with $0<t<1$. Expand its squared radius, use $|C'|\le |W|$, divide by $t$ and use $|Q'-W|=(1-t)s'$.

[OutwardRay.lean](../SquarePeg/OutwardRay.lean) proves the support, phase, ray and contact inequalities from the observer data. [CapSector.lean](../SquarePeg/CapSector.lean) proves the connected sector and its bounds.

## 2. A whole interval of directions on one boundary arc

Before clipping, let the observer run from the moving $A$ to the fixed supporting cut along the positive boundary, using parameter $t\in[0,1]$. For any $0<a<b<270$, at each configuration there is a **single closed subarc** on which $V>180$ and the image of $G$ is exactly $[a,b]$.

Replace the constant angle in [§1 of the fold argument](fold-transport.md) by any continuous $u:[0,1]\to[a,b]$. The minimum of $V-180$ and $G-u(t)$ starts positive and ends negative. Its terms cannot vanish together, since $V=180$ puts the observer in $(C,Q)$ and then $G$ is a multiple of 360. At the nearest $C$ witness on the crossing all such hits have $G=0$ by the moving-sector estimate there. A connected lift of zeros over the crossing must therefore use $G=u(t)$ and $V>180$ throughout. In particular every continuous graph has a hit in any fixed configuration.

In that configuration take the compact set $\{V\ge180,\ a\le G\le b\}$. A minimal compact subset still meeting every continuous graph exists by nested compact intersection applied separately to each test. It is connected, since avoiding graphs on two disjoint closed parts could be pasted by continuous interpolation to avoid their union. Constant tests give every value in $[a,b]$. Its observer parameters form an interval. This is [ReturnBand.full_band](../SquarePeg/ReturnBand.lean), using [ForceComponent.component](../SquarePeg/ForceComponent.lean). We may choose both the configuration and the interval after clipping, by applying the theorem on the original crossing that still has its witness.

## 3. Two barriers at different radii

Now let the limiting gap be $(0,45)$ in degrees. Use the [nearest points on both arms](nearest-winding.md) with centers on fixed rays strictly inside the gap. Take an incoming nearest barrier $D^-$ of radius $p_-\to0$. Then take an outgoing nearest barrier $D^+$ so close to zero that the **entire** short arc $ZD^+$ has radius below $p_-/2$. Write $p_+=|D^+|$, and let $r$ be the maximum radius on the closed parameter interval $I_0=[D^-,D^+]$ through $Z$. Thus $r\to0$. The index of this sequence of choices is suppressed.

Take a sufficiently late trapped crossing to a fixed small top with a nearest $C$ witness, as in [§5 of the diagonal proof](diagonal-fibers.md). At the low point require $C$ strictly between the barriers, the whole short arc $ZC$ of diameter $o(p_+)$ and side $o(p_+)$. Require also $|U_R|,|V_R|<10$ there for all boundary observers with $|R|\ge p_+$. For each fixed pair of barriers these choices follow from continuity, inverse continuity and compactness away from zero.

On the covering lift through a preimage of the low point take the component of
$$
 C\in I_0,\qquad s\le\sqrt r
$$
through that preimage, in fixed length units. It reaches a face by compact clopen separation from the top. Let $\lambda$ be its maximum side. If a barrier is reached, its radius is $o(s)$ at that hit by [the nearest-center equality estimate](turning-sectors.md). Since $p_+\le p_-$, in every case including the side face $p_+=o(\lambda)$.

We claim $m\ge c\lambda$ eventually for some $c>0$. Otherwise pass to a subsequence with $m=o(\lambda)$. The $C$ projection is an interval and adjoining the short arc from low $C$ to $Z$ includes every short $ZC$ arc on the clipping, all in radius $o(\lambda)$. At the maximum side the [tiny-arc estimate](diagonal-fibers.md) gives $R=A_{\max}$ with $R/\lambda\to1$ on the outgoing arm beyond the entire $C$ projection. Because $B<C$, $U_R$ is continuous and rises from below 10 to 315. At a hit of 180, $R\in(B',Q')$ and $|R|\le m+\sqrt2 s'$. Thus $s'$ is bounded below by a positive multiple of $\lambda$. Apply the tiny-arc estimate again. We get $B'/s'\to1+i$ and $Q'/s'\to i$, contradicting the direction of $R$.

The side face would give $m\le r=o(\lambda)$, so a barrier is reached. We have $p_+=o(m)$, $N\le m+\lambda=O(m)$ and the low hypotheses of §1. In particular **the entire local arc from any $C$ on this piece to $D^+$ lies in radius $m$**. For an exit at $D^+$ use the interval projection. For an exit at $D^-$, we have $m\ge p_-$ and can adjoin the tiny low arc and $ZD^+$ to the projection.

## 4. A return with a connected family of near contacts

Choose a configuration attaining $|C_*|=m$. Let $n=C_*/m$. The directions having dot product at least $1/4$ with $n$ occupy $2\arccos(1/4)>150$ degrees, since $\cos75^\circ=(\sqrt6-\sqrt2)/4>1/4$. Their intersection with the open fan $0<G<270$ has at most two components of total length greater than 60°. Choose a closed 30° interval in one component.

By §2 we have a connected boundary arc $J$ after $A_*$ with $V_W>180$ at this configuration and this precise range of $G$. Every $W\in J$ satisfies
$$
 |W|\ge m+\tfrac14|W-C_*|>m .
$$
Hence it stays off the $C$ projection. Its low $V_W$ is below 10. Interpolation on the clipped crossing puts $W$ in some $(C',Q')$, hence $|W|<N$ by (1). We obtain on the entire arc
$$
 |W-C_*|<4(N-m).
$$
All these marks are local since $N=O(m)$. By §3 they occur after $D^+$, because they follow $C_*$ and have radius greater than $m$. Consequently
$$
 \operatorname{diam}\Gamma[C_*,W]\ge m-p_+ .
$$
If the diameter is bounded by $K|W-C_*|$ for these pairs, then $m-p_+\le 4K(N-m)$. Even without a uniform $K$, let $\sigma(m)$ be the minimum chord length between endpoints of radius at least $m$ in the closed local parameter interval, with an intervening point of radius at most $m/2$. For these scales the set of ordered triples is nonempty and compact, and injectivity gives $\sigma(m)>0$. We obtain $N-m\ge\sigma(m)/4$. Together with uniform relative clearance $\kappa$ as in §1 this would give $N-M\ge\kappa\sigma(m)/4$. There is no proof that $\sigma(m)/m$ stays away from zero.

**Crossing lemma.** Suppose $f$ is continuous on $K\times[0,1]$ for compact connected metric $K$, with $f(a,t)<0<f(b,t)$ for all $t$. A compact connected subset of the zero set projects onto the entire interval. To see this put $L(t)=3t-1$ and clamp $L$ to $[0,1]$, writing the result as $p(t)$. For any continuous test $u:K\times[0,1]\to[0,1]$, the equation $L(t)=u(k,t)$ has a connected zero lift covering $K$ by the strict endpoint signs and [the scalar lift theorem](../SquarePeg/DiagonalFibers.lean). On that lift $f(k,p(t))$ changes sign. The compact zero set of this last function therefore admits every test. Apply the minimal compact subset argument of §2 and take the image by $(k,t)\mapsto(k,p(t))$. Constant tests give every parameter. No path in $K$ is needed.

Parametrize $J$ by $W(t)$. Apply the lemma to $V_{W(t)}(k)-180$ on the clipped lift, with the low configuration and the maximizing $C_*$ configuration. This gives a **single connected set** covering all $W$ in $J$ with $W\in(C(k),Q(k))$. The projection to configurations lies in our original family. Throughout it
$$
 |Q(k)-C_*|\le \sqrt{N^2-m^2}+4(N-m)
$$
by (1). This is $o(m)$ when $N/m\to1$. It does not imply a small error relative to the side at that configuration.

[ReturnBand.lean](../SquarePeg/ReturnBand.lean) proves the moving-level and interval lemmas, the scalar width and detour bounds, and the crossing lemma across observers. The placement of the barriers, angular fan and Jordan order are paper arguments.

## 5. When the relative gain above C tends to zero

Here is a sharper paper consequence of $N/m\to1$. Rotate separately at each scale so $C_*=m>0$. Normalize $\Theta_{C_*}(D^+)$ near 180 and put $\psi=\Theta_{C_*}(Q_*)$. Consider any outward observer $W$ furnished by §2, including the two tangent directions, and write $\theta=\arg(W-C_*)\in[-90,90]$. Then
$$
 \Theta_{C_*}(W)=\theta,\qquad -270\le\psi\le0                  \tag{2}
$$
for all sufficiently late pieces.

Indeed $|W|>m$ as before, so $|W-C_*|\le\sqrt{N^2-m^2}=o(m)$ and $C_*<D^+<W$. At the nearest $D^+$ the earlier $C_*$ and later $W$ differ in lifted angle by $360+o(1)$. To see this, their directions differ by $o(1)$ modulo 360, while the [earlier and later bounds](diagonal-fibers.md) with a fixed small margin put the difference strictly between 0 and 720 with fixed margins. At $W$ the arc from $C_*$ to $D^+$ lies in the inward half-plane by §3, so $\Theta_W(D^+)-\Theta_W(C_*)=-\theta+o(1)$. The ordered triple identity gives
$$
 \Theta_{C_*}(W)-\Theta_{C_*}(D^+)
 +\Theta_{D^+}(C_*)-\Theta_{D^+}(W)
 +\Theta_W(D^+)-\Theta_W(C_*)=180 .
$$
This gives the first equality of (2) by its exact residue. The estimates are uniform over these outward observers. Every outward direction represented in the real interval $(\psi,\psi+270)$ must therefore occur on the principal sheet. The interval cannot lie entirely in the inward half-circle. To avoid the adjacent outward intervals $[-450,-270]$ and $[270,450]$ it must have the bounds in (2).

In particular this fan contains either $(-90,0)$ or $(0,90)$. Choose a closed 60° interval in that quadrant with cosine at least $1/3$ throughout, possible since $\cos60^\circ>1/3$. Section 2 gives one returning arc of this width with $|W-C_*|\le3(N-m)$ **even if the side at the maximum collapses**.

If $s_*\ge c m$ for some fixed $c>0$, use $|Q_*|,|A_*|\le N$ and $|A_*-C_*|=|Q_*-C_*|=s_*$. Expanding the squares shows that the cosines of $\psi$ and $\psi+270$ are both at most $-c/2+o(1)$. Thus $-180<\psi<-90$ with fixed margins. The full closed outward semicircle now lies in the open fan. Take its single returning arc from §2.

On either arc one can put the predictions **beyond** the observers from the fixed $C_*$. Use §4 with
$$
 f(k,t)=\Theta_{W(t)}(C_*)-\Theta_{W(t)}(Q(k))-180 .
$$
It is positive at the maximizing configuration. At the low configuration the difference between the readings of $C_*$ and low $C$ has magnitude at most $90+o(1)$, since the intervening $C$ projection lies in the inward half-plane at $W$ and low $C=o(m)$. Add the low $V_W$ bound. Thus $f<0$ there. Its connected lift gives
$$
 Q(k)=C_*+\rho e^{i\theta},\qquad |W-C_*|<\rho\le\sqrt{N^2-m^2},
$$
where the exponential here denotes the unit vector at the indicated degree angle.

For the full semicircle, the determinant of $(W-C_*,W-C(k))$ is weakly positive at the lower tangent and weakly negative at the upper one. At an intervening zero the four points occur on one line in order $C(k),C_*,W,Q(k)$, allowing equality of the first two. This follows from $\operatorname{Re} C(k)\le m$, with equality only at $C_*$. At this hit $V_W(k)=180$ because the arc between the two middle-mark positions stays in the inward half-plane at $W$. An extra boundary point on this segment is compatible with interior $Q(k)$. This incidence alone does not force a square.

## 6. From a Jordan curve to the marked row comparison

This concerns a model collar of [the degree argument](double-projection.md). We do not assume such a model at the unknown singularity of §§1–5.

1. [JordanChart.chart_on_range](../SquarePeg/JordanChart.lean) supplies a positively calibrated periodic parametrization $\gamma$ of the image of any embedded circle. [JordanRows.lean](../SquarePeg/JordanRows.lean) takes $c$ increasing from $l$ to $r$ with independent gaps $h_D,h_S$ decreasing from high to low in $(0,1)$. Put $C=\gamma(c)$, $B=\gamma(c-h_D)$ in the diagonal view, $A=\gamma(c+h_S)$ in the side view. Use the actual inside-positive winding residual at $T_C(B)$ or $T_C^{-1}(A)$ where $T_C(B)=((1-i)B+(1+i)C)/2$. At $c=l$ close each section by its actual complementary arc. The two winding readings follow from the chart, periodicity and the direct similarity.
2. Use the union of the physical keys $(B,c)$ of both zero sets, recovering $B$ in the side view. The calibrated chart gives the forward gap $g=\chi(B,C)-\chi(C,B)+1/2$. In both views take $X=\gamma(c-(1-t)g)$, $Q=B+C-A$ and the residual $\det(Q-A,X-A)$. The integer label is the signed degree of a clopen part of that marked fiber. The theorem **jordan_marked_compare** gives equality of both increasing low rows. It uses endpoint avoidance and clearance of the selection. There must be no selected hits on the high and right walls or the left low corner, with strict inclusion of the opposite parameter in the other section at each selected left hit. Folded and nonisolated intersections are allowed.
3. [PhysicalSideIndex.lean](../SquarePeg/PhysicalSideIndex.lean) defines the scalar side index on an inner rectangle. Write $f$ for its diagonal residual and $g$ here for side minus cutoff. Keep labels on $f=0,\ g\ge0$. At the bottom $g<0$ on residual zeros. The vertical walls and joint zeros at the top have zero label. On the top edge extend by zero below the cutoff and read the signed scalar index in increasing $c$. The difference between two labels agreeing at $g=0$ extends continuously by zero across that level. Its boundary index vanishes by a scalar potential on the rectangle. Thus the index depends only on the physical joint zeros, is additive and vanishes for empty support. Agreement of clopen marked parts is needed only over that slice.
4. [SideBridge.lean](../SquarePeg/SideBridge.lean) compares these indices using matching marked zeros on a common edge. [JordanSide.lean](../SquarePeg/JordanSide.lean) constructs that edge and the whole inner rectangle from $\gamma$. Its gap increases from zero to the low diagonal gap. Here $g=|T_C(B)-C|-d$ for physical cutoff $d>0$. The bottom side vanishes. Injectivity and compactness give a positive minimum side along the common edge, so $d$ may be chosen below it. A single predicate on $(B,c,t)$ selects both parts. Theorem **physical_compare** proves the inner scalar index equals **both** row indices. It requires clopen selections, uncharged boundaries as specified there and outer clearance. Matching residuals, signs and fiber masses on the common edge are proved in Lean.

## 7. The same supported component at all three sections

[JordanCarrier.lean](../SquarePeg/JordanCarrier.lean) localizes §6. Let $Y$ be the prescribed configuration space. In the canonical version take a subspace of triples $(B,c,t)$ containing the selected inner and outer roots. The same triple is used at both sections. On selected roots the coordinate map is the identity. Its default value on unselected roots never contributes, and each selection is clopen in its root space. One can also use a common continuous map to a larger carrier, in which case the conclusion concerns components in that target.

For each clopen $V$ of $Y$, intersect the physical predicate with membership in $V$. Clearance and endpoint avoidance persist. This gives a finitely additive integer weight $w(V)$ by additivity of the signed marked fibers and the scalar index. The comparison in §6 applies separately for **every** such $V$.

Fix $p$ positively supported for this weight in the sense of [AnglePassage.PositiveAt](../SquarePeg/AnglePassage.lean). Each neighborhood of its component contains a positive clopen piece. The selected physical slice and both selected gap rows have closed images by compactness. A clopen part avoiding the physical slice has weight zero by locality at joint zeros. One avoiding either row has weight zero because every signed jump on that row vanishes. Thus **Data.same_component** gives all three intersections with the very same connected component of $p$. The three witnesses can differ. This argument does not require a clopen component or isolation of an individual root.

**Local comparison with the original weight.** Use the original truncation as target, or prove a homeomorphism to it. A larger ambient space could join components and deleting parts of the original one could split it. A single positive total need not locate the prescribed component. The theorem **local_cluster** gives a sufficient comparison. Suppose the original clopen weight equals the sum of finitely many such collar weights on every clopen part of an open neighborhood of the entire prescribed component. If none of the summands has positive support at $p$, take one neighborhood witnessing failure for each and intersect all of them with that open neighborhood. On any clopen part there the sum is nonpositive, contradicting original positive support. Thus at least one summand works at the **same** $p$, and the preceding theorem applies to its three sections. No hypothesis specifies which summand.

Remaining Lean tasks include obtaining the cleared windows and clopen predicate from the specific transported component, identifying the scalar side index with the joint degree for the original residual, side and mark equations, and carrying the result through the probe cutoffs. The positively supported seed and observer hypotheses of the geometric application are still inputs. No construction here gives a starting family for every Jordan curve.

## Review and next test

The lead constructed the Jordan rows, physical collar, asymmetric clipping and connected lifts. Euclid developed the scalar index and its locality, reviewed the use of the target space and suggested the finite sum comparison. Erdős developed and implemented the outward-ray estimates and checked the near-contact alternative. Gauss checked the unequal barriers and supplied the reciprocal readings and semicircle argument. The lead checked the signs and the collapsed-side case. These four assignments combined the ten roles. No separate Ramanujan pass or independent full proof audit ran.

Strict gain cannot be iterated as a fixed factor. A collapsed side can make the error near a fixed observer large compared with that side. The next test is to use disjointness of the **entire** prediction image from the boundary together with the radially ordered connected sets in §5. They may still be nested with positive, scale-dependent separation. The unrestricted conjecture remains open.
