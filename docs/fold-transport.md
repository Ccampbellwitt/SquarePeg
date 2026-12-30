# How far the predicted corner must travel

December 29, 2026

## Conclusions

Keep the common positively supported seed of the [216° construction](side-passage.md). We use the [two projections](double-projection.md) and the [surviving order](diagonal-fibers.md). Each auxiliary connected lift below maps onto the whole crossing with which it starts. There is no transfer to a component of opposite degree.

* On a shrinking return with a positive gap, the observer equation $V_P=360^\circ$ forces a collinear mark on the extension of $CQ$. **The branch beyond $Q$ cannot carry a connected lift through the crossing.** A lift on the extension behind $C$ is forced. An isolated hit beyond $Q$ is still possible.
* On a crossing to a fixed small top, the interior prediction $Q$ must at some configuration reach strictly farther from the singular point than **every** $A,C,P$ and a further mark $S$ on the extension of $AC$, taken over the entire lifted crossing.
* At a 45° limiting gap, deep excursions must occur in the actual $C$ projection. The prediction must go farther still, even on a suitably clipped crossing. This leaves the case of an interior excursion beyond the fold open.
* The two local gap degrees agree under the common-section hypotheses in §§4–5. The Lean proof constructs the subdivisions and compares the signed row indices. The application to Jordan collars and the original joint degree on a physical side slice are separate steps.

## 1. A boundary point on the opposite ray

Work on a trapped compact connected crossing $K$ in local order $B<X<C<A$ with a positive limiting gap $(0,L)$, $L\le45$ in degrees. As usual $C-A=i(B-A)$, $Q=B+C-A$ is interior and $s=|A-C|>0$. Write $Z=0$ for the limiting point. For each triangle let $R$ traverse the positive arc from $A$ to the fixed supporting cut, with parameter in $[0,1]$. The cut is remote, $C$ is off this arc and $Q$ is off the entire boundary. Use the [continuous disk readings](angle-observer.md)
$$
 V_R=\Theta_R(C)-\Theta_R(Q),\qquad
 G_R=\Theta_C(R)-\Theta_C(Q).
$$
At $A$ these are $405,270$. At the cut $V_R<180$ on all sufficiently small crossings, by uniform continuity with $C,Q$ near zero.

Fix a crossing that contains a sufficiently late nearest $C$ witness as in [§§3 and 5 of the diagonal argument](diagonal-fibers.md). These crossings exist by the sweep there. At this witness, every $R$ with $V_R=180$ lies in $(C,Q)$ and is therefore local. Its parameter is later than $C$. With the moving-sector margin $e$ small, the earlier $B$ and later $A$ give
$$
 L-e-45<\Theta_C(A)<e,\qquad \Theta_C(Q)=\Theta_C(A)-270.
$$
The later bound on $R$ gives $L-90-2e<G_R<315-L+2e$. Collinearity forces $G_R=0$. The bound is needed only for the hits inside the segment. The arc to the cut need not stay local.

For **any** $0<\tau<270$ use the scalar function
$$
 H(R)=\min(V_R-180,G_R-\tau).
$$
Its initial sign is positive and its final sign negative over the entire base. The [connected lift](../SquarePeg/DiagonalFibers.lean) produces a compact connected subset of its zeros over all of $K$. The two terms cannot vanish simultaneously, since $V_R=180$ implies $G_R\equiv0\bmod360$. Over the witness the first term cannot vanish at a zero of the minimum. By connectedness the whole lift satisfies
$$
 G_R=\tau,\qquad V_R>180.
$$
This argument works again on any such covering lift, since the witness still has a preimage. It needs no continuous root selection.

Take $\tau=90$. As $Q-C=i(A-C)$ this supplies
$$
 S=C+v(C-A),\qquad v>0,\qquad V_S>180.
$$
In particular $C$ lies strictly between $A$ and $S$ at **every** configuration. This prevents an observer at a strictly convex maximum from colliding with $C$ anywhere else on the crossing. The minimum test at $\tau=180$ independently forces a negative extension $P=C-u(Q-C)$ with $u>0$ and $V_P>180$. For an exact $360$ reading use the next argument.

## 2. A strict bound using the entire crossing

First lift $V_R-360$ from $A$ to the supporting cut, using the same endpoint signs. On any connected lift covering $K$, write the mark as $P=C+\mu(Q-C)$. Its reading forces $\mu<0$ or $\mu>1$, since the two vectors from $P$ have the same direction. The sign choice persists by continuity. Lift again for $S$ as in §1, retaining $P$.

Let $F$ be continuous and strictly below the larger endpoint value in the interior of every nontrivial segment. For example, $F(z)=|z|^2$ has this property. Let $M$ be its maximum over the union of the four projections $A,C,S,P$. Assume that for observers in this union with $F$ above a threshold $b<M$, the low configuration has $V_R<180$ whenever $R$ is off the $C$ projection. For squared radius on a crossing to a fixed top $t>0$, one can take $b=(t/4)^2$. Indeed $|A-C|=t$ at the top gives radius at least $t/2$ for one mark, and $C,Q\to0$ at the low point gives the uniform bound away from zero. The low point is chosen before taking the lifts.

Fix a maximizing observer $R$. It cannot be $C$ anywhere, by the segment $AS$. Thus $V_R$ is continuous on the whole connected lift. It exceeds 180 where $R$ is $A,S$ or $P$. Somewhere else it equals 180, putting the **same** $R$ strictly between $C'$ and $Q'$. It follows that
$$
 M=F(R)<\max(F(C'),F(Q')),\qquad F(C')\le M,
 \qquad\text{so}\quad F(Q')>M.
$$
For $\mu>1$ this is impossible since $Q'$ is strictly between $C'$ and $P'$. Consequently every covering lift of the 360 level uses $\mu<0$ under these hypotheses. All extrema are taken on a compact positive-side truncation. This proof imposes no bound on the amount of radial backtracking. For $\mu<0$ the segment order is reversed, and the last contradiction is unavailable.

## 3. The fold is visited by the middle mark

At $L=45$ one can choose the two nearest barriers with radii comparable to one scale $p_j\to0$ without a bounded-turning requirement. Indeed, take a nearest $C$ sequence by the sweep and the [equality estimate](turning-sectors.md). In coordinates with gap $(0,45)$ the opposite chord hit gives $C=o(s)$, $A/s\to1$ and $B/s\to1+i$. To check the assignment, the rays from $C$ to $A,B$ differ by positive 45 in this order. The chord straddles a strictly interior ray and the limiting directions outside the gap force the two edges. The endpoints need not be on different arms.

For clarity about the arm issue, use the following selection rule. If a test point near an edge is on the wrong arm, the circular arc of that radius from a fixed interior ray toward the test point meets the assigned arm first. This follows by [closing that arm to a return ray](nearest-winding.md) deeper in the gap, on the side of the other arm. The circular approach avoids the return ray and outer circle, starts on the free side and ends on the other side. The first hit therefore has the same radius and approaches the same edge. Apply the nearest-disk construction to the two assigned test marks. It gives opposite barriers of radii asymptotic to $p_j,\sqrt2p_j$, where $p_j$ is the witness side. Whenever either barrier is attained as $C$ on shrinking crossings, $p_j/s\to0$ by the equality estimate.

Let $K_j$ be the parameter interval between the two barriers. Use the [clipping argument](diagonal-fibers.md) at $C\in K_j$, $s\le\sqrt{p_j}$ in fixed units. Choose the low point sufficiently late that its short $ZC$ arc has diameter $o(p_j)$ and $|U_R|,|V_R|<90$ there for all boundary observers of radius at least $p_j$, with $U_R=\Theta_R(B)-\Theta_R(Q)$. Let $\lambda_j$ be the **maximum** side on the clipped connected piece. It reaches a face, hence $p_j=o(\lambda_j)$.

Write $m_j$ for the maximum radius actually reached by its $C$ projection. Then $m_j\ge c\lambda_j$ eventually for some $c>0$. Otherwise along a subsequence the union of that interval projection with the low $ZC$ arc lies in radius $o(\lambda_j)$. It contains every short $ZC$ arc on the piece. At the maximum side the [tiny-arc estimate](diagonal-fibers.md) gives $R=A_{\max}$ with $R/\lambda_j\to1$ on the outgoing arm beyond the entire $C$ projection. Since $B<C$, $U_R$ is continuous and rises from below 90 to 315. At a hit of 180 we have $R\in(B,Q)$ and $|R|\le m_j+\sqrt2s$, so $m_j+o(p_j)=o(s)$. The same estimate at this hit gives $B/s\to1+i$ and $Q/s\to i$. The whole normalized segment has imaginary part tending uniformly to one, contradicting the direction of $R$.

Choose the original trapped crossings with a nearest witness and perform the two lifts of §§1–2 **before clipping**. Clip on the lift through a preimage of the low point. Its projection suffices for the preceding proof, and the lift retains $S,P$ without requiring a new nearest witness on the clipped piece. The uniform low bound now applies with $b=p_j^2$. Thus the maximum prediction radius on the clipped lift strictly exceeds $m_j$ and both are large compared with $p_j$. Strictness need not be uniform in $j$. A bound on the maximum prediction radius by the maximum $C$ radius on such pieces would suffice for exclusion. No such bound is proved here.

## 4. Compare the two gap rows at a common C

This is an alternative to the three-variable orientation calculation of [§5 of the two projections](double-projection.md). It concerns a single lower carrier cluster, in the model collars of that proof. The singular point of §§1–3 need not have any such collar.

Use increasing local boundary parameters $b<c<a$ with $c<0$ at charged hits. The tip has parameter zero. Work in two rectangles with horizontal coordinate $c$ from $c_*<0$ to zero, using
$$
 (b,c)=(c-h,c) \quad\text{and}\quad (c,a)=(c,c+h).
$$
At fixed $h$ the horizontal direction agrees with the original increasing second parameter on each cylinder. The vertical coordinate runs from high gap $H$ down to low gap $\delta$. The low gaps can differ. The upper and right faces must have zero jump at every residual zero.

Here is the order of the collar choices. Use a smaller parameter window inside a fixed carrier collar with the cluster bounds on $|C|/s$ above and away from zero. Radii here are measured from the model tip. Choose $H$ small inside that collar. At gap $H$, the side has a positive lower bound by compactness and injectivity. Hence $|C|$ is bounded below there on the cluster. Take $c_*$ sufficiently close to zero to clear this high edge in both views. At fixed $c_*$ the side is bounded above and below by positive multiples of $|C|$. Shrink $|c_*|$ so both gaps there are below $H$, then take both low gaps below the respective positive minima there. At low gaps the charged hits lie strictly to the right of $c_*$ by convergence to the tip and strictly to the left of zero by the order. The other parts of the original low rows have zero jump for this cluster. As in [§7 of the two projections](double-projection.md), make these choices before the final lower side truncation, and at the initial tip before fixing the small starting side. This ensures that neither rectangle is cut through a selected hit by the truncation. Only the projection of the given clopen choice is used.

At the common value of $C$ put
$$
 T_C(B)=\frac{(1-i)B+(1+i)C}{2},\qquad
 T_C^{-1}(A)=A+i(A-C).
$$
Take the two positively oriented loops $D=T_C\Gamma$ and $E=\Gamma$. The first moving arc follows $b$ **increasing**, so its gap goes from high to low. The second follows $a$ **increasing**, so its gap goes from low to high. Complete each by its true positive complementary arc. The first scalar residual tests $T_C(B)$ inside $\Gamma$, and the second tests $T_C^{-1}(A)$ inside $\Gamma$, equivalently $A$ inside $T_C\Gamma$. The latter equivalence uses that $T_C$ is a direct similarity.

On either moving arc the integer jump at a zero is the signed mass of the same selected $X$ fiber. A common base keyed by $B$ is possible because $C$ is fixed and $A=T_C(B)$. Use the allowed compact base on which the marked residual is continuous and adjoin an isolated point with empty selection for uncharged data outside it. If necessary use disjoint copies of finitely many clopen base patches with their isolating tests. The key map in the Lean result is only used for evaluation at zeros. The two row jumps themselves must be continuous on their zero sets. A charged intersection cannot have the other parameter on the complementary arc, by strict containment in both sections and injectivity. Intersections in the two uncharged complements are allowed, including the common point $C$.

## 5. Signed reciprocity without counting intersections

For two paths $u,v$ write $\omega_u(q)$ for argument change in radians about $q$. Consider the box expression
$$
 B(u,v)=\omega_u(v_0)-\omega_u(v_1)+\omega_v(u_1)-\omega_v(u_0).
$$
This expression is antisymmetric and is zero on disjoint paths by the rectangle identity for $u(x)-v(y)$. The algebraic expression can use the Lean totalized change on paths through zero. No numerical value of such a change is needed as a geometric winding.

Subdivide each moving arc into finitely many pieces of constant jump on their zeros. The open neighborhoods on which a fixed jump works cover the interval by continuity on the closed zero set. Collapse the subdivision vertices between equal labels to the preceding retained vertex. A change of label can only occur off the zero set. In particular all nonzero pieces have clear endpoints since the section endpoints have zero jump at hits. Append the true complementary arc with label zero. Only its auxiliary path in the rectangle is constant.

Write $u_i,v_k$ for the resulting cyclic chains and $m_i,n_k$ for the labels. Telescoping around the second chain gives
$$
 \sum_k B(u_i,v_k)=\omega_E(u_i(1))-\omega_E(u_i(0)).
$$
At any meeting $m_i=n_k$. All other boxes vanish. Thus the weighted sum $\sum_{i,k}m_i B(u_i,v_k)$ equals the negative of the sum with the chains exchanged. On each charged piece the Jordan winding at a clear endpoint is $2\pi$ inside and zero outside. The difference multiplied by the label is $2\pi$ times the scalar degree, even when its zeros contain an interval. This proves opposite signed degrees along increasing $b$ and increasing $a$. The two uncharged faces identify each low row with the left section in order of increasing gap, reversing exactly the $b$ direction. Hence the two **low-row degrees are equal**.

## Verification and scope

* [FoldTransport.lean](../SquarePeg/FoldTransport.lean) proves the triangle identity, vanishing on disjoint boxes, signed reciprocity, and comparison with the actual scalar row indices.
* [CommonSection.lean](../SquarePeg/CommonSection.lean) constructs the subdivisions and complements, proves additivity of argument changes, and derives the comparison from the two winding tests, the common marked fiber, and clearance. The main statement is `SectionData.geometric_compare`. Its hypotheses do not include equality of degrees.
* [RadialReach.lean](../SquarePeg/RadialReach.lean) proves the minimum-test lift from the scalar witness, the strictly convex bound and exclusion of the outer branch from the stated geometry and observer hypotheses.

The Jordan winding normalization, actual collar and observer data, and passage from the initial joint degree on a physical side slice to the signed base index remain paper arguments. Constructing an initial family for every Jordan curve and the full conjecture remain open.

The lead developed the rectangle summation, minimum test and support comparison, integrated the Lean proofs and checked the scale argument. Euclid independently derived the common section and reviewed the subdivision and complement conditions. Gauss supplied the opposite ray and extension tests. Erdős sharpened the clipping argument, independently checked the support obstruction by regular levels and implemented the strict support comparison. The ten roles were combined for this pass. No proof excluding the remaining interior excursion emerged.
