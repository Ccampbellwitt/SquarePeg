# Exact fixed-support predicted-square crossing with strict marker clearance

**Local geometric and degree countermodel only.** This tests the missing equality in fixed-support-predicted-square-crossing. A single Jordan curve has a clopen connected positive-size predicted-square target crossing with actual old marker-only labels, every true mark in ONE maximal support-free cell, eligible uniquely exposed fixed support P, and local odd degree on both predicted sides and their common diagonal root. Nonetheless every diagonal root of this component has the actual M strictly before P. No original globally odd incidence selection or square absence for the entire curve is asserted.

## 1. Actual configurations

Use ordinary positively oriented Euclidean coordinates (ξ,η). For d∈[-1/2,1/2] set
\[
 P=(0,0),\quad Y=(d,-3/2),\quad X=(d-1,-1/2),\quad
 Z=(d+1,-1/2),\quad M=(d,-3/10).
\]
The true triangle has right angle Y and both legs length √2, positive order X,Y,Z. Its predicted fourth corner is W=(d,1/2); the genuine open diagonal mark is M=Y+(3/5)(W−Y). The intended hull supporting line is η=0, so W is strictly exterior and q=0. Its predicted square contains the single fixed P with coordinates
\[
 P=Y+u(Z-Y)+v(X-Y),\quad
 u=(3/2-d)/2,\quad v=(3/2+d)/2.
\]
At d=-1/2 the target is on u=1, v=1/2; at d=1/2 on v=1,u=1/2. The unique diagonal root u=v is d=0, where u=v=3/4. On the supporting normal η, \(\lambda_P=3/4\) for the entire family, and \(\lambda=3/5<3/4\). In particular at the diagonal root |P−M|=3/10.

## 2. One exact Jordan curve preserving the required cell incidence

Take the convex pentagon hull with positive order
\[
 A_0=(-4,-3),\ F_0=(4,-3),\ R_0=(4,-1/100),\
 P=(0,0),\ L_0=(-4,-1/100).
\]
Replace its bottom face A0→F0 by a polygonal interior detour through, in order,
\[
\begin{array}{lll}
 A=(-8/5,-1/2),&B=(-2/5,-1/2),&C=(-3/5,-3/2),\\
 D=(3/5,-3/2),&E=(2/5,-1/2),&F=(8/5,-1/2),\\
 G=(3/5,-3/10),&H=(-3/5,-3/10),&J=(-3/5,-1/10),\\
 K=(7/2,-1/10),&N=(7/2,-5/2).
\end{array}
\]
Then continue F0→R0→P→L0→A0 on the hull. All detour interiors are strictly inside the pentagon. Simplicity is explicit: A0→A lies in ξ≤-8/5; A→...→F lies in η≤-1/2 (left and right connectors in opposite strict ξ halfplanes, joined by CD); F→G→H lies in -1/2≤η≤-3/10; H→J→K lies in η≥-3/10; K→N→F0 lies in ξ≥7/2. Nonconsecutive pieces have disjoint interiors by these inequalities and the strict endpoint separations. The remaining positive hull sides are disjoint from the detour except endpoints. Thus this is positively oriented Jordan, exact hull as specified, P uniquely exposed by maximum eta=0 in the outward positive η direction (unique maximum η=0), and a single maximal support-free detour cell (A0,F0). Here X∈AB, Y∈CD, Z∈EF, M∈GH, strictly in the indicated segment interiors throughout d∈[-1/2,1/2]. Their actual cyclic order X,Y,Z,M is positive and all true points occupy the same cell; P is outside its closure.

Before twisting, all old true and split windings are zero. The actual Y→Z arc and its closing chord have ξ≥min(d,2/5)>d−1, so their loop misses X on the strict left. Likewise X→Y and chord have ξ≤max(d,-2/5)<d+1 and loop misses Z on the right. For Y, the opposite loop Z→M→X and closing XZ chord miss its downward ray {ξ=d,η≤-3/2}: the central pieces are above η=-1/2, the right descent/outer side is ξ≥7/2, the outer top is above, and the outer left and initial connector lie ξ≤-8/5. The same ray misses both split loops Z→M+MZ and M→X+XM. The leg loops X→Y+YX and Y→Z+ZY are wholly in η≤-1/2, missing M above. These give n=0,p=r=alpha=beta=0 initially, hence also a=b=0 by the genuine subtriangle sums.

Choose nested convex disks
\[
 D_0=[-8/5,8/5]\times[-31/20,-12/25],\qquad
 D_1=[-17/10,17/10]\times[-33/20,-2/5].
\]
They lie strictly inside the hull, with D0 strictly inside D1. They contain all three closed TRUE local subtracks obtained by allowing |d|≤11/20, strictly inside D0; hence also all their true closing chords. M and P are outside D1. Apply m integer turns in the intervening radial annulus about a common interior point, identity on D0 and outside D1, with sign giving +2πm from outside to inside. This orientation-preserving homeomorphism preserves H, support cells, all four marked tracks with their margins, and cyclic parameter order.

The true n and leg alpha,beta windings remain zero by transporting the actual closed loops (true chords and observers fixed). The split arc M→X enters the inner disk and Z→M exits it, so their angular increments about an inner center gain +2πm and -2πm, respectively. The gains follow by subtracting the radial twist angles at endpoints, including arbitrary intermediate excursions. Their difference cycles outside the fixed inner disk have the same winding about all inner observers, in particular Y. The geometric closing chords XM,ZM have unchanged endpoints. Thus on the twisted curve the exact old labels are
\[
 p=m,\quad r=-m,\quad a=-m,\quad b=m,\quad
 \alpha=\beta=0,\quad n=q=0,\qquad m\ne0 .
\]
Every configuration is a genuine actual old marker-only support-target hit (M is NOT the target P). The prediction W stays outside H, so no fourth contact occurs along it.

## 3. Clopen target crossing and exact transverse face degrees

Use actual local ξ-foot coordinates x,y,z,m_0 of X,Y,Z,M on the four fixed horizontal subtracks, with common d margin |d|≤11/20. The true complex right-isosceles residual (X−Y)-i(Z−Y) is equivalent to x−y+1=0,z−y−1=0. The marker collinearity row is
\[
 2(m_0-y)-(6/5)(x+z-2y)=0,
\]
which on the two true rows is equivalent to m_0=y. These three independent affine rows are the actual original geometric residuals up to nonsingular row changes; their roots on these subtracks satisfy the strict marker condition λ=3/5. The target equations reduce on their simple graphs to
\[
 y+u-v=0,\qquad -3/2+u+v=0.
\]
The conditions 0≤u,v≤1 force |y|≤1/2. Thus every root in the CLOSED local subtracks is exactly the displayed component with d=y; no root is on any foot margin wall. Their OPEN-track root subset is therefore both open and closed in the full actual target-fixed positive zero set with the same labels/cell selection. It is connected, homeomorphic to [-1/2,1/2], hence is a connected component, not a changing arbitrary local neighborhood.

At u=1, the two reduced rows in (y,v) have Jacobian determinant 1; at v=1, the rows in (y,u) again have determinant 1. At u=v=l the reduced rows are y=0,-3/2+2l=0 with determinant 2. The three preceding actual graph residuals are independent. Ordinary graph elimination and the fixed actual boundary-track charts therefore give local mod-two degree one at each of these three isolated face/diagonal roots. The two closed triangular halves of this SAME component each meet their predicted side AND the SAME diagonal root d=0. This is stronger than merely having separate triangles with unrelated diagonal hits.

Yet λ=3/5 everywhere and λ_P=3/4. No point has the actual marker equal to P. This explicitly tests even component-specific triangle-face parity, preserved local signed degrees, a same-cell choice, and full overlap at the diagonal.

## 4. Scope of component-specific face conservation

For any relatively clopen part of the compact full target-fixed actual square zero space, its restrictions to the two closed triangular coordinate pieces are relatively clopen. Boundary degree conservation in each triangle gives equality modulo two of that part's predicted-side degree and its degree on the common diagonal (the two true faces are clear). This proves the same charge on both predicted sides and diagonal for each such clopen PART, including isolated components or nested clopen neighborhoods, not an independent degree for an arbitrary nonisolated component.

The equality alone does not force a diagonal point directly incident to both side-reaching triangle components: an abstract incidence chain A-left — D1 — right(no B) — D2 — left(no A) — D3 — B-right has internal nodes of even diagonal charge and odd terminal side charges, and obeys all these balances. Our concrete example does not need this ambiguity: its two triangles DO share the same unique diagonal point, with strict marker clearance nevertheless.

The construction asserts no globally odd original marked class, positive-size square exclusion for the whole curve, or all-support sweep. It therefore does not refute the global theorem leading to the predicted-square crossing, only a local or component-level deduction of marker/support equality from that crossing, even with the exact genuine labels and odd local degrees. All geometry and degree here are paper-level.

Independent Erdos countermodel.