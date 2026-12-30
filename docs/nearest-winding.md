# A shrinking return leaves no gap wider than 45°

December 29, 2026

**Paper theorem.** Keep the common positively supported seed of the [marked 216° side family](side-passage.md), with the initial side sufficiently small as in [the two projections](double-projection.md). If its nested components miss a fourth contact, every shrinking end $Z$ of that same family has the following property. Put
$$
 E_Z=\left\{\lim_{j\to\infty}\frac{P_j-Z}{|P_j-Z|}:\quad P_j\in\Gamma\setminus\{Z\},\quad P_j\to Z\right\}.
$$
Every connected open gap of the circle outside $E_Z$ has angular length at most $45^\circ$. Equivalently every open sector of width greater than $45^\circ$ contains boundary marks arbitrarily close to $Z$. We allow the two arms to fold, exchange radial order and have overlapping sets of limiting directions.

In particular **the repeated downward crossing with a turn greater than 270° cannot sustain a return** in [the folded-arm test](one-arm.md). That chart leaves an entire semicircle empty. No separating graph is needed here. This is an exclusion of a connected transfer through all small scales. It imposes no prohibition on an individual large turn.

Combining with [the two projections](double-projection.md), failure of contact forces an actual point outside the three spiral classes and the exterior-access test with this new property. Thus a curve with the prescribed starting tip and with every other point covered by the models, exterior access or a gap wider than 45° has a square on the original marked family. Arbitrary returns, existence of a starting family in general and the unrestricted conjecture remain open.

## 1. Trapping and the middle mark

Use a positive Jordan parametrization, closed domain $D$, and
$$
 C-A=i(B-A),\qquad Q=B+C-A,\qquad s=|B-A|>0 .
$$
The actual marks have cyclic order $A,B,C$. On the carrier $Q$ is interior. Each opposite arc closed by its return chord has winding zero at the third actual mark. The arc $AB$ closed by $BA$ has winding one at $Q$. We use the same turns as [the observer calculation](side-observers.md). For the argument lift $\Theta_P$ on the disk with boundary point $P$ removed,
$$
 \Theta_C(B)-\Theta_C(A)=45,\qquad
 \Theta_A(B)-\Theta_A(Q)=315,\qquad
 \Theta_A(C)-\Theta_A(Q)=405.
$$
All angles are in degrees. The turns persist at positive-side limits. The original additional diagonal mark remains in the family. The argument uses a projection of this family and never selects a replacement component.

Suppose there is a gap of length $L>45$ at $Z=0$. Allow $L=360$ if the limiting set is a singleton. Every closed subsector strictly inside the gap is free of boundary points at small radii by compactness. Its punctured part is either interior or exterior, consistently on overlapping subsectors. An exterior ray is already excluded by [exterior access](side-access.md). Use the interior case. The supporting cut is away from $Z$, since a supporting line there would give an exterior ray.

Rotate the middle of the gap to 180 and shrink the free sector slightly so its closed angular interval is $[\alpha,360-\alpha]$ with $0<2\alpha<315$. The two arms are in $(-\alpha,\alpha)$ modulo 360. Normalize $\Theta_Z$ at 180 on the negative axis. For all sufficiently near points of $D$ other than $Z$,
$$
 -\alpha<\Theta_Z<360+\alpha.
$$
Indeed on the free sector the readings are the ordinary ones from $\alpha$ to $360-\alpha$. The bounding rays exclude the two extreme lifts just displayed. A small connected relative disk neighborhood punctured at $Z$ stays in the chart, so the bound holds throughout it.

The outgoing arm reads in $(-\alpha,\alpha)$ and the incoming arm in $(360-\alpha,360+\alpha)$. To justify the assignment, use the initial arms to their first exits on a small circle. Close the crosscut from the incoming exit through zero to the outgoing exit by the counterclockwise circular arc back to the incoming exit. The resulting Jordan disk has the same local interior near zero by orientation. Later reentries are compactly separated from zero. The circular return must pass through the negative axis because the negative radius is in that interior. In this auxiliary disk continue the normalized lift from the negative radius along the circular return to its two ends and then on the two arms. These give the stated readings. The original and auxiliary lifts agree in a sufficiently small punctured relative disk neighborhood, by agreement on the negative ray.

Use the trapping of [the side proof](side-passage.md). There are compact connected pieces with low configurations approaching $Z$ at sides tending to zero and reaching a fixed sufficiently small side $t>0$. For clarity, choose on both sides of $Z$ nearby marks with exterior tangent disks. Below a common threshold $A$ cannot hit either by the 405° turn. The component through a low point of the part $s\le t$ reaches the level $t$ by compact clopen separation from that level, since the original connected set reaches a fixed larger side. Its apex stays between the cuts. Choose them close and $t$ small so all actual marks lie on one local parameter interval and all needed subarcs and disk paths stay in the chart. These choices can include a fixed smaller closed subsector used later.

By [the original order](double-projection.md) $C$ precedes $A$ in the supporting cut. Thus the local order on a trapped piece is either $B,C,A$ or $C,A,B$. Take a subsequence of one order. Denote its middle mark by $V$.

* In order $B,C,A$, if $C=Z$, then $B$ is incoming and $A$ outgoing. Their readings differ by more than $360-2\alpha>45$, impossible.
* In order $C,A,B$, if $A=Z$, then $B$ is outgoing. Its reading exceeds that of $Q$ by less than $2\alpha<315$, impossible.

This also excludes $V=Z$ at every positive-side limit in the closed chart. Pass to a subsequence with $V$ on the same punctured arm. Its parameter distance from $Z$ at $s=t$ is bounded below by compactness. At the low configurations it tends to zero. Therefore **each fixed sufficiently near mark on this arm is attained as the middle mark** on all sufficiently late pieces. Moreover any such choices with $V\to Z$ have $s\to0$, by the same positive-side limit exclusion.

## 2. Placing an interior center for the swept arm

The two ends of the full gap are approached by the respective arms. Here are the separation details, which matter even when a single arm returns to the same ray many times.

Close the chosen arm from $Z$ to its first exit on a small circle, then along the circle through the other exit to a return ray strictly in the gap, and back to $Z$ along this ray. Use the circular arc on the side of the other arm. In the resulting auxiliary Jordan curve the other initial arm lies on the side adjacent to the circular return, by its exit and disjointness. The other side near zero contains the portion of the free gap between the radial return and the endpoint associated to the chosen arm. This follows by following the free angular sector to the circle on the side missing the circular return. Equivalently one can close on the other side of the chosen arm and exchange the two component names. The side assignment follows from the exit order in §1. If the chosen arm did not approach that gap endpoint, extend the free interval for it slightly past the endpoint. The added narrow sector lies on the same side of this auxiliary curve and cannot meet the other arm near zero either. This contradicts the definition of the endpoint. In the singleton case both arms already have that limiting direction.

For the metric comparison only, rotate and if necessary reflect the plane so the chosen endpoint points along the positive real axis and the full gap extends counterclockwise from it over $(0,L)$. A reflection changes the signs of windings but preserves zero and nonzero. Choose $0<\beta<20$ with $2\beta<L$. Choose the auxiliary radial return at angle $\delta$ with $2\beta<\delta<\min(L,180)$. Use a small enough exit circle to clear the relevant closed interior subsectors. At angles between the chosen endpoint and $\delta$, the center ray at $\beta$ lies on the side of the auxiliary curve away from the other arm.

Choose actual marks $P_n$ on the swept arm approaching zero with directions tending to the positive axis. Set
$$
 r_n=|P_n|/\cos\beta,\qquad z_n=r_n e^{i\beta}.
$$
Take a nearest point $V_n$ on the compact initial arm to $z_n$. Testing $P_n$ bounds $|V_n-z_n|/r_n$ by $\sin\beta+o(1)<1$. Thus $V_n\ne Z$ and $V_n\to Z$. The open nearest disk misses the auxiliary radial return because its distance from $z_n$ is strictly greater than $r_n\sin\beta$ (use $\delta-\beta>\beta$ and distance $r_n$ when the angle is obtuse). It misses the circle and the chosen arm. By the separation above it misses the other initial arm, and it misses the remote boundary for large $n$. Thus $V_n$ is nearest on the **whole curve**.

We have
$$
 V_n/r_n\longrightarrow(\cos\beta,0).
$$
Indeed any subsequential limit is nonzero and outside the open limiting gap. Among all such directions, the positive axis is uniquely closest in angle to $e^{i\beta}$ since $2\beta<L$. Orthogonal projection to that axis is the unique point at distance at most $\sin\beta$. The ratios are bounded, giving convergence. Choose configurations on the original compact crossings realizing these $V_n$ by §1.

## 3. The opposite chord must hit the ray

Write $U,W$ for the other two actual marks and $V$ for the middle one, suppressing $n$. The short subarc through $V$ avoids the ray radially outward from $z=z_n$, including $z$, by the free sector. We claim $[U,W]$ intersects that ray.

Otherwise replace this subarc by $[U,W]$. The winding about $z$ is unchanged because the two paths have the same endpoints in the same slit plane, where argument change is just the difference of endpoint readings. The original winding at this interior point is nonzero. The replacement loop, which may have self-intersections, has winding zero at $V$ by its opposite winding label.

These readings must agree. Indeed the remaining boundary avoids $[V,z]$ by nearestness and injectivity. To check the chord, put $u=U-V$, $w=W-V$, $c=z-V$. Nearestness gives $2u\cdot c\le|u|^2$ and $2w\cdot c\le|w|^2$. Also $u\cdot w\ge0$ by the acute or right angle. A hit gives
$$
 a u+b w=\lambda c,\qquad a,b\ge0,\quad a+b=1,\quad 0\le\lambda\le1.
$$
Taking the two dot products gives $2a,2b\le\lambda$, forcing $\lambda=1$. But the center was excluded as part of the ray. Winding is constant on this clear segment, proving the contradiction. This is the [nearest-point argument](bend-barrier.md) with a single center and the known opposite winding of the marked family.

## 4. A hit is incompatible with both middle angles

Let $H_n$ be a hit, at radius at least $r_n$ and angle $\beta$. Its distance to $V_n$ is at least $(\sin\beta-o(1))r_n$ and at most $\sqrt2s_n$. Thus $r_n/s_n$ is bounded. Divide coordinates by $s_n$ and pass to limits with $r_n/s_n\to t\ge0$. This **allows $t=0$**. The scaled endpoints and hits are bounded. In the limit
$$
 V=(p,0),\quad p=t\cos\beta,\qquad H=R e^{i\beta},\quad R\ge t .
$$
The triangle has side one. Its opposite chord stays a positive distance from $V$, so $R>0$ even if $t=0$. Consequently $H-V$ points strictly upward and weakly rightward. Neither limiting endpoint equals $H$, since every nonzero limit of actual marks is outside the open gap. Thus $H$ is strictly inside the chord.

One endpoint $U$ has positive height. The other $W$ must have nonpositive height, since two positive-height endpoints would both be strictly counterclockwise of the ray at $\beta$ in the upper half-plane. In particular $U_y>U_x$ because $L>45$. Put
$$
 U-V=(a,b),\qquad W-V=(x,y).
$$
Then $b>0$, $b>a$, $y\le0$ and $ax+by\ge0$. Since a strict convex combination of $a,x$ is nonnegative, $x>0$ and $a\ge0$. Indeed $x<0$ would force $a\le0$, and $x=0$ would give $y<0$ and negative dot product. Hence
$$
 bx-ay>ax+by .
$$
The absolute determinant exceeds the dot product. This excludes the 45° angle at middle $C$.

At middle $A$ the vectors are perpendicular of equal length one, so $(x,y)=(b,-a)$. The scaled prediction is
$$
 Q=(p+a+b,b-a).
$$
Both $Q$ and $Q-A$ have directions in $(0,45]$, strictly in the free gap. For all sufficiently late actual configurations the ray starting at $Q_n$ in direction $Q_n-A_n$ stays in a fixed closed angular subsector of the gap, by convexity of a smaller sector of width less than 180 containing the two limiting directions in its interior. It misses the short positive arc $A_n\to B_n$ because this arc shrinks to $Z$ by local order and continuity of the inverse parametrization. It also misses the chord $A_n B_n$ since the two lines meet only at $A_n$, behind the ray. The winding of this closed arc at $Q_n$ must be zero. This contradicts the retained nonzero label $q_{AB}=1$ before any reflection.

This finishes the gap exclusion on the original family. It uses no assertion that the turns of all triangles in an angular chart are monotone. A limiting gap of exactly 45° loses strict inequalities in the argument. A singular point with all directions present is also outside its reach.

## 5. What is checked in Lean

[NearestWinding.lean](../SquarePeg/NearestWinding.lean) proves the chord and winding implication for continuous paths in the plane, with the full loop winding and the complementary label as inputs. In the coordinates of that lemma the center ray points to the right. The proof moves the observer using changes of argument on two rectangles, without an injectivity assumption on the chord loop. It also checks the middle-mark inequalities, limiting angle exclusion and predicted direction inequalities.

For [the two projections, §§5–6](double-projection.md), flatten each annulus using a vertical parameter from the clear top to the lower boundary. Given a continuous circle-valued band map equal to one at the top, Lean now constructs a joint continuous normalized height, proves its integrality off the bands and proves the integer product $D(D-S)$ is fixed on a connected probe even when its two readings are measured at different configurations. Neither path connectedness of the probe nor simple roots are required.

There is also a direct construction of the phase from the carrier multiplicities. Let $f$ be the residual. Prescribe the continuous integer label $j$ on a closed set containing the zeros and the top. Include the probe images and supporting cut with label zero, and optionally the complement of any open neighborhood of the selected zeros. Compatibility on overlaps and continuity of these labels are hypotheses. Extend $j$ to a continuous real $w$ by Tietze and put
$$
 F(p)=\begin{cases}
 1 & f(p)\le0,\\
 \exp(-2\pi i w(p)) & f(p)>0.
 \end{cases}
$$
The two phases agree on the zero set. For a row whose zeros all have multiplicity $m$, the function equal to zero on the nonpositive side and $m-w$ on the positive side is a continuous lift in turns along that row. Its difference from the annular height is a constant integer. At endpoints with $w=0$ the increment is exactly $m$ times the change in the indicator of the positive side. This includes tangencies and entire zero intervals. Lean checks the construction and row formula. Identifying the input multiplicities with the signed degree of the marked fibers, comparing the charges in the two projections through folds and conserving probe degree across the cutoffs remain paper steps. The Jordan chart, nearest-center selection, passage to limits and assembly of the geometric hypotheses in this note also remain on paper.

## Review record

The lead handled the winding computation, formalization, and extension from a half-plane to gaps wider than 45°. Euclid checked the lower-side nearest disk and alternative ordered descent. Ramanujan checked the horizontal and tilted center cases. Gauss supplied the auxiliary return and sector argument for gaps wider than 90°. Erdős tested the half-plane and sector bounds. Gauss and Erdős independently checked the extension past 90° and the scale ratio tending to zero. An early estimate treating a chord variance inequality as general was dropped. The proof above uses the nearest-disk comparison and the fixed angles. Turn, cusp, scale, degree and connection work was shared among those roles without separate researchers for all ten assignments.
