# Square Peg · Tilted supports and transfer between two arcs

December 28, 2026 · Based on SquarePeg PR 268, revision 869838df76830e111cfdabdbc326c2532bc02aeb.

**Status.** The unrestricted conjecture remains open. Under square exclusion and the winding input, we select an interval of simultaneous interior readings with complementary contacts at its ends. We prove an excursion bound, transfer a jump between arcs and use the transfer to recover a square in an example where every admissible constant tilt misses all squares on its selected gap.

## 1. Setup and the old condition

Let $\Gamma=\gamma(S^1)$ for a continuous injection into the plane. Let $\rho$ be signed distance, positive in the bounded complementary domain. For distinct marks $B,U$ set
$$
 P=B+i(U-B),\qquad Q=U+i(U-B),\qquad F(B,U)=\rho(P)+i\rho(Q).
$$
A zero gives the four distinct vertices $B,U,Q,P$ of a square of side $|U-B|$. Assume for the selection argument that no square exists.

The input on paper is [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340). For a square-free Jordan curve the side test on the cylinder of distinct ordered pairs has odd winding. Reversing both signs does not affect winding. The half-turn section generates this cylinder. In Lean the resulting absence of a continuous real lift on that section is an explicit hypothesis, Essential. See the [support winding note](../research/2026-12-16-c4-support-winding.md). The winding theorem and the Jordan-domain interpretation of the defining function are external to the new Lean proofs.

On an arc with endpoint readings outside the closed first quadrant, lift the argument of $F$. At each endpoint subtract the canonical argument cut along the positive real axis. We say the arc has a jump if the two corrections differ.

The original Extended theorem needs a jump, horizontal separation and terminal heights. Those data cannot be selected on every curve. Indeed for every center $O$,
$$
 |P-O|^2-|Q-O|^2=|B-O|^2-|U-O|^2.
$$
On a circle both predictions reach the circle together. The positive imaginary ray is impossible, even under the Lean convention assigning phase 1 at zero. [CircleJump](../SquarePeg/CircleJump.lean) rules out the Extended data on a circle. This leaves open the use of square exclusion.

## 2. A whole range of support directions

For each unit normal $n$ take coordinates $(X,Y)$ of $z/n$. Fix $k=\cot\theta$ with $0<\theta<\pi$. Take all pairs where $U$ maximizes $X$ and $B$ maximizes $kX+Y$. Call $k$ admissible if these support sets are disjoint for every $n$.

**Uniform selection.** Under the assumptions in section 1 there are $k_0<0$ and $\varepsilon,\tau>0$ such that for every $k\le k_0$ there is a direction and a closed arc between consecutive contacts with one support. The other mark is fixed on the other support. The arc carries a jump and satisfies
$$
 |U-B|\ge\varepsilon,\qquad |F(B,U)|\ge\tau .
$$
There are interior parameters $a<b$ such that one prediction is on $\Gamma$ at $a$ and the other at $b$. The remaining prediction is strictly inside at each end. Both are strictly inside for every $a<t<b$. Either contact order is allowed. For every other admissible $k$ the selection works with bounds allowed to depend on $k$.

**Proof.** The minimum width is positive by compactness and injectivity. Write it as $2\delta$. A mark within $\delta$ of the right support is at least $\delta$ to the right of the left support. For sufficiently negative $k$ the horizontal penalty exceeds the entire vertical range, so this mark cannot maximize $kX+Y$. This gives [uniform support separation](../SquarePeg/SlantedSeparation.lean).

During a one-mark motion put $w=(U-B)/n$. With $U$ fixed we have $\Re w\ge0$. With $B$ fixed we have $k\Re w+\Im w\le0$. Their union misses the ray in direction $(-1,k+1)$. Multiplication by $1+i(k+1)$ sends this ray to the negative real ray. The slit-plane lift in [NormalPhase](../SquarePeg/NormalPhase.lean) compares the side phase continuously to a half-turn test indexed by the rotated normal or its inverse, even if the chord reverses horizontal order.

At a support pair put $s=X(U)-X(B)>0$ and $d=Y(B)-Y(U)$. Both readings cannot be nonnegative. Otherwise $d\le0$ from $Q$, $s+kd\le0$ from $P$ and $d\ge ks$ from the support at $B$. For $k\ge0$ the first and last force $d=0$, contradicting the middle inequality. For $k<0$ the middle inequality fails directly.

Add the cut argument to the comparison lift. If constant on each fiber of the normal map, the result would descend by compactness to a lift of the essential half-turn test. Thus a fiber contains two different corrections. It is a product, so one contact can be fixed. Move the other on the simple parameter arc avoiding that fixed contact. The last occurrence of one correction and first subsequent different correction on the closed support contact set isolate a single gap. See [SlantedSweep](../SquarePeg/SlantedSweep.lean) and [SlantedSelection](../SquarePeg/SlantedSelection.lean).

At the two ends the parameter angle between marks, taken in $(0,2\pi)$, lies in one compact subinterval by the uniform support separation. With one mark fixed, this angle is injective and continuous along the simple motion. It therefore stays in the same interval. Compactness and injectivity give $\varepsilon>0$ along the entire gap. On all chords of length at least $\varepsilon$, compactness and square exclusion give $\tau>0$. See [SlantedScale](../SquarePeg/SlantedScale.lean) and [UniformSelection](../SquarePeg/UniformSelection.lean).

The lifted argument crosses a complete copy of $[0,\pi/2]$ in one direction or the other. Take its first arrival at the far end and its last preceding visit to the near end. This gives [one open passage](../SquarePeg/InsideInterval.lean), allowing backtracking within that interval.

**Consequence for taking limits.** At each end of the passage the nonzero distance is at least $\tau$. When $B$ is fixed, $U\mapsto P$ is an isometry. When $U$ is fixed, $B\mapsto Q$ is an isometry. The moving positions at the two contacts are therefore at least $\tau$ apart. [ContactDistance](../SquarePeg/ContactDistance.lean) needs only the inequality $\rho(z)\le |z-w|$ for every $w\in\Gamma$. This prevents bringing the contacts together just by taking limits in these uniformly separated motions under square exclusion.

## 3. One fixed gap works for all sufficiently negative tilts

**Paper corollary.** Under the same square exclusion and winding assumptions, there is one geometric gap and one choice of which mark moves that work for every sufficiently negative $k$. All maximizers for the fixed mark in that frame give a jump. Even a small closed arc of ordinary anchors around the limiting support point works. The moving arc and anchor arc are disjoint.

First, these gaps are the closures of components of the part of $\Gamma$ strictly inside its convex hull. To see why, the cyclic order of any four distinct hull contacts on $\Gamma$ agrees up to reversal with their hull order. Otherwise two disjoint subarcs would connect alternate boundary points of a convex disk. This is impossible by planar separation. Boundary touches elsewhere cause no issue since disjoint compact paths can be moved slightly into the disk away from their endpoints while preserving disjointness. At the endpoints of a selected gap we have two points on the same support line. The fixed anchor is a hull contact off that line. A further hull contact in the open gap would be off that line too. These two off-line contacts would separate the two endpoints on $\Gamma$ but not on the hull, a contradiction.

Second, only finitely many such components can have diameter at least $\tau$. Their open parameter arcs are disjoint and uniform continuity gives a common positive lower bound for the parameter length of each. Section 2 therefore gives a finite list of possible selected gaps. This reasoning applies to every jumping gap at these tilts, since the scale and passage proofs applied to an arbitrary such gap.

Take $k_j\to-\infty$ and pass to a subsequence with the same gap $J$ and moving role. The endpoints determine the supporting line, and the outward normal is unique for this face. If $B$ moves, swap the two roles and reflect the plane. This interchanges the readings and preserves nonzero jump up to sign, since the two axis cuts agree in their endpoint corrections. We can now fix coordinates so $J$ is on the right and the anchor maximizes $kX+Y$.

Let $B_*$ be the highest point on the leftmost support. For $k<0$, every maximizer $B_k$ satisfies
$$
 0\le (-k)(X(B_k)-X(B_*))\le Y(B_k)-Y(B_*).
$$
Compactness and uniqueness of the highest leftmost point imply convergence to $B_*$ uniformly over all choices of maximizer. The limiting anchor misses $J$ by the common length bound. At either endpoint of $J$, the limiting pair is on opposite parallel supports. Both predictions have the same horizontal displacement, so if both readings were nonnegative, both displacements would be zero and the readings would both vanish. This contradicts square exclusion.

The probe is therefore nonzero on the limiting row, and both ends avoid the closed first quadrant. These conditions persist in a small connected anchor arc about $B_*$ by compactness. The lift correction difference is a continuous integer multiple of $2\pi$ there, hence constant. A subsequence anchor in this arc has a jump, so every anchor in it has that jump. All sufficiently negative tilts place every maximizing anchor there. This proves the asserted change of quantifiers. It does not force the two contact positions to merge.

## 4. What the arc has to do

Use the same frame, with $U$ moving, $B$ fixed and $V$ either endpoint on $X=D$. If the original roles were reversed, the unnormalized coordinates after swapping are $(kX+Y,X-kY)$, a reflection and common scaling. Write
$$
 p=D-X(B),\quad v=D-X(U),\quad d=Y(B)-Y(U),\quad h=Y(V)-Y(U).
$$
At every mark of the open passage, support bounds on $U,V,P,Q$ give
$$
 p>0,\quad k(p-v)\le d,\quad d<p,\quad d<v,\quad
 p-v+kd<0,\quad h\le d-kp .
$$
When $k<0$ we get $p<(1-k)v$, so $h<(1-k+k^2)v$. When $k\ge0$, a nonnegative $p-v$ would force $d\ge0$, contradicting $p-v+kd<0$. Hence $p<v$ and $h<(1-k)p\le\max(0,1-k)v$.

**Geometric square criterion.** For one admissible tilt it suffices to rule out the following simultaneous requirements at the same interior mark of every possible support gap, in either moving role.
$$
 \begin{aligned}
 p &< (1+\max(0,-k))v,\\
 h &< C(k)v\quad\text{for both ends }V,\\
 C(k)&=\begin{cases}1-k+k^2 & k<0,\\ \max(0,1-k)& k\ge0.\end{cases}
 \end{aligned}
$$
At $45^\circ$ we have $k=1$. The moving mark must be strictly left of the anchor and higher than both endpoints in the chosen frame. In particular, if no point supports two normals $45^\circ$ apart and every recessed arc stays between its endpoint projections along its supporting line, a square follows. At $90^\circ$ the required inward depth exceeds the height deficit from the upper endpoint. The square criterion and the two coordinate cases are [Lean theorems](../SquarePeg/SlantedExcursion.lean) with winding explicit. The $45^\circ$ hypothesis is restrictive. An arbitrary Jordan curve is guaranteed the range near opposite normals, not this particular angle.

## 5. Leaving the selected gap

Let $F(u,v)$ be the side probe on two disjoint parameter arcs. Suppose the row $v=0$ jumps and the row $v=1$ has zero net jump. Unless there is a square on the product, at least one column $u=0$ or $u=1$ jumps. Indeed the nonzero phase has a lift on the entire rectangle. Its correction at the four corners telescopes, so the differences on both columns cannot vanish.

More precisely, on the two columns let $T$ be any closed set of anchor parameters containing both endpoints, with the readings avoiding the closed first quadrant there. A jump on one column localizes to a single complementary interval of $T$. That interval contains a full passage between the two contact roles. This permits infinitely many safe marks. A second rectangle starting on the transferred wall and having its other three edges avoid the nonnegative real cut then forces a zero. The precise two-stage theorem assumes the other two outside edges of the first rectangle avoid the same cut. See [GapTransfer](../SquarePeg/GapTransfer.lean).

A separate [support escape criterion](../SquarePeg/SupportEscape.lean) removes the need for uniform horizontal order along the two arcs. For endpoints of $U$ at $X=D$, suppose each $B$ no higher than the higher endpoint has $X(B)<D$ and no point of the closed domain weakly left of it lies above it. At either endpoint $d>0$ pushes $Q$ past the right support. Otherwise $P$ is weakly left and strictly above $B$. At the terminal anchor one may clear either the right support with $Q$ or the ceiling with $P$, independently for each $U$. Disjoint compact arcs give positive side length.

### A geometric choice of the closed set on the walls

**Paper consequence under square exclusion.** Start with the persistent gap of section 3, with the moving role normalized to $U$. Follow the upper part of the convex hull from the highest leftmost point $B_*$ towards the upper endpoint of the gap. Stop at any hull contact $B_1$ before reaching the right support, with a supporting normal making angle $\alpha\in(0,\pi)$ from the right normal. Use the corresponding subarc of the actual curve from $B_*$ to $B_1$ for the anchor motion. The cyclic order argument in section 3 makes these closed arcs disjoint. Then one of the following holds.

1. The same gap carries a jump at $B_1$, so the excursion inequalities of section 4 hold there with $k=\cot\alpha$.
2. There is a **different recessed arc**, between $B_*$ and $B_1$, carrying a jump with one of the two original endpoints fixed. On this new arc the formerly fixed role moves. The two third contacts bound another nonempty open interval with both predictions interior.

To prove this, take $T$ to be the preimage of the hull boundary on the moving anchor arc. It is closed and contains both ends. At each of its contacts choose an upper supporting normal. Its angle is in $[ \alpha,\pi ]$ by convex order, allowing either bounding normal where appropriate. For angles less than $\pi$ the support calculation of section 2 excludes the closed first quadrant at both original endpoints. It only needs positive horizontal separation at this pair, which holds because the anchor has not reached the right support. At angle $\pi$ use the parallel support argument of section 3. If the terminal row has no jump, section 5 localizes the transferred jump to an open component outside $T$, whose two ends are on the same face of the hull. Indeed a portion of the boundary of a planar convex hull missing the generating compact curve is a straight segment, since all extreme points belong to the curve. This gives the second alternative.

In particular, if $B_1$ is available at $45^\circ$ and the original gap stays between its endpoint heights, transfer is compulsory. This use of the $45^\circ$ test needs no assumption about common maximizers at unrelated directions. A terminal support may instead coincide with the gap endpoint. Nor has it been proved that successive transfers always visit new gaps.

## 6. Exact obstruction at every admissible constant tilt

The [hexagon tests](../tests/test_gap_apices.py) first illustrate why terminal heights can fail. The two apex wedges have cap widths less than the depth in the support frame, so two marks cannot both be high enough and far enough apart there. A different frame admits the original Extended data.

The stronger example has vertices in order, numbered from zero,
$$
\begin{array}{rrrr}
(0,0)&(250,-350)&(179,-4922)&(259,-349)\\
(300,-270)&(240,-120)&(210,-90)&(300,60)\\
(280,300)&(50,270)&(100,0).
\end{array}
$$
Write $E_i(t)=V_i+t(V_{i+1}-V_i)$ cyclically. The hull vertices are $0,2,4,7,8,9$. The four recessed arcs use edges $(0,1)$, $(2,3)$, $(4,5,6)$ and $(9,10)$.

**No square touches the first three closed gaps.** A mixed square has an adjacent transition from the complement to the gap in counterclockwise geometric order. The [exact tests](../tests/test_tilted_spike.py) assign those two marks and both predictions to edges, solve two affine equations by determinants, and check all parameters and segment memberships. Singular systems are checked for inconsistency. For the first two gaps, a square wholly within two segments meeting at an end is impossible. A two-and-two split would require parallel sides or diagonals crossing in the interiors. For the third gap every chord has $dX/dY\in[-1,3/5]$, so no pair of sides can be perpendicular.

**The fourth gap cannot be selected by any admissible constant tilt.** The cone of supporting normals at $V_2$ is bounded by $n_0=(-4922,-179)$ and $n_2=(4652,-121)$. Its angle is $\pi-\delta$ with $0<\delta<\arctan(1/10)$, by the exact dot and determinant tests. Admissibility requires $\theta>\pi-\delta$. The direction opposite the fourth gap normal is $w=(270,-50)$, inside that cone farther than $\arctan(1/10)$ from either boundary. Either sign of the offset puts the other support strictly inside the cone, so the fixed point must be $V_2$. The vertical difference to the fourth gap is at least 4922. A quarter turn in either direction about $V_2$ moves the adjacent prediction outside the horizontal strip $0\le X\le300$. No jump occurs.

The obstruction is nonvacuous. For every $k\le-100$ the tilt is admissible and $V_0$ uniquely maximizes $kX+Y$ in the given frame. On $J=E_4\cup E_5\cup E_6$ at $B=V_0$, exactly one transverse contact of $P$ has $Q$ inside. It is $U=E_6(13/60)$ and $P=E_9(3/20)$. The reversed probe contributes none. Thus even taking every admissible constant tilt cannot guarantee a square touching a jumping gap from local data alone. This polygon contains squares. It does not refute an argument using the global absence of squares.

## 7. A successful transfer and a robust family

**First stage.** Run $U$ over $J$ from $V_4$ to $V_7$. Move $B$ on the fourth gap from $V_0$ through $V_{10}$ to $V_9$. At $U=V_4$, $Q_x\ge570$. At $B=V_9$, $Q_x\ge510$. The first product contains no square by section 6. Thus the change transfers to the column $U=V_7$. One can verify the transferred jump directly. Of all $Q$ contacts on this column, exactly one has $P$ inside, at $B=E_9(277/329)$ and $Q=E_7(285/329)$. The crossing is transverse.

**Second stage.** Keep the whole fourth gap for $B$ and move $U$ over $E_7$ to $V_8$. At either endpoint of the $B$ arc we have $Q_y\ge310$ and at $U=V_8$ we have $Q_y\ge480$. The ceiling is 300. A square follows, now with $U_x-B_x\ge180$. An exact witness in order $B,U,Q,P$ is
$$
 E_9(25947/33809),\quad E_7(2857/33809),\quad
 E_7(32431/33809),\quad E_8(30740/33809).
$$

**Paper theorem.** Every Jordan curve admitting a parametrization within two coordinate units of this parametrized polygon has a square of side at least 176. The bound uses the sup norm at matching parameters. No derivative or monotonicity of the perturbed arcs is required.

Begin directly on the transferred row $U=V_7$. The exact clearance check ensures that at each parameter at least one predicted corner has sup distance strictly greater than 8 from the reference polygon. For each possible target edge the test intersects the parameter intervals required by the two coordinates and the determinant bound $|\det(e,z-A)|\le8(|e_x|+|e_y|)$ for the edge from $A$ in direction $e$. For all pairs of target edges these necessary intervals are disjoint. The original row $B=V_0$ has a weaker certificate and is not used for this perturbation.

Each predicted coordinate changes by at most 6, since it is a signed sum of three base coordinates. During straight interpolation of the parametrizations, the separated corner therefore avoids the interpolated loop by the strict clearance $8-6-2$. Its inside or outside status agrees at the two ends by winding invariance, even if the intermediate loops are not simple. At each row parameter at least one signed reading keeps its strict sign. Linear interpolation of the two endpoint probes is consequently nonvanishing. At the ends of the row $Q$ stays above the ceiling, so the jump persists. On the other three edges the original ceiling margin is at least 10 and the total loss at most 8. The rectangle argument now forces a square. The horizontal separation loses at most 4, giving side at least $180-4=176$.

## 8. Remaining objective and audit

The missing step is to obtain an escape from the persistent gap on every hypothetical square-free curve. A move to an anchor where the jump vanishes transfers it to a new interval. We still need to show that a suitable move exists and that the transfers eventually force a zero or another contradiction. The current lower bounds apply to the selected motions. They need not survive an arbitrary succession of transfers.

The Lean sources check selection, uniform separation, passage, distance, excursion and rectangular transfer. Section 3, the polygonal interpretation and the perturbation theorem are paper arguments. The determinant enumeration and clearance checks use rational arithmetic. The [audit](../scripts/lean/SlantedChecks.lean) prints dependencies for the main Lean declarations. None of the results asserts an unconditional Lean theorem for arbitrary Jordan curves.
