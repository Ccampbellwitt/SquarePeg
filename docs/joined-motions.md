# Joining the lower and upper motions

December 28, 2026 · The general Square Peg conjecture remains open.

**Where zero is attained.** On the example below a ten-stage path passes through the lower exit, shared anchor and upper exit. Continuing past that exit and letting one vertex leave the recessed arc reaches zero overhang with all six distances above 14. Section 4 gives the exact path and a more general square theorem verified in Lean.

**What the motions force.** With the hypotheses below, either the chosen arcs give a square or a single compact connected family of four actual contacts reaches both exits. On that family the diagonals are equal and perpendicular and the four vertices stay uniformly distinct. This implication is verified in Lean.

**What they cannot force.** On the nonagon below the minimum total nonnegative overhang on each motion is exactly $33/85$. Every square avoids the entire closed recessed arc $J$. Even if the other three vertices move freely, every pair of equal perpendicular diagonals meeting $J$ has midpoint distance at least $1/175$ of the diagonal length. These are rational calculations on one curve.

**Where the square goes.** Three subarcs of the complementary arc $K$ force a square with side greater than 17. This conclusion survives coordinate errors of $1/5$ along those subarcs, with no control elsewhere. Section 6 gives the general four-arc criterion and its proof.

## 1. The joined family in Lean

Work in $0\le x\le D$. Write $\Gamma$ for the curve and $\rho$ for a continuous function vanishing exactly there, with $\{\rho\ge0\}$ contained in the strip. Signed distance positive inside works. Let $U$ move along $J$, with $U_x>0$ and both endpoint abscissae $D$. Let $B$ move on two paths starting at the same point $B_0$ on the left support. Use one path parameter $v$ and a common parameter $v_0$ at that point. The lower path has $v\le v_0$ and finishes no higher than any $U$. The upper path has $v\ge v_0$ and finishes at a global height maximum. The images of both paths must be separated from $J$ by at least $\eta>0$ throughout.

Write $s=U_x-B_x$, $d=B_y-U_y$ and $g=\min(s,d)$. The unperturbed predictions are
$$
P_0=B+i(U-B),\qquad Q_0=U+i(U-B).
$$
For $B=B_0$ the path $\rho(P_0)+i\rho(Q_0)$ along $J$ must have a nonzero change of the lift relative to the positive real cut. This means that a continuous argument and the cut argument differ by different multiples of $2\pi$ at the endpoints. Require both endpoint phases to miss the closed positive real ray. The [earlier moving-vertex note](moving-vertex.md) explains the winding input. Obtaining these hypotheses for an arbitrary curve is outside the new Lean theorem.

Introduce $z\in[0,1]$ and let $a,b$ be continuous functions of $(v,u,z)$, where $u$ parametrizes $J$. Require $0\le a\le b$, both zero at $z=0$, $a>0$ at $z>0$ and $a+b>D$ at $z=1$. For example take $a=\lambda Tz$, $b=(1-\lambda)Tz$ with $T>D$ and any continuous $0<\lambda\le1/2$. Use the fixed support coordinates
$$
P=P_0+(-a,b),\qquad Q=Q_0+(b,a),\qquad F=\rho(P)+i\rho(Q).
$$
Then
$$
P-U=i(Q-B),\qquad
\Delta=U+P-B-Q=(-(a+b),b-a).
$$
The midpoint distance is $|\Delta|/2=\sqrt{(a^2+b^2)/2}\ge(a+b)/2$. In particular the two nonnegative overhangs must **both** vanish for a square.

[Setup.square_or_crossing](../SquarePeg/JoinedContacts.lean) gives the following alternatives.

* For some parameters $B,U,P_0,Q_0\in\Gamma$ with $|U-B|\ge\eta$. The earlier [Located.square](../SquarePeg/MovingVertex.lean) gives a genuine square.
* There is one compact connected set $S$ of parameters with $F=0$, $g\ge0$, and $a+b\ge\varepsilon$ for some $\varepsilon>0$. It contains a point with $v<v_0$ and $g=0$, another with $v=v_0$ and $g>0$, and a third with $v>v_0$ and $g=0$. At each exit either $s=0$ or $d=0$. The assertion concerns connectedness. A continuous parametrization of $S$ is unnecessary.

[Setup.points](../SquarePeg/MotionData.lean) and [the coordinate bounds](../SquarePeg/ObliqueContacts.lean) ensure all six mutual distances are at least $\eta/2$. Indeed $s+d\ge|U-B|\ge\eta$ in the selected region. The sums of the absolute coordinate differences for $BU,UQ,QP,PB$ are at least $s+d$. For $PB$ use $|d-a|+s+b\ge s+d$. The horizontal difference for $BQ$ and the vertical difference for $UP$ are each at least $s+d$. Connectedness then fixes the cyclic order of the four labels on a Jordan curve.

### Why the two motions join

Suppose the first alternative fails. At the initial anchor, the readings at $z=0$ give the original jump. On each remaining edge of the $(u,z)$ square at positive $z$ the width $Q_x-P_x=s+a+b$ exceeds $D$, so at least one reading is negative. Thus the initial two-dimensional test has nonzero circulation by [jump_flux](../SquarePeg/JumpFlux.lean). Every initial zero has $z>0$, $s>0$, and $d\ge a>0$ since $P_x=d-a\ge0$.

Throughout the motion the active zeros satisfy $F=0$, $g\ge0$. They miss $z=0$ by square exclusion and $z=1$ by width. At either endpoint of $J$, $Q_x=D+d+b>D$. At the final lower anchor $d\le0$. At the final upper anchor $g>0$ would give $P_y=B_y+s+b>B_y$. These [edge tests](../SquarePeg/MotionEdges.lean) leave only the level $g=0$ as an exit.

If no component reached both exits, compact separation would partition the active set into two relatively open and closed parts, each missing one exit. On each half of the parameter box retain the part missing its exit. Its localized initial winding must be zero since that part misses every outer face of the half-box. The two retained parts are complementary at the common initial face, so their windings add to the nonzero initial winding, a contradiction. The Lean proof uses [localized grid flux](../SquarePeg/FluxBridge.lean), [additivity](../SquarePeg/JoinedFlux.lean) and [join_motions](../SquarePeg/TwoMotions.lean). It allows zeros with $g<0$ throughout. The intermediate value property of $v$ forces a common support parameter on the connected set. Compactness and exclusion of $z=0$ give the positive overhang minimum.

## 2. A specific obstruction on both paths

Number the vertices starting with zero and join successive vertices cyclically.
$$
\begin{array}{c|rrrrrrrrr}
i&0&1&2&3&4&5&6&7&8\\\hline
x_i&0&25&30&24&21&30&28&5&10\\
y_i&0&-35&-27&-12&-9&6&30&27&0
\end{array}
$$
Write $E_i(t)=V_i+t(V_{i+1}-V_i)$ with indices modulo 9. Take $J=V_2V_3V_4V_5$, the closed recessed arc, and $K$ the complementary closed arc. The anchor starts at $V_0$ and runs down to $V_1$ or along $V_8,V_7$ to $V_6$. Both paths stay more than 8 units from $J$. For the lower path use $7x+5y=0$ and $7U_x+5U_y\ge75$. The upper path either has $x\le10$ or $y\ge27$, while $U_x\ge21$ and $U_y\le6$. Thus the Lean separation hypothesis holds with $\eta=8$.

The [support tests](../tests/test_full_support_gap.py) check simplicity by strict separation of nonadjacent edges and compute the two initial crossings of $P_0=iU$ with the polygon. Only $U=E_4(13/60)$ with $P_0=E_7(3/20)$ has $Q_0$ inside. The transverse derivative gives a positive crossing of the positive imaginary ray. The reversed test has no contributing crossing. At the endpoints at least one reading is strictly negative. The paired relative winding is therefore $(1,0)$ in this convention.

To exclude every square touching $J$, a mixed square in counterclockwise geometric order has an adjacent transition from $K$ to $J$. Label this edge $BU$. For each choice of edges for $U,B,P_0,Q_0$, solve the two affine equations placing the predictions on the two target lines and check the four closed edge intervals. All $3\cdot6\cdot9^2=1458$ choices exclude nondegenerate solutions. Shared endpoints are included. A square wholly in $J$ is impossible since every chord has $dx/dy\in[-1,3/5]$. Two such slopes cannot have product $-1$.

**Exit types.** At an active zero $Q_x\ge U_x+d$. On the lower path $s-d=U_x+U_y-B_x-B_y\ge3$. For the first two upper edges $s-d\ge2U_x-B_x-30\ge2$. On the last upper edge $Q_x\ge21+27-6=42$, impossible. Every exit therefore has $d=0$. In particular one cannot infer opposite exit types from the two terminal heights.

## 3. Sharp overhang and a bound at every scale

For the fixed-coordinate deformation the [overhang tests](../tests/test_overhang_minimum.py) give the following exact minima. The first column permits arbitrary signs of $s,d$. The same bounds hold after imposing $s,d\ge0$ and $b\ge a$.

| Motion | Minimum $a+b$, $a,b\ge0$ | Minimum at $d=0$, $s\ge0$ |
|---|---:|---:|
| Lower | $33/85$ | $244/121$ |
| Upper | $33/85$ | $3198/1345$ |

The common witness is
$$
 B=V_0,\quad U=E_4(151/680),\quad P=E_7(91/680),\quad Q=E_5(321/680),
 \qquad (a,b)=(0,33/85).
$$
This witness belongs to the enlarged search permitting $a=0$. The positive-split Lean theorem inherits the lower bound. It need not attain that value. The computation uses $Q+iP=B+iU$ to solve for the two base parameters in terms of the target parameters. On each of 972 edge assignments the feasible set is a bounded polygon and the objective is affine, so the exact vertex tests suffice. Lower-dimensional faces are included.

Now allow $B,P,Q$ anywhere on the polygon, keeping only $U\in J$ and $P-U=i(Q-B)$. An arbitrary pair of equal perpendicular diagonals with one endpoint on $J$ can be labeled this way by reversing the other diagonal if necessary. Write $L=|Q-B|$ and $\|\cdot\|_\infty$ for the largest absolute coordinate. The [scale-independent check](../tests/test_gap_ratio.py) gives
$$
 L^2\le\frac{14701145}{1936}\|\Delta\|_\infty^2,\qquad
 \frac{|\Delta|}{2}\ge \frac{22}{\sqrt{14701145}}L\ge\frac{L}{175}.
$$
The first constant is sharp, attained at the same witness. No sharpness is claimed for the Euclidean corollary.

For each of the $3\cdot9^3=2187$ assignments, the diagonal equation gives two independent affine equations in the four edge parameters. The test solves a nonsingular pair of columns and splits the resulting polygon into four closed sectors on each of which $\|\Delta\|_\infty$ is linear. A bound $L\le C\|\Delta\|_\infty$ at the vertices extends to convex combinations by the triangle inequality. This handles even a vertex where both sides vanish. All coordinates in the check are integers or rational numbers.

## 4. Reaching zero by extending the moving arc

The restriction $d\ge0$ can be dropped if the horizontal separation $s$ stays positive. For $a,b\ge0$ and **either sign** of $d$ the four sides have respective coordinate bounds $s,s+a,s+a+b,s+b$. For $Q-B$ the sum of its two coordinates is $2s+a+b$. For $P-U$ the imaginary coordinate minus the real coordinate has the same value. Thus every distance is at least $s$ when $s>0$. This is [horizontal_margin](../SquarePeg/FreeHeight.lean).

### A square theorem for extended arcs

Let $\Gamma$ lie in $0\le x\le D$, $y\le H$, and let $\rho$ vanish exactly on $\Gamma$ and be negative outside this region. Take two continuous paths $U(u),B(v)$ in $\Gamma$ on $[0,1]$. Require the following.

* The initial corner test for $B(0)$ along the entire path $U$ has a nonzero relative winding as in section 1.
* $U_x(u)-B_x(v)\ge\eta>0$ for all $u,v$.
* $U_x(0)=D$ and $U_y(0)<B_y(v)$ for every $v$.
* $U_y(1)+\eta>H$ and $B_y(1)+\eta>H$.

**Conclusion.** There is an inscribed square with base $BU$ of length at least $\eta$. Unless a square already occurs at $B(0)$, a single compact connected family of genuine four-contact configurations meets both the starting anchor and zero total overhang. Along the entire family the diagonals stay equal and perpendicular and every mutual distance is at least $\eta$.

**Proof.** Take continuous $a,b\ge0$ on the parameter cube, both zero at $z=0$ and with $a+b>D$ at $z=1$. The equal split $a=b=(D+1)z/2$ suffices. At $u=0$, $Q_x=D+d+b>D$. At $u=1$, $Q_y=U_y(1)+s+a>H$. At $v=1$, $P_y=B_y(1)+s+b>H$. At $z=1$ the width $s+a+b$ exceeds $D$. The initial face thus has the prescribed nonzero circulation and, unless it already gives a square at $z=0$, every initial root is interior to that face. The only remaining exit is $z=0$. Apply the joined-family theorem with one motion constant on the initial face and the other traversing the cube. The resulting compact connected set reaches $z=0$, hence $a=b=0$. The positive separation estimate rules out collapse. Lean verifies [Extended.continuation and Extended.square](../SquarePeg/ExtendedContacts.lean).

A useful way to retain the winding input is to extend $J$ beyond its upper endpoint through marks strictly above $B_0$ when $B_0$ lies on the left support. On that added portion $(P_0)_x<0$, so the change of the lift relative to the cut gains zero. This is an application of the initial winding hypothesis.

For the nonagon take $U$ through $V_2,V_3,V_4,V_5,V_6$ and $B$ through $V_0,V_8,V_7$. The extra edge of $U$ has height at least 6. Here $\eta=11$ works, $H=30$, the lower endpoint has height $-27$ and the upper endpoints have heights 30 and 27. The inequalities hold on the entire paths by affinity. The extended square theorem applies even though every square misses the original $J$.

### Joining the lower motion to the square

There is also a two-sided consequence on paper of the formalized joining lemma. Keep the preceding upper motion for $0\le v\le1$, with $B(0)=B_0$ on the left support. Add a continuous lower motion on $-1\le v\le0$ with $B_y(-1)$ no higher than any $U$. On the lower part require $s\ge\eta$ only where $d\ge0$, decreasing $\eta$ in this bound alone if necessary. Denote the smaller of the two separation constants by $\eta_0>0$. Also require $U_y(1)+\eta_0>H$, automatic when $U(1)$ is highest. Use $a=b=Tz/2$ for $T>D$.

If there is no square in this extended product with $d\ge0$, one compact connected set of four true contacts contains a lower horizontal base, a base at the shared support, an upper horizontal base and an exact square. Every pairwise distance is at least $\eta_0$.

To prove this, apply [join_motions](../SquarePeg/TwoMotions.lean) to the two parameter halves with common level function
$
 g_*=\max(d,v).
$
The parameter $v$ appears here only for its sign. On the lower half active zeros have $d\ge0$ and hence $s\ge\eta_0$. On the upper half $s\ge\eta$ throughout. At the shared face $P_x=d-a\ge0$, so $d\ge a$. A shared zero has $a>0$ by the exclusion at $d\ge0$. All such zeros are interior and have $g_*>0$. Their circulation is the one computed in the extended theorem.

On the lower half the bottom parameter $z=0$ is excluded by hypothesis. At $u=0$ we have $Q_x=D+d+b>D$ since $z>0$. At $u=1$, $Q_y=U_y(1)+s+a>H$. The large expansion face is excluded by width, and the final lower anchor has $d\le0$. Thus all lower exits are in $\{v\le0,d=0\}$. On the upper half the earlier proof leaves only $\{v\ge0,z=0\}$. Both exit sets are closed. The joined-family theorem forces one compact connected set reaching them both. The upper square has $d<0$ and $v>0$. The set crosses the shared face where $d>0$. The function $\max(d,-v)$ is positive there and negative at the square, so it vanishes somewhere on the upper side, necessarily with $v>0$ and $d=0$.

For this example the lower line gives $s\ge U_x+5U_y/7\ge75/7$ whenever $d\ge0$, and $U(1)$ is highest. For a square with $d\ge0$ and $U$ on the added edge, $Q$ would be higher and at least as far right as $U$. This is impossible since $12x+y\le366$ on the nonagon with equality on that edge. Squares for $U$ in the old arc were already excluded. The explicit path below verifies the stronger path statement directly.

### Exact path through both motions

We can go further on this curve. The following table gives a single path with $a=b$ from the lower horizontal exit to the square. Each four-digit entry names the edges of $U,B,P,Q$ in that order. Each fraction is the parameter on its edge. Between consecutive rows interpolate **the four points** linearly. At an edge change use the same vertex as the end of one edge and the start of the next.

| Stage | Edges | $U$ | $B$ | $P$ | $Q$ |
|---|---|---:|---:|---:|---:|
| Lower exit | 2084 | 58/75 | 11/25 | 1/250 | 3/5 |
| 1 | 2084 | 341/441 | 323/735 | 0 | 88/147 |
| 2 | 2074 | 313/347 | 102/347 | 229/347 | 1 |
| 3 | 2075 | 1 | 1989/8600 | 953/1720 | 153/1720 |
| 4 | 3075 | 1 | 573/8600 | 521/1720 | 441/1720 |
| Shared anchor | 4075 | 191/956 | 0 | 139/956 | 441/956 |
| Upper exit | 4875 | 3/5 | 287/2200 | 14/55 | 259/440 |
| 7 | 4875 | 631/956 | 0 | 259/956 | 581/956 |
| End of J | 4775 | 1 | 503/568 | 47/568 | 513/568 |
| 9 | 5775 | 235/2753 | 2232/2753 | 0 | 2746/2753 |
| Square | 5765 | 2857/33809 | 25947/33809 | 30740/33809 | 32431/33809 |

The [exact path certificate](../tests/test_joined_path.py) checks that each pair of consecutive placements of each mark lies on a common edge. Both displacement equations and the condition $a=b$ are affine. The inequality $s\ge359/25>14$ holds at every row, hence throughout the interpolation. The preceding margin theorem therefore keeps all six distances greater than 14. The height difference $d$ is zero at the lower and upper exits, positive between them and negative afterward. At the next-to-last stage $U$ is already on $K$ beyond the end of $J$. The final segment decreases $a=b$ linearly from $3069/2753$ to zero. The midpoint difference $(-a,0)$ vanishes at the last row.

Total overhang rises and falls on this path. It is $52/25$ at the lower exit, $132/239$ at the shared anchor and $533/110$ at the upper exit. The path reaches the square by continuing through a temporary increase. The general theorem gives a connected set under its hypotheses. This explicit path and its larger distance bound are specific to this polygon.

## 5. Removing even the exact diagonal constraint

Let $U\in J$ and take $B,P,Q$ anywhere on the nonagon. With no diagonal condition, put
$$
 H=\max(\|P-P_0\|_\infty,\|Q-Q_0\|_\infty).
$$
The [exact error check](../tests/test_gap_errors.py) gives the sharp bound
$$
 \|U-B\|_\infty\le C H,\qquad C=\frac{7855}{88}.
$$
Equality occurs at $U=E_4(201/1036)$, $B=V_0$, $P=E_7(173/1036)$, $Q=E_5(471/1036)$ with the four coordinate errors $(-h,-h,h,h)$ and $h=66/259$.

To check the bound, append a real variable $H$ bounded below by the eight signed coordinate errors. The resulting polyhedron has only an upward recession ray. For each signed base coordinate the linear objective given by that coordinate minus $CH$ decreases along the ray, so checking vertices suffices. At $H=0$ the preceding diagonal result forces $U=B$. At a positive vertex with $m$ free edge parameters, $m+1$ independent error constraints are tight. They involve distinct coordinates since $H>0$, hence $m\le3$. Fix all remaining parameters at edge endpoints, equate the active coordinates up to relative signs, and solve by exact determinants. This enumerates all cases, including ties, with duplicate endpoint labels merged.

### Stability under perturbation

Let $f(X)=X+h(X)$ with $\|h(X)-h(Y)\|_\infty\le\epsilon\|X-Y\|_\infty$ on the curve. If the four images form an exact square in this order, the first original error is
$$
 P-P_0=i(h(U)-h(B))-(h(P)-h(B)).
$$
The other error has the same formula with $h(Q)-h(U)$ in the last term. Since $\|P-B\|_\infty,\|Q-U\|_\infty\le H+\|U-B\|_\infty$, we have
$$
 H\le\epsilon(H+2\|U-B\|_\infty)\le\epsilon(1+2C)H.
$$
Thus $\epsilon(1+2C)<1$ forces $H=0$ and $U=B$. [CornerStability.obstruction](../SquarePeg/CornerStability.lean) proves this implication in Lean given the error bound. For this polygon $\epsilon\le1/180$ suffices. Such a displacement is injective after adding the identity, so it preserves the Jordan property. No square of the new curve can touch $f(J)$. This part asserts stability of the exclusion, without assuming the new curve keeps the same support geometry.

## 6. Recovering a square on the complementary arc

This is a paper argument using the Brouwer fixed point theorem, with its matrix arithmetic checked exactly. It gives a sufficient condition that can be tested elsewhere on a curve even when the initial support product fails.

Let four affine paths $U(t_1),B(t_2),P(t_3),Q(t_4)$ be given on $[0,1]$. Form the four real coordinates of
$$
 E(t)=(P-B-i(U-B),\ Q-U-i(U-B))=M(t-t_*).
$$
Assume $M$ is invertible and $t_*$ is in the open unit cube. Replace the four reference paths by actual continuous arcs, each within $\delta$ in each coordinate at matching parameter values. The new error is $E(t)+e(t)$ with $\|e(t)\|_\infty\le4\delta$, by inspecting the four terms in each coordinate. Define $r_i=4\delta\sum_j|(M^{-1})_{ij}|$.

**Four-arc criterion.** If $r_i\le\min(t_{*,i},1-t_{*,i})$ for each $i$, the map $t\mapsto t_*-M^{-1}e(t)$ is a continuous self-map of the box $\prod_i[t_{*,i}-r_i,t_{*,i}+r_i]$. Its fixed point is an actual zero. Only the portions of the paths on this box are needed. If the two base marks stay apart there, the four actual points form a nondegenerate square. No derivatives, monotonicity or shape conditions on the rest of the curve enter.

For the nonagon take the paths $(E_5,E_5,E_7,E_6)$, so the first two parameters are independent on the same edge. Here
$$
 t_*=\frac{(32431,2857,25947,30740)}{33809},
 \quad M=\begin{pmatrix}
 24&-22&5&0\\2&-26&-27&0\\26&-24&0&-23\\-22&-2&0&-3
 \end{pmatrix}.
$$
The absolute row sums of $M^{-1}$ are $(4914,8949,10609,9709)/101427$. At $\delta=1/5$ the four radii fit strictly within the unit cube and
$$
 24(t_{*,1}-r_1-t_{*,2}-r_2)-2/5>17.
$$
This bounds the actual vertical difference $U_y-B_y$ from below. The [inverse and radius test](../tests/test_gap_errors.py) checks every equality and inequality used here. The base points and both other marks are interior to $K$. On the unperturbed polygon the square is given exactly by $t_*$. On any Jordan curve with these three portions within the stated tolerance, a square of side greater than 17 still exists there.

In particular, under the $1/180$ displacement of section 5, the oscillation of each coordinate of $h$ is at most $65/180$ since the original coordinate diameter is 65. After one translation by the midranges the coordinate errors are at most $65/360<1/5$. Thus for this entire class every square misses the deformed $J$ and a square persists on the deformed $K$.

## 7. Transferring the winding test to the other arc

This paper argument uses the [restricted acute-mark parity argument](../research/2026-12-16-c4-support-winding.md) for the **paired odd jump**. A single unspecified nonzero jump does not give this parity. Normalize $B_0=0$ and let $V$ be the exterior pocket bounded by $J$ and the missing support segment $E$. Let $\Omega$ be the bounded Jordan domain of $\Gamma$, and $c=\min_{Z\in J}Z_x>0$. Assume no square touches $J$.

Under these assumptions at least one of the following happens.

1. A square has three genuine vertices $0,U,Q$ on $K$ and its fourth vertex $P$ in $V\cup E^\circ$.
2. For some sign $\sigma=\pm1$, a mark $Q$ in the open arc $J$ satisfies
$
 P=(1+\sigma i)Q/2\in V,\qquad U=(1-\sigma i)Q/2\in K^\circ.
$
In the second case the ratio of largest to smallest distance of $J$ from the origin exceeds $\sqrt2$, its angular span exceeds $\pi/4$ and its vertical span exceeds $c$. Failure of **any one** of these strict inequalities forces the first alternative.

**Proof.** In the two original orientations count, modulo two, right triangles with acute marks $X\in J$ and $Y=\pm iX\in\Gamma$ and opposite prediction $X+Y\in\Omega$. The paired jump makes the sum odd. Terms with both marks in $J$ cancel by exchanging the acute marks and reversing the sign. For nondiscrete intersections this is the local mod-two degree of the two real equations $Y=\pm iX$ on the product of parameter arcs. The contact sets with both marks on $J$ are compactly isolated. Either mark on the support line would put the sum outside the open domain, and a boundary value of the sum at a contact would give a square touching $J$. A local Jordan collar eliminates the parameter of the tested mark and identifies the count with the scalar crossing degree, as in the linked proof. The same calculation works with the acute marks exchanged.

Thus for some $\sigma$, on one branch of $K$ running from zero to an endpoint of $E$, there is odd crossing degree for
$
 P=\sigma iU\in J,\qquad Q=U+P\in\Omega.
$
The branch endpoints do not contribute. Replace the first defining function by that of the pocket and consider $G(U)=(\rho_V(P),\rho_\Omega(Q))$ with both functions positive inside. At zero the first coordinate is negative. At the other end $P\in\overline V$ implies $Q_x\ge D+c$. Both endpoint readings avoid the closed first quadrant.

A zero with $P\in J$ would give a square touching $J$ since $P_x\ge c$. A zero with $P\in E^\circ$ forces $U_x=0$ and $Q_x=D$. Both $U,Q$ then lie on $K$, giving alternative 1. Otherwise the positive vertical ray count of $G$ stays odd. On $E$ the sum cannot be inside, and locally along $J^\circ$ the two defining functions have the same zero set with reversed signs. Reversal does not affect mod-two degree.

The endpoint conditions now give an odd count on the positive horizontal ray. In particular $P\in V$ and $Q\in\Gamma$ somewhere on this branch. If $Q\in K$ this is alternative 1. Otherwise $Q\in J^\circ$, and solving the two linear equations gives alternative 2. In the latter case $|Q|=\sqrt2|P|$, the angular difference is $\pi/4$, and $|Q_y-P_y|=P_x>c$. The extrema of height and polar angle on $\overline V$ occur on $J$ since their extrema on the straight segment can be taken at its ends. The minimum radius also occurs on $J$, as moving slightly left from an interior point of $E$ enters $V$ and decreases radius. The interior location of $P$ makes the span inequalities strict.

The first alternative gives three genuine vertices separated at scale at least $c$. It still requires a way to return the fourth vertex to $\Gamma$ while retaining the other three.

## 8. What remains for the general conjecture

The [rectangle continuation](../research/2026-12-28-defect-sweep/rectangle-motions.md) and [tilted expansion](../research/2026-12-28-defect-sweep/tilted-expansion.md) are additional paper results. The former uses displacements relative to the base vector $w=U-B$, with dimensionless coefficients, so the fixed-coordinate minimum in section 3 does not apply to its parameter $r$. It gives a common family including centered rectangles and equal perpendicular diagonal pairs under its stated hypotheses. The two conditions can still occur at different members. The latter handles both signs of small tilt and the entire split interval in the earlier horizontal construction.

The polygon rules out every argument that would deduce a square touching $J$ from these local support data alone. The next issue is global. If there is no square touching $J$, one needs a reason why the complementary arc must contain a square, or a contradiction to the assumption of no square on the entire curve. The extended-arc theorem and four-arc criterion provide a way to certify such a square when the local geometry permits it. The missing geometric step is to obtain separated extended arcs with the required winding and terminal heights, or to handle the cases where every extension loses one of those conditions. The general conjecture remains unresolved by these results.
