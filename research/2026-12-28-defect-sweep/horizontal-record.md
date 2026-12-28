# Horizontal bases forced by a jump at one support gap

December 28, 2026. Conditional paper proof. The input is a single relative winding of a two-corner signed-distance test. The argument below neither derives that winding nor assumes that its parity agrees with a midpoint degree. It does not require regularity of the curve, a transverse intersection or a finite collection of contacts.

## 1. Input and conclusion

Let $\Gamma$ be a Jordan curve in $0\le x\le D$ with $D>0$. Write $\Omega$ for its bounded complementary component and $\rho$ for signed distance, positive on $\Omega$. Let $A_-=(D,a_-)$ and $A_+=(D,a_+)$ with $a_-<a_+$, and write $E=[A_-,A_+]$. Assume the open segment misses $\Gamma$. Let $J$ be the closed arc between the endpoints whose open arc satisfies $0<x<D$, and $K$ the complementary closed arc, containing $B_0=(0,0)$.

For $B=(b,c)$ and $U=(x,y)$ write
$$
 s=x-b,\qquad \delta=c-y,\qquad
 P=B+i(U-B)=(b+\delta,c+s),\qquad
 Q=U+i(U-B)=(x+\delta,y+s),
$$
and $F(B,U)=(\rho(P),\rho(Q))$. For distinct $B,U$ a zero completes a square with vertices $B,U,Q,P$ in that order.

**Jump input.** The phase of $F(B_0,U)$ along $J$ is defined and has nonzero relative winding across the positive real ray. Equivalently, for a real lift of its angle, the endpoint values lie in different translates by $2\pi$ of the interval $(0,2\pi)$. At $U=A_\pm$ the phase actually avoids the entire closed first quadrant. If $y<0$ then $Q_x>D$, if $y>0$ then $P_x<0$, and if $y=0$ the two predictions are on supporting lines with at least one strictly negative residual. Consequently the same nonzero jump holds for every cut through the closed first quadrant. One source of a jump input is the side test in the repository's December 16 note on the two orders of a side on a support gap, after choosing coordinates and the order of the test appropriately.

**Conclusion.** Either $\Gamma$ inscribes a nondegenerate square, or there are disjoint compact subarcs $K_0\subseteq K$ and $J_*\subseteq J$, and a compact connected family $H\subseteq K_0\times J_*$ on which
$$
 \delta=0,\qquad \rho(P)\ge0,\qquad \rho(Q)\ge0.
$$
The family meets both $\rho(P)=0$ and $\rho(Q)=0$. In the square-free case the other residual is strictly positive at either type of hit. All its bases are horizontal, the sign of $s$ is constant, and
$$
 |s|\ge\operatorname{dist}(K_0,J_*)>0.
$$
For every continuous $k:H\to(0,\infty)$ some member has $\rho(Q)=k\rho(P)>0$. In particular the same family works for every such request. Section 5 gives an additional range of tilted bases.

Assume from now on that $\Gamma$ has no square. In fact the proof after the jump only uses absence of a zero of $F$ on the final product of disjoint arcs.

## 2. The pocket and the lower supporting line

Both $J\cup E$ and $K\cup E$ are Jordan curves. Denote their open bounded domains by $V_J$ and $V_K$. Both are in $0<x<D$, since either open half-plane outside the strip connects to infinity and the domains are open. In a sufficiently small disk about a point of $E^\circ$, both domains contain the open half-disk on the side $x<D$. Indeed the disk meets the two boundaries only along the straight segment, the opposite half lies outside, and the chosen boundary point belongs to the closure of each domain.

The connected arc $K^\circ$ avoids $J\cup E$ and contains $B_0$, so it is exterior to $J\cup E$. Thus $V_J$ misses $K\cup E$, and the common half-disk gives $V_J\subseteq V_K$. Taking closures and using disjointness from the boundary gives $J^\circ\subset V_K$. In particular no point of $J^\circ$ minimizes height on $\Gamma$, because $K\cup E$ is contained in the closed half-plane above the minimum and $V_K$ is open.

Also $V_J$ lies outside $\overline\Omega$. It misses $\Gamma$ and connects through $E^\circ$ to $x>D$ in the complement of $\Gamma$. Consequently, from any $Z\in\overline\Omega$ whose height is strictly between $a_-$ and $a_+$, the horizontal segment to $(D,Z_y)$ meets $J$ at a point of depth $D-x$ at most $D-Z_x$. Indeed $Z_x<D$ since the open segment $E^\circ$ misses $\overline\Omega$. Traversing left from the supporting line one first enters $V_J$ and must leave it through $J$ by the time one reaches $Z$. The depth inequality is strict if $Z\notin J$, in particular for $Z\in K^\circ$ or $Z\in\Omega$. This argument makes no assertion of uniqueness or continuity of a first exit.

## 3. Choosing disjoint arcs, including a bottom corner shared with the gap

There is a strict first-quadrant hit at $B_0$ by the jump. Such a hit requires $\delta=-y>0$ since $P_x=\delta$, so the minimum height is negative and $B_0$ is not a minimizer.

If some global height minimizer $C$ lies in $K^\circ$, take $K_0$ to be the subarc of $K$ from $B_0$ to $C$, and $J_*=J$. These arcs are disjoint. Otherwise the unique global minimum is $C=A_-$ by section 2. Take $K_0$ from $B_0$ to $A_-$ in $K$. We will shorten $J$ near $A_-$.

For this case use depth and relative height, writing
$$
 u=D-b,\quad v=D-x,\quad h=c-a_-,\quad d=y-a_- .
$$
Thus $\delta=h-d$, $s=u-v$, and the depth and relative height of $Q$ are
$$
                    (v-\delta,\ d+u-v).
$$
Fix $0<e<a_+-a_-$. For every sufficiently small $t>0$, choose $U_t\in J$ maximizing $d$ among points with $v\le t$ and $d\le e$, breaking ties by **minimum** $v$. The set is compact and contains points of $J^\circ$ arbitrarily near $A_-$, with strictly positive $d$. Hence $d_t>0$. As $t\downarrow0$, any limiting point has depth zero and relative height at most $e$, so $U_t\to A_-$ and $d_t\to0$.

We claim that for all sufficiently small $t$, no $B\in K_0$ at $U=U_t$ has both $\delta\ge0$ and $Q\in\overline\Omega$. Otherwise along a sequence $t\downarrow0$ we would have $0\le\delta\le v_t$ by the supporting line. Then $h=d_t+\delta\to0$, forcing $B\to A_-$ by uniqueness of the minimum. In particular $0<d_t\le h<e$, and the relative height $d_t+u-v_t$ tends to zero.

The horizontal segment from $B$ toward $E$ gives a point of $J$ at relative height $h$ and depth strictly smaller than $u$. Here $B\notin J$ because its height is strictly between the two endpoint heights. If $u\le v_t$ this new point contradicts maximality when $h>d_t$ and the tie rule when $h=d_t$. Thus $u>v_t$. But now $Q$ has relative height strictly above $d_t$ and below $e$, with depth at most $v_t$. The segment from $Q$ toward $E$ gives a point of $J$ of this greater height and depth at most $v_t$. Even a hit at $Q$ itself suffices. This contradicts the record.

Fix such a small $t$ and take $J_*$ from $U_t$ to $A_+$ in $J$. This can be done preserving the initial jump. In fact on an entire neighborhood of $A_-$ in $J$ we have $Q_x=x-y>D$ at $B_0$ since $a_-<0$. The removed initial subarc lies in this neighborhood for small $t$, by the homeomorphism from a closed interval to $J$. It contributes no crossing of the closed first quadrant. Now $K_0$ and $J_*$ are compact and disjoint in both cases.

## 4. Degree on a rectangle and the common family

Parametrize $R=K_0\times J_*$ by a closed rectangle, with first parameter from $B_0$ to $C$ and second parameter in the direction of $A_+$. There is a continuous real lift $\alpha$ of the phase of $F$ on $R$ because $R$ is contractible and the two arcs are disjoint. Choose an integer $m$ such that, for all $0<\theta<\pi/2$, the two endpoint values of $\alpha(B_0,U)-\theta-2\pi m$ have opposite strict signs. The jump supplies such an $m$ for one angle, and the endpoint exclusion keeps those signs for all angles.

Allow any continuous $\theta:R\to(0,\pi/2)$. Consider
$$
                   (f,g)=(\alpha-\theta-2\pi m,\ \delta).
$$
On the initial edge $B=B_0$, every zero of $f$ has $g>0$ since $P$ is strictly inside. On each edge at an original endpoint of $J$, a zero of $f$ requires $Q_x=D+\delta<D$, hence $g<0$. On a shortened edge $U=U_t$, the record argument gives the same strict sign. Finally at $B=C$ we have $\delta\le0$, with equality only if $U$ is a global height minimizer. Such a $U$ must be an endpoint of $J$ and cannot have $Q$ strictly inside when $\delta=0$. Hence every zero of $f$ on the terminal edge has $g<0$.

The degree of $(f,g)$ at zero on $R$ is therefore $+1$ or $-1$. Indeed on the oriented boundary all crossings of the positive vertical ray belong to the initial edge. Their net signed contribution is one up to sign by the opposite endpoint signs of $f$. For a direct verification without transversality, approximate the boundary map by a polygonal one with no vertex on the vertical axis. The original map has a positive distance from zero there, and the strict signs on the compact zero sets of $f$ persist for sufficiently close approximations, as do the endpoint signs. Thus polygonal crossings off the initial edge miss the ray, and on that edge left-to-right and right-to-left crossings cancel except for one. The straight homotopy avoids zero. This proves the degree assertion and gives a horizontal hit for every continuous angle request.

To obtain one common component set
$$
 X=\{(B,U)\in R:\ \delta=0,\quad
               2\pi m\le\alpha\le 2\pi m+\pi/2\}.
$$
It is compact and intersects every graph $\alpha=2\pi m+\theta$ as above. If no component meets both extreme levels, there is a clopen partition into two compact pieces, each missing one of the levels. Here one uses that components equal quasicomponents in compact metric spaces. For each point of the lower level, finitely many clopen neighborhoods can be intersected to separate it from the compact upper level. A finite union of these intersections covers the compact lower level while avoiding the upper one.

On the piece missing the upper level choose a constant request strictly above its maximum lifted angle minus $2\pi m$ and below $\pi/2$. On the piece missing the lower level choose a constant request strictly below its minimum lifted angle minus $2\pi m$ and above zero. These constants extend to a continuous request on $R$ by interpolating with distances to the two compact pieces. If a level is absent altogether one constant already suffices. The resulting request has no hit in $X$, contradicting the degree. Thus some component $H$ meets both extreme levels.

On $H$, the continuous function $\rho(Q)-k\rho(P)$ has opposite signs at those two levels for any continuous $k:H\to(0,\infty)$. A zero on $H$ has both residuals positive by square exclusion. The sign and size statements about $s$ follow from connectedness and disjointness of the compact arcs.

## 5. A range of directions with the same size protection

Fix $0<\eta<\pi/4$. There is $L>0$ such that one compact connected family of actual bases in $R$ realizes all pairs
$$
  \frac{\delta}{|s|}=\lambda\in[0,L],
  \qquad \alpha-2\pi m=\theta\in[\eta,\pi/2-\eta]
$$
jointly. On the family $s$ has one fixed sign and both predictions are strictly inside.

Indeed on the compact initial locus with lifted angle in this interval we have $\delta>0$ and $s=x>0$. Choose $L$ below the minimum of $\delta/|s|$ there. Replace $g$ by $\delta-\lambda|s|$ in section 4. Nothing changes in the boundary signs, so the degree remains nonzero for each constant pair of parameters in the rectangle. The zero set in the product of $R$ and this parameter rectangle is compact. On any clopen subset of it the localized degree is locally constant in the parameters by excision and homotopy invariance. To see this, isolate its fiber at one parameter by an open subset of the interior of $R$ whose closure avoids the other part of that fiber. Compactness preserves the isolation and absence of boundary zeros at nearby parameters. An empty fiber stays empty locally by compactness. The parameter rectangle is connected, so a clopen piece with nonzero degree meets every fiber.

There is a component projecting onto the entire parameter rectangle. Otherwise each component misses a compact fiber and hence has a clopen neighborhood missing that fiber, by the same quasicomponent argument. A finite subcover and clopen refinement then give a finite partition with every piece missing some fiber, contrary to additivity of the nonzero degree. Project this component to $R$. The equations preclude $s=0$, since then $\delta=0$ would force $B=U$. The sign of $s$ is therefore fixed. The length bound is still $|U-B|\ge\operatorname{dist}(K_0,J_*)$.

If no point of the minimum-$x$ support lies above $B_0$, the initial bound on $\delta$ holds even for the closed angle interval $[0,\pi/2]$. Indeed $\delta=0$ there would force $P=(0,x)$ to lie on $\Gamma$, with $x>0$. One can then keep $L$ fixed while taking $\eta\downarrow0$. A Hausdorff subsequential limit of the compact connected families in the product with the parameter rectangle is connected, satisfies the equations and covers the entire closed parameter rectangle, by compactness and continuity. This extra support condition is unnecessary for the horizontal conclusion in section 4.

## 6. Remaining step

The two axis hits on $H$ give genuine right isosceles triangles of a common horizontal orientation. The boundary corner switches from $P$ to $Q$ through placements with both predictions inside. Continuity alone allows that switch without a simultaneous zero. A further argument would have to use the geometry of this same curve to force both boundary conditions together, or supply another way to reach a square.
