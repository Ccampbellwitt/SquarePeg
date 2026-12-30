# Two right angles and a band of diagonal readings

December 30, 2026

**Conditional paper result.** On the [original clipped family](record-return.md)
at a limiting 45° gap, fix the outgoing interval $I$ before choosing
the low point. Every observer $R\in I$ sees two selected triangles,
at possibly different configurations, for which
$$
 (B-R)\cdot(C-R)=0,\qquad s\ge d_0>0 .
$$
The imbalance $J_R=|B-R|^2-|C-R|^2$ has opposite signs at these two
visits. There is also a single connected set on which the position of
$R$ and the lifted angle from $Q-R$ to $X-R$ range jointly over
$I\times[90,270]$. The selected triangle and its original mark $X$
are retained in each case.

The two right angles can belong to separate components of the
right-angle locus. [An example](selected-example.md) realizes this
obstruction on a positive local branch. Forcing an arbitrarily small
imbalance on the right-angle locus, or arbitrarily small excess at
the selected diagonal visits, remains open.

## 1. A mark beyond the observation interval

Use [the fixed cut and the five marks](record-return.md#freeze-a-cut-before-choosing-the-observers)
and the lifts there. In the local parameter order
$$
 B<X<C<A<Y,\qquad X=A+\ell(Q-A),\qquad Y=A+\mu(Q-A),\qquad
 0<\ell<\mu<1 .
$$
We have $C-A=i(B-A)$, $s=|A-C|>0$, $Q=B+C-A$ interior.
Write $\delta=\arctan(\ell/(1-\ell))$, $\eta=\arctan(\mu/(1-\mu))$.
Use degrees. With the [disk lift](angle-observer.md), write
$U_R,V_R,W_R,g_R$ for the readings of $B,C,A,X$ at $R$ minus the
reading of $Q$, respectively, and $G_R=\Theta_C(R)-\Theta_C(Q)$.
These are real differences, including their whole turns.

Write $S=D^+$, $p=|S|$ with $Z=0$. The compact outgoing interval $I$
is strictly between $S$ and the first subsequent point of radius
$2p$. Let $L$ be the compact earlier local arc through $S$ containing
$B,X,C$ and put $d_0=\operatorname{dist}(I,L)>0$. Choose sufficiently
late barriers and then a sufficiently low configuration. We can use
$m=\max|C|>4p$ and the bound $|R|\le m$ on every arc $C\to S$.
We can take the low marks arbitrarily close to $Z$ with these barriers
fixed. These are [clipping estimates](interior-excursion.md#3-two-barriers-at-different-radii).

At a maximizing configuration rotate so $C_*=m>0$. The
[return quadrant](return-sector.md) gives
$a=\Theta_{C_*}(A_*)\in(45,270)$ with the stated normalization there.
Fix one number for the entire clipping,
$$
 \tau=\max(90,270-a),\qquad \theta=\tau-270\in[-180,-45).
$$
Use the [fan between $A$ and $Y$](record-return.md#2-every-point-of-the-returning-arc-is-a-second-diagonal-mark).
The scalar test $\min(V_R-180,G_R-\tau)$ starts positive at $A$
and ends negative at $Y$. Its terms cannot vanish together. At the
nearest $C$ witness every hit $V_R=180$ here has $G_R=0$.
Thus a compact connected lift covering the clipping supplies
$$
 A<H<Y,\qquad V_H>180,\qquad G_H=\tau .
$$
At the star the direction of $H-C_*$ is $a+\theta\in[0,90)$,
so $|H|>m$. Since $H$ follows $C_*$, the two radius bounds place
it strictly after the entire interval $I$.

## 2. The real reading at H

We claim $V_H>270$ and $g_H>270$ on this lift.
Individually normalize the triangles by a direct similarity so
$$
 C=0,\quad A=1,\quad Q=i,\quad B=1+i,\quad
 X=1-\ell+i\ell,\quad H=\rho e^{i\theta},\qquad \rho>0.
$$
Here $\operatorname{Im}H\le0$, so the principal argument of
$1-i/H$ has magnitude below 90. Its negative is the residue of $V_H$.
As $V_H>180$, we have $V_H>270$.

For the second claim put $h=\delta-\theta\in(45,270)$ and
$d=\operatorname{Arg}(1-X/H)$ on the principal branch.
This is continuous and between $0$ and $h-180$ in either order,
by adding the positive real vector 1 to $-X/H$. The known reading
$\Theta_C(X)-\Theta_C(A)=\delta$ gives
$\Theta_C(X)-\Theta_C(H)=h$. We need the precise equality
$$
 \Theta_X(H)=\Theta_X(C)+180-h+d.                         \tag{1}
$$
The vectors give it modulo 360. To fix the integer, use a nearest
$X$ witness. Such a witness exists just as for $Y$ in
[the calibration argument](record-return.md#1-retain-the-second-mark-before-clipping).
At the exit $X/s=(1-\ell)+i\ell+o(1)$ in the gap frame,
uniformly separated from zero, while the low $X$ is arbitrarily near
zero. Its projection therefore passes a nearest mark on one arm.

Use the local [earlier, later and domain ranges](diagonal-fibers.md#3-moving-the-interior-sector)
there with small margin $e$. The equality $W_X=180$ gives
$-135-e<\Theta_X(A)<e$. The positive triple $X,C,A$ gives
$\Theta_X(C)=\Theta_X(A)-135+\delta$ since
$\Theta_A(C)-\Theta_A(X)=45$. The right hand side of (1)
lies between $\Theta_X(C)$ and $\Theta_X(A)+45+\theta$,
both in $(-270-e,e)$. The actual later reading lies in
$(-315-e,e)$. No other translate is possible. This proves (1)
throughout the lift by connectedness.

The triple $X,C,H$ now yields $\Theta_H(X)-\Theta_H(C)=d$, so
$g_H=V_H+d>135$. Also $\operatorname{Re}H+\operatorname{Im}H\le0$,
hence $H$ is strictly outside the disk of diameter $AQ$ and on the
$C$ side of its line. It is outside the smaller disk of diameter
$XQ$ as well. The angle from $Q-H$ to $X-H$ is clockwise and
strictly acute. Its residue in $(270,360)$ and the real lower bound
prove $g_H>270$.

## 3. Two exact right angles

On the arc $H\to Y$ lift $V_R-225$ and on the arc $Y\to$ the remote
supporting cut lift $U_R-135$. Each changes from positive to negative.
Indeed $V_Y=45+\eta$, $U_Y=315-\eta$, and the remote reading is
uniformly close to zero. Apply the [scalar lift](../SquarePeg/DiagonalFibers.lean)
successively, so one compact connected set retains both hits and
projects onto the entire previous lift. Denote them by $R_C,R_B$.

In the normalized frame the inscribed angle theorem puts $R_C$ on
the open quarter circle from $C$ to $Q$ and $R_B$ on the open
quarter circle from $Q$ to $B$, both on the circle of diameter $BC$.
For instance the short arc $CQ$ gives residue 225, the other arc 45.
For $BQ$ the short arc gives 135, the other 315. The parameter order is
$$
 H<R_C<Y<R_B .
$$
Both hits are local by the diameter bound. At the low configuration
the whole circle shrinks into a neighborhood of $Z$ disjoint from
the arc from $S$ to the cut. At the star both hits follow $H$ and
are beyond $I$. Each projection covers $I$. For either choice one can
keep a compact connected set of pairs with this mark in $I$ covering
$I$ by applying [across_observers](../SquarePeg/ReturnBand.lean)
to its parameter minus the prescribed parameter. The other mark is
retained but need not be in $I$.

For $R$ at either hit,
$$
 |B-R|^2+|C-R|^2=2s^2,\quad
 J_{R_C}>0,\quad J_{R_B}<0,\qquad
 |J_R|=2|R-A||R-Q| .                                      \tag{2}
$$
Indeed relative to the common midpoint, take $A,Q$ at $(-r,0),(r,0)$
and $B,C$ at $(0,-r),(0,r)$. For $R=(u,v)$ on the circle the two
sides of the last equality are $4r|v|$. On the $Q$ semicircle
$|R-A|\ge s$. At $R\in I$ both distances to $B,C$ are at least
$d_0$, so $s\ge d_0$ and $|R-Q|\le |J_R|/(2d_0)$.

For an arbitrary observer put $D_R=|B-R|^2+|C-R|^2-2s^2$.
There is a useful common identity
$$
 D_R^2+J_R^2=4|R-A|^2|R-Q|^2.                             \tag{3}
$$
Indeed $D_R=2(u^2+v^2-r^2)$ and $J_R=4rv$. Expanding gives (3).
At a diagonal visit $J_Y=0$ and $D_Y=-E_Y$. At a right angle
$D_R=0$. These are two ways of eliminating one of the two errors.
[Lean source](../SquarePeg/ReturnSector.lean) gives the identity in
physical coordinates as **observer_residual** and the connected
right-angle criterion as **quarter_contact**.

Thus a sequence of these right-angle visits with $|J_R|\to0$ on
the fixed interval forces a square by compactness. The same follows
from a connected subset of the closed $Q$ semicircle incidences over
$I$ meeting both signs, by the intermediate value theorem.
Connectedness before imposing the circle equation does not suffice.

## 4. Simultaneous control of the observer and angle

Parametrize the arc from $H$ to the remote cut by $t\in[0,1]$ on
the connected lift $K$. Write $R=R(k,t)$. Both $g_R$ and the boundary
parameter of $R$ are continuous. At the starting mark $g_R>270$,
and at the cut $g_R<90$ by the small size of $X,Q$.

Prescribe **any** continuous target angle in $[90,270]$ and
any continuous target boundary parameter in $I$ on the product
$K\times[0,1]$. Lift the difference between $g_R$ and the target
angle. It has opposite strict endpoint signs. At equality, $\cos g_R\le0$,
so $R$ belongs to the closed disk of diameter $XQ$. At the low
configuration this puts $R$ before $S$. At the star every observer on
the parametrized arc is beyond $I$. On the connected lift covering
both witnesses the actual parameter must therefore meet its target.

These simultaneous coincidences localize to one compact connected set
inside the prescribed rectangle. Indeed take the closed inverse image
of the rectangle and use [ForceComponent.component](../SquarePeg/ForceComponent.lean)
with equality of the two coordinates as the closed relation. Constant
targets prove surjectivity. The [Lean source](../SquarePeg/ReturnBand.lean)
for **observer_rectangle** gives this abstract argument after affine
rescaling of the coordinates to $[0,1]$. There is no assumption of
connected fibers or of a continuous section.

One can additionally impose a real reading of $A$ on this set.
Modify the angular targets to equal 180 whenever $R$ is at or before
$S$, interpolating linearly in boundary parameter back to the given
targets before $I$. Each angular lift meets $R=S$. At that coincidence
$S\in(X,Q)$, so the two earlier marks $A,X$ are on the same ray
and have identical readings by the nearest sector bound. Throughout
the closed disk of diameter $XQ$ away from the endpoints, the vectors
$A-R,X-R$ have positive dot product since
$(X-R)\cdot(Q-R)\le0$ and $A-X$ is a positive multiple of $X-Q$.
Thus the closed equality
$$
 W_R-g_R=\operatorname{Arg}\big((A-R)/(X-R)\big)
$$
persists on each lift. Include it in the closed set before localization.
At every central hit we obtain $W_R=g_R=180$ and $R\in(X,Q)$.
This is a second diagonal mark for the same selected triangle. The
previously retained $Y$ need not equal this mark.

The side is bounded below since $d_0\le|R-X|\le |X-Q|\le\sqrt2s$.
Reapply the argument with the narrower target band $[135,225]$.
On this new connected set one even has $s>d_0$. In fact put
$$
 B'=B+\ell(C-A),\qquad C'=C+\ell(B-A),\qquad s'=(1-\ell)s.
$$
Expanding in the normalized frame of §2 gives, also in physical units,
$$
 (s'^2-|B'-R|^2)+i(s'^2-|C'-R|^2)
       =(1+i)(R-X)\overline{(Q-R)} .
$$
The argument on the right is $g_R-135$ modulo 360. Both coordinates
are nonnegative. The smaller disks about $B',C'$ lie in the original
disks of radius $s$ about $B,C$ and are internally tangent at $Q$.
Since $R\ne Q$, both original distances are strictly below $s$.
On the two angular edges the smaller disk equalities hold separately.
Their simultaneous equality would require $R=X$ or $R=Q$.

## 5. How far back the middle mark has to be

Keep the [collinear mark](record-return.md#3-the-earlier-arc-at-an-arbitrary-outgoing-observer)
$T$ on the original lift. At every preassigned $Y\in I$ we have
$C<A<T<Y$ in parameter order and $C\in(T,Y)$ spatially.
The arc $C\to Y$ is contained in the closed disk of radius $m$
by §1. Also $|A-C|=s\ge d_0/\sqrt2$.

There is a uniform $\sigma>0$ with $|T-C|\ge\sigma$ on these visits.
Minimize the endpoint distance over ordered triples of the fixed
compact local parameter interval whose first two images are at
least $d_0/\sqrt2$ apart. If the endpoints agreed, injectivity and
order would force all three parameters equal. Now write
$C=(1-\lambda)T+\lambda Y$. Since $\lambda\ge\sigma/(m+2p)$,
$$
 m-|C|\ge\lambda(m-2p)\ge\sigma/3 .
$$
This estimate holds across different low choices for the same barriers.
It separates the diagonal visits from the maximizing middle mark.
It gives no upper bound tending to zero for $|Y-Q|$.

### Review record

Four assignments combined the ten research roles. The lead developed
the quarter-circle lifts and checked the rectangular test and example.
The degree and connectivity assignment developed the simultaneous
moving tests. The independent geometry assignment treated the
[shrinking point](apex-cut.md). The obstruction assignment produced
the local example and the middle-mark estimate and separately checked
the real angle in §2 and the identities in §§3–4. The full rotation of
independent reviewers and a reconstruction of the upstream hypotheses
did not run. The geometry above and the comparison with the original
joint degree are paper arguments. The abstract Lean result takes
the inequalities as inputs.
