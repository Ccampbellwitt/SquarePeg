# The predicted corner seen from a first support record

December 30, 2026

**Conditional paper result.** Keep the [marked return](record-return.md)
at a limiting gap of 45° about $Z=0$, with incoming directions
$[45,\alpha]$ in degrees. The following argument uses continuation
from arbitrarily low configurations to an apex visit on the same
connected piece. Positive local degree at a family of isolated
slice roots does not supply these witnesses.

## 1. A sweep by the actual predictions

Assume $\alpha<225$. Fix a normal with angle $\phi$ strictly
between $\alpha+90$ and 315. Measure height in this direction and
take $R$ to be the first outgoing hit of a sufficiently small
positive height. Such heights occur by the
[outgoing direction theorem](outgoing-limit.md).
All earlier local points lie strictly below that height, including
the entire local incoming arm except that $Z$ itself has height
zero. Rotate the normal to point right. Put
$\delta=\arg(R-Z)\in(-90,90)$ in this frame.

For every sufficiently small $\epsilon>0$, a compact connected
set of actual selected configurations, all with $A\le R$ in
parameter order, has $Q-R$ directions covering
$$
 [-135,180+\delta-\epsilon] .                                \tag{1}
$$
Here $C-A=i(B-A)$, $Q=B+C-A$ is interior and $B<X<C<A$.
The lifted interval can be longer than a full turn.

Indeed take the [apex sweep](record-return.md#3-the-earlier-arc-at-an-arbitrary-outgoing-observer)
with low point chosen sufficiently near $Z$ after fixing $R$.
On the clipping take the connected component of $A\le R$
through the low point. It reaches $A=R$. Otherwise by compact
clopen separation there is a relatively clopen neighborhood of
that component in the closed subset missing the equality set.
This would be clopen in the entire clipping and omit the apex
visit. Denote the resulting compact connected component by $K$.

On $K$, $B,X,C$ precede $R$. The ordinary angle
$F_R(C)=\arg(C-R)\in(90,270)$ comes from a single lift
on the entire earlier local arc. Therefore
$$
 q=F_R(C)-V_R,\qquad V_R=\Theta_R(C)-\Theta_R(Q)
$$
is a continuous real lift of the direction of $Q-R$.
At the low point $C,Q\to Z$ and $V_R\to0$ by continuity away
from $R$, so $q\to180+\delta$. At the visit $A=R$, the earlier
half-plane and the quarter turn give
$$
 B-R=(-b,c),\qquad C-R=(-c,-b),\qquad b,c>0.
$$
Here $V_R=405$ by the [apex reading](side-observers.md).
Consequently $-225<q<-135$. This proves the crossing of (1).
For a connected set confined to (1), apply
[across_observers](../SquarePeg/ReturnBand.lean) to $q$ minus
the linearly parametrized angle, then project to configurations.
The strict endpoint signs hold uniformly for all targets.

## 2. A test on the later boundary arc

Set $d=\min_K |Q-R|$ and take $M\ge\max_K|Q-R|$. Under
interiority $d>0$. There can be no continuous path avoiding
the predictions from radius below $d$ to radius above $M$
about $R$ whose real directions stay in (1). Indeed on the product
of $K$ and the path interval apply the same crossing lemma to
$q$ minus the path angle. A connected set of coincidences covers
the path interval. On this set the radii must agree somewhere.
In particular this test applies to the boundary and to the exterior.

If $\delta>45$, every boundary departure from $R$ reaching
beyond $M$ must have angular oscillation at least
$\delta-45-\epsilon$ about $R$. Otherwise a single translation
by a multiple of 360 puts the full lifted range in (1).
A path starting at $R$ is tested by taking a short initial part
off, starting the test at a positive radius below $d$.

There is a bound for $M$ independent of the low choice when
$\alpha<135$. In the original gap frame fix $e>0$ with
$\alpha+45+2e<180$. Write
$$
 H_R=\max_{U\in\Gamma[Z,R]}|U|,\qquad
 M_R=\big(1+\max(3,\sec((\alpha+45+2e)/2))\big) H_R .
$$
Take the trapping chart sufficiently small. The apex cannot be
$Z$ since that would require two incoming marks a right angle
apart. Hence $A$ is outgoing on $K$ by connectedness and the
visit to $R$. Thus $|A|\le H_R$. If $C$ is outgoing or zero,
$|Q|\le |C|+|A-C|\le3H_R$. If $C$ is incoming then so is $B$.
The two summands of $A=((1-i)B+(1+i)C)/2$ lie in the common
cone $[-e,\alpha+45+e]$. Projecting on its bisector gives
$$
 |Q|\le (|B|+|C|)/\sqrt2\le
    |A|\sec((\alpha+45+2e)/2).
$$
This proves that one can take $M=M_R$ and let $\epsilon$
decrease to zero in the oscillation bound.

More concretely, suppose $\alpha<135$, $\delta>0$, and points
of greater height occur arbitrarily soon after $R$. Then before
the later boundary passes beyond radius $M_R$ it must meet
one of the rays **at $-135$ or 180** from $R$ in the normal frame.
Choose (1) to include $[-135,180]$. Start at an arbitrarily
near higher point with angle in $(-90,90)$ and radius below $d$.
If neither ray is met, the lift stays in that window until the
first exit, contradicting the path test. If necessary take a limit of first exits to radii decreasing
to $M_R$ from above, keeping the starting higher point fixed.
The later arm reaches beyond $M_R$ for late records since
$H_R\to0$. The immediate higher-point condition fails at most
at countably many first heights, as otherwise the height is
a local maximum value, the maximum over some rational endpoint
interval containing the record in its interior.

## 3. Nearest observers without a supporting half-plane

There is a second version for a fixed sufficiently near outgoing
nearest mark $R$ in the original gap frame, whenever the apex
sweeps it from the low end as in §1. This includes $\alpha<360$.
With small margin $e$ the [moving sector bounds](diagonal-fibers.md#3-moving-the-interior-sector)
give $45-e<\Theta_R(C)<360+e$ on $K$. Use $q=\Theta_R(C)-V_R$.
The low value tends to $\Theta_R(Z)=180+o(1)$, with the last error
small for sufficiently late $R$ because its direction tends to zero.
At the apex the upper bound is $-45+e$. Thus one obtains the same
sweep and path obstruction with the interval
$$
 [-45+2e,180-2e].
$$
For the narrower interval $[-45+2e,45-2e]$ even a sequence of
such visits on different low choices at the same fixed $R$
cannot collapse to side zero. Otherwise take a common limit
$A=B=C=Q=U$. If $U\ne R$, continuity gives $V_R\to0$ in
contradiction to $V_R\ge e$. If $U=R$, these configurations
of the original continuing family give a shrinking end at $R$.
That contradicts [the gap bound](nearest-winding.md), since
the open tangent disk at a nearest point leaves every strictly
interior direction of a semicircle free near that point.

The argument constrains the predictions and subsequent boundary
motion on the original continuation. The radius $d$ need not
stay positive as $R$ itself approaches $Z$. A later arc can
still leave the specified angular window without meeting a
prediction. Fourth contact remains open.
