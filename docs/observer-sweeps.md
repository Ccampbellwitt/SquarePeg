# Why earlier equal-radius pairs alone do not force contact

December 30, 2026

The [two-visit test](record-return.md) requires two opposite turns
at earlier pairs equidistant from the observer. Here is a single
positive Jordan curve on which **every nonzero outgoing observer**
sees both turns and a large clockwise pair. Even a fixed earlier
cut can retain the witnesses on certain later intervals. The example
says nothing about the signed degree of the triangles, the marked
positions $X,A,T$, or the existence of a contact-free continuation.

## 1. A thin strip with deep radial folds

Use degrees and write $e_\theta$ for the unit vector at angle
$\theta$. For $s\le0$ put $h=10^{-6}$ and let $f$ be linear between
the knots $s=-kh$, taking values 360 for even $k$ and 45 for odd
$k$. Define
$$
 z(s,v)=e^s e_{f(s)+(1+v)\epsilon(s)},\qquad
 \epsilon(s)=0.05e^s,\qquad 0\le v\le2.
$$
The strip is injective. The modulus determines $s$ and the small
angular interval then determines $v$.

Follow $v=0$ from $s=-\infty$ to $s=0$, with the following
detours. For every integer $j\ge1$ set $b_j=-2\cdot4^{j-1}$.
Replace the edge from $(b_j,0)$ to $(b_j+h,0)$ in strip coordinates
by the successive straight segments through
$$
 (b_j,1),\ (-4^j,1),\ (-4^j,2),\ (b_j+h,2),\ (b_j+h,0).
$$
The detours have disjoint horizontal ranges and avoid the remaining
baseline except at the joins. They accumulate only at zero in the
plane. The excursion ratios $\exp(b_j+4^j)$ tend to infinity.
Adjoin zero and close the outgoing arc by the short counterclockwise
unit-circle arc from $0.05$ to 45 and the radial segment at 45 back
to zero. The strip angles lie strictly between 45 and 405, so there
is no crossing of the radial segment. The orientation is positive by
the unit-circle arc. The incoming limiting direction is 45 and
the outgoing limiting directions are exactly $[45,360]$.
Every closed subsector of $(0,45)$ is eventually clear. Its near-zero
part is interior, since the 20° ray reaches the closing circular arc
without meeting either arm.

## 2. Both orders at the same observer

Normalize any nonzero outgoing observer $R$ to 1 by a direct
similarity. Write $\phi\in[45,360.15]$ for its original direction
in strip coordinates. Put $\omega=10$ for $65\le\phi\le340$ and
$\omega=75$ otherwise. Both windows of half-width 1 about
$\phi\pm\omega$, reduced modulo a full turn, lie strictly inside
the angular range of every complete baseline sweep. This holds
even in the two end ranges by reduction modulo 360.

In the normalized radial interval $[0.949,0.951]$ there are at
least five consecutive earlier complete baseline sweeps with no
detour between them. Indeed the logarithmic width exceeds $0.002$,
each sweep uses $10^{-6}$, and removing a single seam of length
$h$ suffices since distinct seams are spaced at least 6 apart.
These baseline parameters precede the observer even if it lies
on a detour, since their logarithmic radii are below its own and
we take complete unremoved baseline edges. The same reasoning
applies in $[a-10^{-4},a+10^{-4}]$ below, of logarithmic width
greater than $2\cdot10^{-4}$. On each edge the angular coordinate
is strictly monotone, since the added derivative is at most $0.05$.

Set $d=|1-0.95e_\omega|$. At the two offsets
$\omega-1,\omega+1$ the reference distance at radius $0.95$ is
respectively below and above $d$, with margins greater than $0.013$
for both values of $\omega$. Changing the radius by at most $0.001$
preserves the signs. Thus each sweep supplies an exact point at
distance $d$ from 1 on either chosen side. Each such point subtends
more than 49° from the inward direction, since
$$
 \arctan\frac{0.949\sin(\omega-1)}{1-0.949\cos(\omega+1)}>49.
$$
All of the intervening arc stays in the open unit disk, fixing the
real lift at 1. Choose alternate sides on five successive sweeps.
The observed variation exceeds 392°. In particular a clockwise
pair has drop greater than 98° and, in the original units,
$$
 E_R(U,V)>-2 d^2\cos(98)\,|R|^2>0.008 |R|^2.
$$

For an exact counterclockwise quarter turn put
$a=1/(\cos\omega+\sin\omega)$. Then
$1+i(a e_\omega-1)=a e_{-\omega}$. Use two consecutive complete
earlier baseline sweeps in the second radial interval. On the first
let $U$ traverse offsets $\omega\pm0.25$, and set $V=1+i(U-1)$.
Throughout, $|V-a e_{-\omega}|<0.004$, so its angle is within 1°
of $-\omega$. The second sweep has a continuous radius at that angle.
At the two endpoints with reference radius $a$,
$$
 |1+i(a e_{\omega\pm0.25}-1)|^2-a^2
 =2-2a(\sin(\omega\pm0.25)+\cos(\omega\pm0.25))
$$
has opposite signs and magnitude greater than $0.005$. Both radial
perturbations together change the squared comparison by less than
$0.001$, by the difference of squares and the bound $|V|<1$.
An exact hit follows by continuity. The ordered pair $U,V$ is
equidistant from 1 and the real turn is $+90$ since both sweeps
and the intervening arc lie in the open unit disk.

## 3. Even an earlier cut can retain the witnesses

Fix a detour and put the cut at $(-4^j,2)$. On the forward leg
$v=2$ take any compact interval of observers with radii strictly
between $e^{-4^j}$ and $2e^{-4^j}$. Both witness bands of §2
are then on baseline edges before the detour, hence before the cut.
Thus even for pairs restricted to that earlier interval the
supremum of the excess has a strictly positive lower bound over
these observers.

### The cut is an outgoing nearest barrier

For all sufficiently large $j$, the chosen cut $S$ is even a nearest
point on the entire curve to a center on the fixed interior ray 10°.
Indeed set $s_*=-4^j$, $r=e^{s_*}$, $\delta=0.15r$ degrees.
The knot is an even knot, so $S=r e_\delta$. Take the center
$O=r e_{10}/\cos(10-\delta)$, in the interior by the same ray
argument as in §1. Its distance to $S$ is $r\tan(10-\delta)$.
The origin and all points of radius at least $3r$ are strictly
farther away by the triangle inequality.

At a point of radius $w r$, $0<w\le3$, and angle $a$, the difference
of squared distances to $O$, divided by $r^2$, is
$$
 (w-1)^2+2w\left(1-\frac{\cos(a-10)}{\cos(10-\delta)}\right).
$$
The incoming ray has $a=45$. On the outgoing strip, if
$|\log w|<h/2$, then $f(s_*+\log w)=360-315|\log w|/h$.
The angular perturbation is at most $0.15r w$, so $45\le a\le
360+\delta$, using $w-1\le2|\log w|$ in this range.
Over this interval the cosine in the numerator is maximal at
$360+\delta$, proving nonnegativity.

Otherwise the enlarged angular interval is $[45,360+0.45r]$.
The increase in the maximal cosine is at most $r$, using the
unit Lipschitz bound in radians. The displayed expression is at
least $(1-e^{-h/2})^2-12r>0$ for late $j$. This proves nearestness.
The entire earlier outgoing arc has radius at most $e^{b_j}$,
so an incoming barrier of much larger radius can be chosen first.
For example use radius $e^{-4^j/3}$ on the incoming ray with the
orthogonal projection of a center on the 35° ray. The outgoing
angles at comparable radii stay farther from 35° than the incoming
ray, and all larger radii above three times the barrier radius
are irrelevant by distance.

Thus the geometric tests can fail even with nearest barriers and
a prescribed cut before the first doubling. The construction does
not verify the paired triangle equations at either visit or the
continuing component. It obstructs a deduction using only the gap,
folds and earlier pairs, leaving the
[fixed-cut test for the actual visits](record-return.md#freeze-a-cut-before-choosing-the-observers)
available.

The [numerical margins](../tests/test_record_return.py) check the
two window choices and both endpoint comparisons. The existence of
exact hits uses the intermediate value argument above.
