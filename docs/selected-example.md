# A positive local branch with uniformly positive excess

December 30, 2026

This tests an attempted shortcut in [the selected visits](selected-visits.md).
The same continuous family of marked triangles realizes two opposite
quarter-circle visits, a diagonal visit and a full band of observer
angles on one common interval. Its root on every side slice in the
displayed range has local degree $+1$. The diagonal excess stays above
15 in these coordinates. The example lacks the continuation from
the 216° seed, the arbitrarily low end and the maximizing configuration
of the clipping. It makes no assertion about other triangles or squares
on this curve.

## 1. One polygon and a varying triangle

Let $h=1/200$, $d=3-ht$. Use
$$
 B=(-1,t-d),\quad X=(-2,t),\quad C=(-1,t+d),\quad
 A=(-1-d,t),\quad Y=(0,t),\quad Q=(-1+d,t).
$$
Use subscripts $-,+$ for evaluation at $t=-2.9,2.9$. Follow this list
in order and close the polygon.
$$
 B_-, B_+, X_-, X_+, C_-, C_+, A_-, A_+, (-15,12), (0,12),
$$
$$
 (0,-9), (4,-9), (4,14), (-16,14), (-16,-10), (-1,-10).
$$
The two joins between $x=-2,-1$ are strictly ordered at both
ends. The join $C_+A_-$ runs above the upper one, since its
height at $x=-2$ is greater than 2.9. It meets the line of the
apex edge only at $A_-$. The remaining outer edges are disjoint
from the inner ones except at the indicated joins. The polygon
is simple and positive, with the interior to the right of the
descending edge at $x=0$.

Use $|t|\le2.88$ so the four marks lie strictly inside their edges.
Then $C-A=i(B-A)$, $s=\sqrt2d$, $Q=B+C-A$ is interior, and the
two fractions on $AQ$ are $\ell=(d-1)/(2d)$ and $\mu=(d+1)/(2d)$.
The open segment from $Y$ to $Q$ is interior. In particular
$$
 |Q-Y|=d-1>1.98,\qquad E_Y(B,C)=2(d^2-1)>15.
$$
For the extra collinear mark take $T=(-(12-t)/d,12)$ on the
top edge. Then $Y,C,T$ lie on a line in that spatial order.

The [winding labels](angle-seed.md#1-the-slice) can be checked
at $t=0$. The $BC$ and $CA$ chord loops lie to the left of $Q$.
The first misses $A$ by horizontal separation, and the second
lies to the left of $B$, touching its vertical line only above it.
The chord $BA$ and the triangle $BCA$ both miss $Q$, so adding
the three oriented chord loops gives winding one at $Q$. At $C$
the $AB$ loop has index zero. For example a rightward ray from
$C$ crosses the descending and ascending edges with opposite signs.
These integer indices persist since each opposite point stays off
the return chord and off the corresponding boundary arc.

For clarity, write $\eta=\arctan((d+1)/(d-1))$. At zero the turns
about $B,C,X$ along $A\to Y$ are respectively $-\eta,\eta-360,-180$.
These follow by lifting the successive directions at $A,A_+$,
$(-15,12),(0,12),Y$ with each step smaller than 180 in magnitude.
The endpoint residues and simplicity extend the formulas to every
$t$. Continuing by $YQ$ gives $W_B=90$, $W_C=270$, $W_X=180$.
About $Y$, the whole earlier arc through $A$ lies to the left,
giving the ordered readings of $B,X,C,A$ relative to $A$ as
$135-\eta,0,\eta-135,0$. On the upper edge the point $T$ has
the same reading as $C$.

## 2. Local orientation

Use increasing physical heights $b,c,x$ on the edges of $B,C,X$.
For the [joint map](joint-degree.md#1-which-degree-is-being-compared)
$(F,s-s_0,H)$ the inside normal at $A$ is $(-1,h)/\sqrt{1+h^2}$.
The first two rows in $b,c$ are
$$
 \frac{(-1+h,1+h)}{2\sqrt{1+h^2}},\qquad
 \frac{(-1,1)}{\sqrt2}.
$$
Both $x$ derivatives vanish and $H_x=2d$. Hence the determinant is
$2dh/\sqrt{2(1+h^2)}>0$. The positive change from the normalized
marker parameter to height does not change this sign. This assigns
the degree of an isolated root in a small neighborhood at each side.
It gives no total degree on the original capped slice.

## 3. Five visits and a rectangle

Use the interval $I=\{(0,y):|y|\le0.03\}$. On the descending edge
the quarter-circle hits have heights $t\pm\sqrt{d^2-1}$, the two
open sides $CQ,BQ$ meet it at heights $t\pm(d-1)$, and $Y$ has
height $t$. Each function starts below $-0.03$ and ends above $0.03$.
The upper quarter hit precedes $Y$ and the lower one follows it.
The readings $V=225$ and $U=135$ there can be computed using
$YQ$ from the interior and the left half-plane for the earlier
marks. At a fixed $R=(0,y)$ the right-angle equation is exactly
$(y-t)^2=d^2-1$. The two signs are separated by an open interval
containing the unique equal-distance solution $t=y$.

Indeed put $z=y-t$. At $R$ the diagonal reading is
$$
 g_R=180+\arctan(z/2)+\arctan(z/(d-1)).
$$
The formula uses the directions $(-2,-z)$ and $(d-1,-z)$,
calibrated at $z=0$ by the earlier arc and the interior direction
to the right. It is continuous in $(t,y)$ and strictly decreasing
in $t$ for fixed $y$, since $d-1>h|z|$. Uniformly on $I$ it starts
above 270 and ends below 90. Thus the inverse image of the
rectangle $I\times[90,270]$ maps homeomorphically onto the
rectangle, by strict monotonicity, compactness and continuity.
Even continuous simultaneous targets on this set have a coincidence
by the fixed point theorem. The equality $g_R=180$ still gives
$E_R>15$.

## 4. Adding a limiting gap and a nearest cut

Optionally change only the disk of radius $0.1$ at $Z=(0,7)$.
Starting at its top, travel clockwise on its circumference to
direction $-45$ in degrees and radially inward to $Z$. Leave along
$$
 Z+r e_{-90+f(r)},\quad
 f(r)=360-(315-r)\sin^2(\log(0.1/r)),\quad 0<r\le0.1 ,
$$
where $e$ uses degrees and the sine uses radians. Radius is strictly
increasing on the outgoing arc and $45<f(r)\le360$, so the
replacement is embedded, ends at the disk bottom and leaves the
limiting gap $(-90,-45)$. Every closed inner subsector near zero
is interior by the orientation of the incoming segment. The change
preserves the turns since the modified arc is homotopic relative
to endpoints in a disk avoiding all the displayed observers and
predictions used to take those turns.

The point $S=(0,0.5)$ remains nearest to $(6.5\tan(10°),0.5)$.
Its open tangent disk lies in the strip $0<x<4$ and misses the
modification. The center direction from $Z$ is $-80°$. The interval
$I$ is after $S$ and before the first subsequent radius doubling
about $Z$. This one nearest cut still does not supply the full
clipping hypotheses.

[Regression tests](../tests/test_selected_visits.py) check polygon
simplicity, sampled windings and turns, local orientation and the
angle and circle identities used in the proof.
