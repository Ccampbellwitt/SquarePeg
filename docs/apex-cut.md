# The shrinking point lies between the apex and the first mark

December 30, 2026

**Paper deduction.** Assume the contact-free [marked return](record-return.md)
at a limiting gap $(0,45)$ about $Z=0$, with incoming and outgoing
limiting angles $[45,\alpha]$ and $[\beta,360]$ in degrees. Suppose
$\alpha<135$. Choose the barriers as in [the outgoing exit
argument](chord-sweep.md#7-excluding-incoming-exits-by-placing-the-outgoing-barrier),
so each late clipping reaches $C=D^+$. Use the same connected lift,
including the collinear mark $T$ of [the two-visit proof](record-return.md#3-the-earlier-arc-at-an-arbitrary-outgoing-observer).

Then on this clipping some positive-side configuration satisfies
$$
 Z\in(A,X],\qquad W_Z=180,\qquad C\le D^+<T<Y.
$$
Here $(A,X]$ is a straight segment and the inequalities denote
boundary order. This uses the original $X$ even when $\beta=45$.
If $B$ is incoming at the outgoing encounter, in particular if
$\beta>45$, then $B<Z<C$ at the incidence. If $B$ is outgoing
there, the argument below keeps $B$ outgoing on the selected piece.

## 1. A connected piece with large angle at zero

Use $B<X<C<A<T<Y$ in the local cut, $C-A=i(B-A)$,
$Q=B+C-A$, $X=A+\ell(Q-A)$ and $Y=A+\mu(Q-A)$ with
$0<\ell<\mu<1$. All $o(1)$ errors refer to shrinking clippings.
The [moving sector bounds](diagonal-fibers.md#3-moving-the-interior-sector)
put earlier readings at $Z$ in $[45-o(1),360+o(1)]$ and later ones
in $[-315-o(1),o(1)]$. The apex cannot equal $Z$, since then
$B,C$ would both be incoming and differ by a right angle, impossible
for $\alpha<135$ on late pieces. Thus $A,Y$ are outgoing throughout
by the encounter and connectedness. Write
$$
 a=\Theta_Z(A),\qquad y=\Theta_Z(Y)+360,\qquad
 \Delta=a+360-y .
$$
At the outgoing encounter $A/s\to1$, $Q/s\to i$ and
$\liminf\ell\ge1/2$ by [nearest equality](outgoing-limit.md).
Consequently $a=o(1)$ and $y=\eta+o(1)$, where
$\eta=\arctan(\mu/(1-\mu))$. Here $\Delta\ge270-o(1)$ and
$W_Z=270+o(1)$ by the [crosscut calculation](outgoing-limit.md#4-which-side-of-the-domain-contains-the-prediction).

At the [chord hit obtained by approaching zero inside the gap](chord-sweep.md#5-bringing-the-shrinking-point-onto-the-marked-diagonal)
we have $A=tsu$, $B=-(1-t)su$, $|u|=1$, $0<t\le1$, with
$a\in[-135-e/2,e/2]$ for a fixed small angular margin $e$.
Now $Y=(t-\mu-i\mu)su$, so its angle is $a-\chi$ with
$0<\chi<135$. This is its outgoing representative, since it
lies strictly above $-270-e/2$ and at most $e/2$, excluding all
other translates in the outgoing range. Thus $\Delta<135$ there.

The component of $\Delta\ge180$ through the outgoing encounter
reaches $\Delta=180$ by compact clopen separation from that level.
Otherwise a clopen neighborhood in the closed subset missing the
level would also be clopen in the whole clipping, excluding the
chord hit. On this component $180\le\Delta<360$ and
$$
 \sin\Delta=\frac{\mu |Q|}{|Y|}\sin W_Z .
$$
At $\Delta=180$, zero is in $(A,Y)$, hence $W_Z$ is 180 modulo
360. Everywhere else the sine is negative. Continuity from the
encounter forces $180\le W_Z<360$ on this entire component.
Consequently $B$ cannot hit $Z$, since $W_B=90$.

## 2. Locating the original mark

If $X=Z$ anywhere on the component then $W_Z=180$ by the original
label. Otherwise set $x=\Theta_Z(X)$ for incoming $X$ and
$x=\Theta_Z(X)+360$ for outgoing $X$. This is continuous and lies
between $45-o(1)$ and $360+o(1)$. At the encounter
$x=\arctan(\ell/(1-\ell))+o(1)$, so $y-x$ lies between $-o(1)$
and $45+o(1)$. Moreover
$$
 \det(X,Y)=(\mu-\ell)\det(A,Q)\ge0
$$
by the bound on $W_Z$. The sign of the sine and connectedness
give $0\le y-x\le180$ throughout. At $\Delta=180$ we have
$y=a+180$. If $X$ were on the ray of $A$, its representative
would be $a+360$ because $-135-o(1)\le a\le o(1)$. This would
give $y-x=-180$. Thus $X$ is on the ray of $Y$, so $Z\in(A,X)$.

At either incidence write $Z=A+\lambda(Q-A)$, $0<\lambda\le\ell$.
Put $p=135-\arctan(\lambda/(1-\lambda))\in(45,135)$. The
directions of $B,C$ are $a+p,a-p$ modulo 360 and
$|B|=|C|\in[s/\sqrt2,s]$. To fix the representative for $B$,
use $b=\Theta_Z(B)$ for incoming $B$ and add 360 for outgoing
$B$. Put $\omega=360-W_Z$. In
$B=((1+i)A+(1-i)Q)/2$, the two summands have directions
$a+45$ and $a+\omega-45$ modulo 360. Their span is at most 90.
The continuous representative between these two values agrees with
$b$ at the encounter, hence everywhere on the component. Therefore
$b=a+p\ge45-o(1)$ at the incidence, so $a\ge-90-o(1)$ and
$a-p$ lies in $[-225-o(1),-45+o(1)]$. Thus $C$ is outgoing
by $\alpha<135$. If $B$ was incoming at the encounter it remains
so. When $B$ started outgoing, the relation $b=a+p$ concerns
its direction and does not place it on the incoming arm.

## 3. The collinear mark stays after the cut

Let $v=A-C$, $u=1-\mu+i\mu$ and write
$$
 Y=C+uv,\qquad T=C-\nu uv,\qquad \nu>0,\qquad
 \zeta=\arg(1+\nu u)\in(0,\eta).
$$
At the nearest $A$ witness on the whole lift, $C$ is earlier
and $T$ later, so $\Theta_A(T)-\Theta_A(C)=\zeta-360$ by
the sector bounds. This persists by connectedness. The defining
level of $T$ gives $\Theta_C(T)-\Theta_C(A)=\eta-180$.
The positive triple $C,A,T$ now gives
$$
 \Theta_T(C)-\Theta_T(A)=\eta-\zeta .
$$

On the component of §1, $45-o(1)\le y\le180+o(1)$ and
$y-180\le a\le o(1)$. Since $v$ points 45° above $A-Y$,
the positive sum $A+(-Y)$ gives a representative
$\tau=\arg v\in[y-135,a+45]\subset[-90-o(1),45+o(1)]$.
Suppose $T=D^+$ along arbitrarily late pieces. Then $T$ points
near zero degrees. The directions of $A-T$ and $C-T$ are
$\tau+\zeta$ and $\tau+\eta$, both in $[-90-o(1),135+o(1)]$.

The earlier reading of $A$ at this nearest point requires either
$\tau+\zeta\ge45-o(1)$ or $\tau+\zeta\le o(1)$, passing to a
subsequence. In the first case $A=T+(A-T)$ and $a\in[-135-o(1),o(1)]$
force $|A-T|=o(|T|)$. Otherwise the sum has limiting direction
strictly between 0 and 180. But the open nearest disk at $T$ has
radius comparable with $|T|$ and inward normal tending to 90°.
A displacement this short in $[45-o(1),135+o(1)]$ enters that
disk, impossible for $A$.

In the second case $\Theta_T(A)=360+\tau+\zeta$, so
$\Theta_T(C)=360+\tau+\eta$ and $\tau+\eta\le o(1)$.
Then $Y=T+(1+\nu)uv$ has direction in $[-90-o(1),o(1)]$,
contradicting the range of $y$. Thus $T$ never meets $D^+$.
At the encounter $T>A>C=D^+$, proving the claimed order throughout.

This is an incidence on a diagonal. Since $\lambda\le\ell<\mu<1$,
the prediction is still strictly beyond $Y$ under the contact-free
hypothesis. Forcing $Q$ to meet the curve remains open.
