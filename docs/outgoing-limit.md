# The outgoing arm alone covers at least 270°

December 30, 2026

**Paper theorem.** Use the common positively supported seed and the surviving local order $B<X<C<A$ of [the marked continuation](diagonal-fibers.md). Suppose that the same component returns without contact at $Z=0$ with a limiting gap of exactly 45°. Rotate the gap to $(0,45)$, keeping the positive orientation. Then the outgoing arm alone has every limiting direction from 90° through 360°, including both endpoints.

The result uses the full crossing, including a maximum attained by its middle projection. Positive local degrees of many separated pieces do not supply this input. In particular the [separated quadrant example](nested-quadrant.md) has outgoing limiting direction zero only. It cannot be the required continuation at this end.

## 1. What an outgoing encounter forces

Let $E^+$ be the unit limiting directions of the outgoing arm at zero. This set is compact and connected. It is the nested intersection of the closures of the direction images of initial punctured parameter intervals. The outgoing arm approaches direction zero by the [two-arm assignment](nearest-winding.md#2-placing-an-interior-center-for-the-swept-arm). Thus, writing zero as 360, $E^+=[\beta,360]$ for some $45\le\beta\le360$, since it avoids the open gap. The incoming arm approaches direction 45.

Use [the two unequal nearest barriers and clipping](interior-excursion.md#3-two-barriers-at-different-radii) on the original lifted crossings. We can make the entire outgoing subarc $ZD^+$ have radius below any prescribed positive fraction of $p_-=|D^-|$, by choosing the outgoing barrier after the incoming one. The clipping argument still applies for any fraction below $1/2$. We retain the low bound $|V_R|<10$ for all boundary observers of radius at least $p_+=|D^+|$, and the [270° fan](interior-excursion.md#2-a-whole-interval-of-directions-on-one-boundary-arc) obtained before clipping. Every sufficiently late clipping reaches at least one nearest barrier as $C$. All sides tend to zero.

Suppose a subsequence reaches $C=D^+$. At that hit the [nearest-point equality estimate](turning-sectors.md#3-how-far-into-the-45-gap-the-curve-must-go) and the ordered 45° turn give
$$
 C/s\to0,\qquad A/s\to1,\qquad B/s\to1+i,\qquad Q/s\to i.
$$
Here $s=|A-C|$ and $Q=C+i(A-C)$. The [second diagonal mark](diagonal-fibers.md#5-the-surviving-order-and-the-turns-at-c) gives
$$
 X=A+\ell(Q-A),\qquad Y=A+\mu(Q-A),\qquad
 0<\ell<\mu<1,\qquad \liminf\ell\ge1/2 .
$$
The mark $Y$ comes after $A$, hence after $D^+$ on the outgoing arm. Pass to a subsequence $\mu\to u\in[1/2,1]$. Then $Y/s\to(1-u)+iu\ne0$ has direction in $[45,90]$. Consequently $\beta\le90$. More precisely if $\beta=90$ then $\mu\to1$ and $|Q-Y|/s\to0$ on all such outgoing encounters. No such statement is implied at an arbitrary point of the component.

## 2. What a maximum in the incoming projection forces

Assume for contradiction that $\beta>90$. Choose a closed convex cone with direction interval $[l,r]$ satisfying
$$
 0<l<45<90<r<\beta,\qquad 90<r-l<180.
$$
Let $n_1,n_2$ be the two inward unit normals to its walls. Define
$$
 h(z)=\min(n_1\cdot z,n_2\cdot z).
$$
This is positive in the open cone. It satisfies $h(z)\le |z|$ and $h(z+v)\ge h(z)+h(v)$. The outgoing arm has no sufficiently near nonzero point of this closed cone by compactness of limiting directions.

Choose $0<c<1/2$ so that $h(D^-)>2c p_-$ for all sufficiently late incoming nearest barriers, using their limiting direction 45. Require the whole short outgoing arc $ZD^+$ to lie in radius $c p_-$. By §1 every late clipping now reaches $D^-$ as $C$. Take a maximizing middle mark $C_h$ for $h$ on the clipped piece, so $h(C_h)>2c p_-$. The entire local arc $C_h\to D^+$ satisfies
$$
 h\le h(C_h).
$$
Indeed the $C$ projection is an interval containing $C_h$ and the low mark. Adjoining the tiny low-to-zero arc of radius $o(p_+)$ and the arc $ZD^+$ suffices. In particular $C_h$ precedes $D^+$.

At this maximizing configuration the moving-level test supplies a fan of directions of width 270° measured from $C_h$. For every direction in the open fan there is a boundary observer $W$ after $A_h$ with $V_W>180$ at this configuration. Since the open cone has width strictly larger than 90°, one such direction is strictly inside the cone. Therefore
$$
 h(W)\ge h(C_h)+h(W-C_h)>h(C_h)>2c p_- .
$$
In particular $W$ misses the entire $C$ projection, and $|W|>p_+$. Its reading $V_W=\Theta_W(C)-\Theta_W(Q)$ is continuous on the clipped connected piece and is below 10 at the low configuration. At some configuration $V_W=180$, placing $W$ strictly between $C$ and $Q$. Both tend uniformly to zero, hence $W$ is local. It follows $W$ is after $D^+$ because it follows $C_h$ and exceeds the maximum on the intervening arc. Thus $W$ is an outgoing mark in the forbidden cone, a contradiction.

## 3. A forced ratio for every fixed narrower cone

Suppose $45<\beta\le90$ and there are arbitrarily small clippings
reaching $D^-$, whether or not an outgoing exit also occurs. Fix
$$
 45<r<\beta,\qquad 0<l<\min(r-45,90-r).
$$
Use the cone $[l,r]$ and choose the barriers with its associated
constant $c$ as in §2. At a maximum $C=C_h$ of $h$ write $A,B,X,Q,s$
for the marks and side of that configuration. No direction of the open
fan belongs to the open cone by the argument of §2. Put
$a=\arg(A-C)$ modulo 360. The complement of the fan is the closed
quadrant $[a,a+90]$. Containment gives a representative with
$$
 r-90\le a\le l.
$$
The displacement $B-C$ has direction $a+45$ strictly in the cone with
a uniform margin. Thus $h(B)\ge h(C)+b s$ for some fixed $b>0$.
By the order $B<C$ and the interval projection, $B$ is strictly
before the whole middle projection including $D^-$.

In fact, along these clippings,
$$
 s/|C|\longrightarrow\infty,\qquad
 a\longrightarrow 0,\qquad A/s\longrightarrow 1,\qquad
 B/s\longrightarrow1+i,\qquad Q/s\longrightarrow i .
$$
To see this, the later $A$ is on the arc $C\to D^+$ or is outgoing
beyond it. In either case $h(A)\le h(C)$. The inward normals are
$n_1=(-\sin l,\cos l)$ and $n_2=(\sin r,-\cos r)$.
Since $n_2\cdot(A-C)=s\sin(r-a)>0$, the minimum at $A$ must be the
first functional. Thus
$$
 n_1\cdot A\le h(C)\le n_2\cdot C.                              \tag{1}
$$

Suppose $s/|C|$ has a finite subsequential limit $t\ge0$. Divide by
$|C|$ and denote the limiting points by the same letters. The direction
of $C=(x,y)$ lies in $[45,r]$ by the missing gap, so $0<x\le y$.
We have $A_x\ge x$. If $A_y\ge A_x$ then (1) gives
$$
 (\cos l-\sin l)x\le(\sin r-\cos r)x,
$$
impossible since $l+r<90$. By the gap $A_y\le0$, so $t\sin a\le-y$
using a limit of the chosen angles. Both coordinates of $B$ are
positive since $0<a+45<90$. But
$$
 B_y-B_x=y-x+2t\sin a\le-x-y<0,
$$
putting $B$ strictly in the forbidden gap. This eliminates every finite
$t$, including zero. Since $C/s\to0$, the limit direction $a+45$ of
$B$ must be at least 45°, and the limit direction $a$ of $A$ cannot
be strictly between 0° and 45°. Hence $a\to0$ as claimed.

If the incoming limiting set is smaller than the full 315° interval,
it cannot contain direction zero, by connectedness and its endpoint
45°. Thus $A$ must eventually be outgoing. The mark $X$ is earlier
than $C$, which is incoming since $h(C)>0$. Consequently $X$ is
incoming and $Y$ is outgoing. For limits of $\ell,\mu$ the directions
of $X/s,Y/s$ are those of $(1-\ell)+i\ell,(1-\mu)+i\mu$. It follows
that
$$
 \liminf\ell\ge1/2,\qquad
 \liminf\mu\ge\frac{\sin\beta}{\sin\beta+\cos\beta}.
$$
In particular $\beta=90$ forces $|Q-Y|/s\to0$ on these configurations.

The ratio theorem needs an incoming exit for the chosen cone. It allows
both $s$ and the prediction clearance to vanish. When $\beta=45$,
no closed cone containing the incoming 45° direction strictly inside can
avoid the outgoing limiting set. The full 315° case is still open.

## 4. Which side of the domain contains the prediction

There is a separate restriction at **outgoing** nearest encounters, even
if $\beta=45$. Calibrate the readings of the [moving sector](diagonal-fibers.md#3-moving-the-interior-sector)
at $Z$ and at $C=D^+$. Then
$$
 \Theta_Z(Q)=-270+o(1),\qquad W_Z=270+o(1).                    \tag{2}
$$
In fact $\Theta_Z(C)=o(1)$, $\Theta_C(Z)=180+o(1)$ by the earlier
mark bound, and $\Theta_C(Q)=-270+o(1)$ by the nearest equality
and the earlier and later bounds on $B,A$. The domain bounds at $Z$
permit just two representatives for $Q/s\to i$, namely $90+o(1)$
and $-270+o(1)$.

Join $Z$ to $C$ by the radial segment to the nearest center and the
straight segment from the center to $C$. The interior of this crosscut
is in the open domain by the free ray and nearest disk. The two
segments are noncollinear for late choices. Its diameter is
$O(p_+)=o(s)$. The boundary arc from $Z$ to $C$ closed by the
reversed crosscut is a positive Jordan loop. It has the orientation
of the original disk along the shared boundary arc. About $Q$ the
closing path contributes $o(1)$ to the turn. The [two-observer
identity](angle-observer.md#1-two-functions-of-an-observer) gives
$$
 \Delta_Q(Z,C)=180+\Theta_Z(C)-\Theta_Z(Q)-\Theta_C(Z)+\Theta_C(Q).
$$
Here the identity for arbitrary positively ordered endpoints follows
also by letting the interior argument approach a third point on the
complementary boundary and applying the positive triple identity.
The representative $90+o(1)$ would give winding $-1$, which is
impossible. Thus (2) follows, since $A$ is outgoing with direction zero.

### The signed marker indices on the two arcs

If $\beta>45$, the direction $B/s\to1+i$ makes $B$ incoming.
Along $B\to Z\to C$ use $W_R-180$. Its signs at the three endpoints
are respectively negative, positive and positive by (2) and the
original readings. Consequently the index on $B\to Z$ is $+1$ and
on $Z\to C$ it is zero. The same holds for the determinant selecting
just the zeros with $W_R=180$, by [the sign formula](joint-degree.md#1-which-degree-is-being-compared).
In particular there is an incoming diagonal hit. This computation
uses all selected zeros of that fiber on each arc. A clopen restriction
of a zero-total part may have nonzero index.

## 5. A forced departure on that same clipping

Fix $0<\eta<45$. Within the clipped piece take the connected component
through the outgoing encounter of the closed condition
$$
 C=Z\quad\hbox{or}\quad C\text{ outgoing with }\Theta_Z(C)\ge-45+\eta.
$$
On this component, uniformly along the shrinking sequence,
$$
 |C|/s\to0,\qquad A/s\to1,\qquad B/s\to1+i,\qquad Q/s\to i .    \tag{3}
$$
Thus the maximum $m=\max|C|$ of the original clipping is outside this
component, since the maximum side there is $O(m)$. The component must
meet the level $\Theta_Z(C)=-45+\eta$. In fact it cannot reach
$C=Z$. Its middle projection would then contain the entire arc
$Z\to D^+$, including points at angles near $-90$ by §§1–2. This
contradicts the band condition. To see why the level is attained,
the component is a component
of a closed subset of a compact connected space. If it missed the relative
boundary, clopen separation in the subset from that compact boundary
would give a nontrivial clopen part of the entire clipping. The putative
exit through the end $D^+$ is absent because of the clipping itself.

To prove (3), $A$ is strictly outgoing everywhere on the component.
By (2), $W_Z>180$ at the encounter. This persists. At $C=Z$ it equals
270 by the given middle reading. Else at equality $W_Z=180$ we would
have $Q=-qA$ with $q>0$ and
$$
 C=\tfrac12(1-q-i(1+q))A .
$$
Thus the residue of $\Theta_Z(A)-\Theta_Z(C)$ lies in $(45,135)$.
But the domain bound for $Q$ gives $\Theta_Z(A)\ge-135-o(1)$.
Both outgoing readings are at most $o(1)$ and the band gives a
difference at most $45-\eta+o(1)$ and at least $-135-o(1)$,
a contradiction. The errors here and below can be made arbitrarily
small by the moving-sector bounds.

Consequently $\Theta_Z(A)$ is between $-135-o(1)$ and $o(1)$,
and $\Theta_Z(Q)$ between $-315-o(1)$ and $-180+o(1)$.
If $|C|/s$ did not tend uniformly to zero, pass to a subsequence
with $s/|C|$ bounded and divide all coordinates by $|C|$.
Write the limits $C=(x,y)$ and $Q=(u,v)$. They satisfy
$x>0$, $x+y>0$, $y\le0$ and $v\ge0$. The equations give
$$
 A=(x+v-y,x+y-u),\qquad B=(u+v-y,x+v-u).
$$
So $A_x>0$ and the lifted angle bound forces $A_y\le0$. Thus
$u\ge x+y>0$. The angle bound on $Q$ now gives $v\ge u$.
But $B_y>0$ and $B_x-B_y=2u-x-y>0$, placing $B$ in the open gap.

With $|C|/s\to0$, the angle of $A/s$ in the limit lies in $[-45,0]$
by the bounds on $A,Q$ and the quarter turn. The angle of $B/s$ is
45° larger, so the gap leaves only the two endpoints for $A/s$.
The component contains the original encounter where $A/s\to1$.
Connectedness excludes the other endpoint uniformly, since otherwise
one could select intermediate angles on shrinking components. This
proves (3).

In particular one may take a sequence $\eta\downarrow0$ and a sufficiently
late clipping for each margin, provided outgoing encounters persist.
There is then a **single connected piece on each scale** where the
directions of $C$ cover an interval of length at least $45-o(1)$,
while the normalized predictions $Q/s$ tend uniformly to $i$. The
$C$ projection contains the actual intervening boundary arc. This
rules out an exit through $Z$ without the angular excursion. It
gives no absolute lower bound on the side.

[ReturnSector](../SquarePeg/ReturnSector.lean) includes the final
coordinate implications placing $B$ in the open gap in §§3 and 5.
The moving cone, crosscut, and selection of the component in this
argument are paper steps.
