# The 495° face is reachable with the prediction inside

There is a positive Jordan curve with the exact 216° spiral tip and a continuous family of the triangles in [the wider window](spiral-support-wall.md#4-an-unrestricted-alternative-on-a-wider-window). The family starts arbitrarily far down the model arm and reaches
$$
 a=495^\circ,\qquad c=90^\circ,\qquad |C|=|B|+\sqrt2\,|A|.
$$
Its predicted fourth corner stays strictly inside. The incoming angle can even increase strictly throughout. The radius reverses. This rules out excluding this face by the triangle order, continuity and inside sign alone. There is a square elsewhere on the same curve.

## 1. Two moving arcs

Use degrees, including in exponentials. Work first in a frame where the incoming germ is $G(x)=2^{-x/360}e^{ix}$ for $x\ge0$. All lifted angles below use this frame. Set
$$
 J(A,C)=(1+i)A-iC,\qquad B=J(A,C),\qquad Q=B+C-A.
$$
Then $C=A+i(B-A)$. The curve order will be $B,C,A$ before the pivot $P=0$. Write $a=\theta_A-\theta_B$ and $c=\theta_C-\theta_B$ with the continuous physical angles specified below.

Start at $B=1$ with $A=G(a_0)$, $C=G(c_0)$. To obtain these numbers set
$$
 V(x)=i+(1-i)G(x),\qquad T(z)=\operatorname{Arg}z+360\log_2|z|
$$
using the principal argument on the boxes where it is evaluated. The [integer certificate](../tests/test_quarter_rise.py) gives opposite signs, negative then positive, for $T(V(x))$ at $377.20786$ and $377.20787$. Throughout the interval the argument of $V$ lies between $48.37684$ and $48.37687$. Choose a zero $a_0$, and put $c_0=\operatorname{Arg}V(a_0)$. The zero means $G(c_0)=V(a_0)$, giving the required anchor. This is the inside model solution, as verified in §3.

Use two consecutive motions, each with $0\le t\le1$. Subscripts refer to the pieces of the motion.
$$
 C_1(t)=G((1-t)c_0),\qquad A_1(t)=G((1-t)a_0+250t),\qquad
 B_1(t)=J(A_1(t),C_1(t)).
$$
With $w(t)=\operatorname{Arg} B_1(t)$ starting at zero, take
$$
 C_2(t)=B_1(t),\qquad A_2(t)=G(w(t)+250+155t),\qquad
 B_2(t)=J(A_2(t),C_2(t)).
$$
The joins are exact. We have $C_2(0)=1=C_1(1)$, $A_2(0)=G(250)=A_1(1)$ and hence $B_2(0)=B_1(1)$. Write $v(t)=\operatorname{Arg} B_2(t)$ and $b_*=v(1)$. The incoming arm, starting at angle $b_*$, consists of $B_2$ in reverse, $B_1$ in reverse, then $G$ in increasing argument. Thus $v(0)=w(1)$ and $w(0)=0$ are the angles at the two joins. In particular no turn is added at a join.

The certificate gives $w',v'<0$, $-80<w\le0$, $-170<b_*<-168$ and $1\le|B_j|<1.9$. Also $|B_1|$ increases strictly in $t$, $|B_1(1)|>1.8$ and $|B_2(1)|<1.2$. This defines a continuous radius graph $R(x)$ in the increasing angle $x$ on $[b_*,\infty)$, with $R(x)=2^{-x/360}$ on $[0,\infty)$.

Both motions have $0<c<180$. The first has $135<a<495$, with the germ angle of $A_1$ strictly greater than that of $C_1$. On the second, $\theta_{A_2}=w+250+155t$ increases strictly, so $a=\theta_{A_2}-v$ increases. Also $\theta_{A_2}-\theta_{C_2}=250+155t>0$. Thus $B,C,A$ occur strictly in that order. At the end the lifted difference from $C_2$ to $A_2$ is $405$ and $|A_2/C_2|<1/\sqrt2$ since $\theta_{A_2}>325$ and $|C_2|\ge1$. The formula
$$
 B_2/C_2=(1+i)A_2/C_2-i=-i(1-\sqrt2\,|A_2/C_2|)
$$
now gives $c=90$ by the verified window, and $a=495$. The radius rise follows from the same formula. All earlier parameters are strictly inside the angular window.

## 2. Closing the curve and exhibiting a square

Extend $R$ to $x=-500$. On $[-500,-330]$ take $R=3$ except for the following small modification on $[-422,-418]$. Pass through the four points
$$
 e^{-420i}\left(\frac{14}{5}\ \pm\frac1{20}\ \pm\frac{i}{20}\right)
$$
with independent signs. In increasing physical angle interpolate the radii linearly through these four prescribed polar data and the two radius-three endpoints. The angle offsets are the distinct values $\pm\arctan(1/55)$ and $\pm\arctan(1/57)$ in degrees. They are within two degrees of zero. The modified radii are between $2.7$ and $3$. These four boundary points form a square of side $1/10$ as a set. Their order on the curve differs from the perimeter order of the square, as allowed in the statement of the wider-window test. The rest of the proof only needs $2.7\le R\le3$ here and the endpoint values. On $[-330,b_*]$ interpolate $\log R$ linearly from $\log 3$ to $\log|B_2(1)|$.

Let $L(x)=1.01$ for $-500\le x\le0$, then interpolate linearly to $2^{0.4}$ at one degree and keep that value thereafter. For the outgoing arm use
$$
 D(x)=L(x)R(x+360)
$$
in decreasing angle from $+\infty$ to $-500$. Join the two arms by the radial segment from $D(-500)$ to $R(-500)$ at angle $-500$. There is strict interleaving
$$
 R(x+360)<D(x)<R(x).
$$
Indeed for $x$ between $-500$ and $-330$ the upper estimate follows from $1.01(1.9)<2.7$. From $-330$ to zero it follows from $1.01\,2^{-30/360}<1\le R(x)$. At positive angles $D(x)/R(x)=L(x)/2<1$.

Consequently projection $(x,r)\mapsto re^{ix}$ is injective on the closed strip $x\ge-500$, $D(x)\le r\le R(x)$. Both arms tend to zero, giving a simple closed curve after adding $P$. The open strip projects to its bounded interior. Indeed its image is nonempty, bounded, open and connected, misses the curve, and has boundary contained in the curve since unbounded angles give only the pivot as limit. The orientation is positive because along the joining radial segment the open strip is on the left. A farthest point $E$ is the initial point of the incoming arc at angle $-500$ and radius three.

Finally multiply the whole curve by $2e^{216i}$. The incoming and outgoing values of $\theta+360\log_2 r$ near zero are now $216$ and zero modulo one turn, respectively. Both exact portions extend beyond radius one. This similarity preserves all angle differences, order, inside tests and radius ratios. The displayed square then has side $1/5$.

## 3. The predicted corner stays strictly inside

First consider both moving pieces before the similarity. Put $\psi=\operatorname{Arg}Q$. The interval bounds give $-130<\psi<30$ and $|Q|<\sqrt5$. Check the strip at the specific lift $x=\psi-360\in(-490,-330)$. Its upper radius is at least $2.7$. On the first piece $\psi>w$ and $|Q_1|>1.05|B_1|$. Because $R$ decreases on $[w(1),\infty)$, this yields $|Q_1|>1.01R(\psi)=D(x)$. On the second piece $|Q_2|>1.93>1.01(1.9)\ge D(x)$. Hence every prediction is strictly inside.

To start arbitrarily near the tip, prepend the initial model triangle multiplied by $G(u)$ for $u$ decreasing from any large finite value to zero. This moves the three marks along the germ with constant angle gaps. Put $Q_0=Q_1(0)$ and $\psi_0=\operatorname{Arg}Q_0$. The test gives $25<\psi_0<26$, $|Q_0|^2<1.61$ and $146<T(Q_0)<147$. Use the continuous lift
$$
 x=u+\psi_0-360.
$$
At the join it agrees exactly with the lift for the first moving piece. Since $x+360=u+\psi_0>0$,
$$
 \frac{|G(u)Q_0|}{R(x+360)}=2^{T(Q_0)/360}>2^{0.4}\ge L(x).
$$
For the upper radius the same ratio is less than two, proving the bound for $x\ge0$. For $-170\le x\le0$ we have $u\ge164$ and $|G(u)Q_0|^2<1.61\,2^{-328/360}<1\le R(x)$. For $x\le-330$ the upper radius is at least $2.7$. On $[-330,b_*]$ both log radii are affine in $x$ and the strict bounds hold at the two ends since $b_*>-170$. This covers the entire lift without changing branches.

There is a direct size bound. Before the final similarity the certificate gives $|A_j-B_j|>1/2$ on both moving pieces. On the initial model $|G(a_0)|<1/2$, so at parameter $u$ the side exceeds $2^{-u/360}/2$. Starting at any finite $u=U\ge0$, the full motion after the final similarity thus has side greater than $2^{-U/360}$. This example does not assert absence of other squares or any property of a preassigned degree component beyond containing this continuous family.

## 4. Verification and an optional angular fold

From the repository root run `python3 tests/test_quarter_rise.py` or `python3 -m pytest -q tests/test_quarter_rise.py`. It covers both motions with 2,000 closed intervals in $t$. It uses the existing [integer interval arithmetic](../tests/spiral_intervals.py) with outward rounding. To bound a principal argument it rotates a box into a region $x>3|y|$, evaluates the small arctangent with a bounded remainder, rotates back and checks the result lies strictly between $-180$ and $180$. The speed computations use
$$
 G'(x)=(-\log 2/360+i\pi/180)G(x),\qquad
 (\operatorname{Arg}B)'=(180/\pi)\det(B,B')/|B|^2 .
$$
The derivative of $|B_1|^2$ is $2B_1\cdot B_1'$. All strict comparisons are checked on whole boxes or follow from these derivatives and exact joins.

One can add angular reversal away from the moving marks. On a short interval around $-240$ in the log-linear portion, change just the angle by a triangular bump whose descending slope is below $-1$. The radius stays strictly decreasing there. The changed subarc remains injective within that portion by the radius coordinate. Its small supporting interval is compactly separated from the rest outside the log-linear portion and from the closed set of predictions including the pivot limit. A sufficiently small amplitude therefore preserves simplicity and keeps every prediction inside by homotopy. The displayed square and the entire triangle motion are unchanged.
