# The equal-radius pivot is reachable with the prediction strictly inside

**Example.** On a positive Jordan completion of the exact 216° tip a continuous family runs from one of the [five inside roots](lifted-rise.md#5-continuing-beyond-those-two-faces) to a triangle with $A=P$ and $C=iB$. Its side stays positive. Strict radial gains and losses alternate infinitely often at exact quarter-turn gaps. The prediction $Q$ stays strictly inside throughout, with the required angle lift and both winding labels. The incoming arm has no backward quarter turn and every ordered radial gain on it is less than 1.54.

The [component argument](pivot-detour.md) extends strict interior membership to the whole connected component of noncollapsed labeled triples. The [global phase theorem](pivot-passage.md) proves that the unmodified example itself contains a square. We verify the phase bound below.

## 1. Two decay rates

Work in degrees. Use $k=(\log 2)/342$, $l=(\log 2)/360$ and $N=2000$. Let $R(y)=e^{-ky}$ for $y\le N$, continuing at constant logarithmic derivative $-l$ for $y\ge N$. Write $G(y)=R(y)e^{iy}$. Unless angles are indicated explicitly, arguments of complex numbers are principal.

All formulas for the construction use these coordinates before the final similarity. Begin with an incoming graph $G(y)$ from $y=-600$ up to infinity, ending at $P=0$. Take the outgoing graph of radius $2^{0.4}R(y+360)$ for $y\ge N+1$, traversed in decreasing angle. For $y\le N$ use radius $1.01 R(y+360)$, interpolating the multiplier linearly on the intervening degree. Join the two graphs radially at $-600$. The outgoing radius lies strictly between $R(y+360)$ and $R(y)$ since $R(y)/R(y+360)\ge2$. Consequently the strip between the graphs, including its radial end, projects injectively via $(y,r)\mapsto re^{iy}$. The two ends converge to $P$, giving a Jordan curve. The open strip projects to the interior since its image is open, connected and bounded with boundary on the curve. The orientation is positive because the strip lies to the left along the outward joining segment.

After the construction multiply the plane by $256e^{i(216-N-360\log_2 R(N))}$. Subtracting eight turns from the resulting lift fixes the incoming terminal phase at 216 degrees. Both exact arms now extend through radius one because $256(2^{.4})R(N+361)>1$. The two terminal phases already differ by 216 degrees because the outgoing radius at fixed angle is $2^{-0.6}$ times the incoming radius.

## 2. The moving anchor

Use the curve order $B,C,A$ and denote the lifted angle differences from $B$ to $A,C$ by $a,c$ respectively. For $x\ge0$ put
$$
 C=G(x),\qquad A=G(x+d),\qquad B=(1+i)A-iC,\qquad Q=C+B-A .
$$
Thus $C=A+i(B-A)$ and $Q$ is the predicted fourth vertex. Write $h=A/C$, $b=B/C=-i+(1+i)h$ and $q=Q/C=1-i+ih$. We choose $d$ so that $B$ is on the incoming graph at angle $x+\beta$, where $\beta=\arg b$. The equation is
$$
 f_x(d)=\log |b|+\log R(x)-\log R(x+\beta)=0.
$$
The [interval certificate](../tests/test_pivot_example.py) uses $958\le d\le986$ and encloses $h=e^{-ud+id}$ for all $l\le u\le k$. It verifies the following estimates.
$$
 -95<\beta<-75,\qquad -52<\eta=\arg q<-32,\qquad
 2.10<|q|^2<2.70,\qquad
 .42\log2<\log|q|+v\eta<.60\log2
$$
for every $l\le v\le k$. The function $f_x$ is positive at 958 and negative at 986, since $\log R(x)-\log R(x+\beta)$ is a multiple of $\beta$ with factor in $[l,k]$. For the derivative with respect to $d$ the checked inequality is
$$
 b\cdot b'+\frac{180v}{\pi}\det(b,b')<0,\qquad
 b'=(1+i)h(-u_1+i\pi/180).
$$
This is $|b|^2 f'_x(d)<0$ with $u_1$ the local decay at $x+d$ and $v$ the local decay at $x+\beta$. The enclosure allows the local and secant rates to vary independently. At a kink of the radius graph the same bound holds for both one-sided derivatives, using the rate on the appropriate side. The residual is Lipschitz with negative derivative almost everywhere. Thus a unique solution $d(x)$ exists and is continuous.

Use the strip lift $y=x+\eta-360$ for $Q$. The bound on $\log|q|+v\eta$ puts $|Q|/R(y+360)$ between $2^{.42}$ and $2^{.60}$, strictly inside the strip. Since $\beta<0<d$, the marks occur in the required order on the increasing angular graph.

On the exact tail the same test gives $983.31<d<983.32$ and $-84<\beta<-83$. This is the decreasing $-1080$ level among the five roots. On that tail $1066<a=d-\beta<1070$, so subtracting 1080 gives the principal angle of $A/B$ and the level follows from $360\log_2|A/B|=-a$.

Throughout this stage $75<c=-\beta<95$, $1033<a=d-\beta<1081$, and the prediction is inside with $\theta_Q-\theta_B=\eta-\beta-360$, the lift prescribed by (2) of the lifted rise argument. To see the integer shift directly, the angle $\eta-\beta$ lies in $(23,63)$, and $45+\arg(1-iC/B)$ lies in $(-45,135)$ since $|C/B|<1$. Congruence fixes equality, followed by the one turn subtracted in the strip lift.

The arcs from $B$ to $C$ and $C$ to $A$ initially have radii less than $|Q|$, since $R(x+\beta)/R(x)\le e^{95k}<\sqrt{2.10}$. The two loops obtained by closing these arcs with their return chords therefore both have winding zero about $Q$.

For all $0\le x\le 1000$ the solution is constant $d_0$ with $962.74<d_0<962.75$. Write $b_0=b(0)$ and $\beta_0=\arg b_0\in(-88,-86)$. Follow $x$ down from an arbitrarily large finite value to zero. We next replace a short piece of the old arc immediately before $b_0$. No earlier motion uses that piece. For $x\le1000$ the anchor angle is $x+\beta_0$ and for $x>1000$ it exceeds 905.

## 3. Inserting a second double spiral

Fix $C=1$, let $A=G(d)$ with $d$ increasing from $d_0$ to infinity and take
$$
 B=J(d)=-i+(1+i)G(d),\qquad Q=1-i+iG(d).
$$
The terminal values are $A=0$, $B=-i$, $Q=1-i$. These formulas agree with the preceding motion at $x=0$. For $\epsilon=10^{-4}$ degrees and $\beta_0-\epsilon\le z\le\beta_0$ use the whole swept region
$$
 H(z,d)=-i+(G(z)+i)\frac{G(d)}{G(d_0)},\qquad d_0\le d\le\infty.
$$
At $d=d_0$ the old boundary segment is recovered. At $z=\beta_0$ the path is $J(d)$. Replace the old segment by the two edge spirals, first following $z=\beta_0-\epsilon$ to $-i$, then returning on $z=\beta_0$ to $b_0$.

**Separation from the old graph.** Write $F(Z)=\log|Z|+k\arg Z$. On $J$,
$$
 -.34<F(J(d))<0\qquad(d>d_0).
$$
Indeed up to $N$, differentiation shows that the sign of $F'$ is that of $\sin(d-45)$, since $J=-i(1-\sqrt2 e^{-kd+i(d-45)})$. After the initial value zero the first minimum and following maximum are at $1125,1305$, with both values certified strictly between $-.34$ and zero. Successive extrema lie between those two by decreasing amplitude. The checks at $975,1125,1305$ give the stronger range $(-.339,-.001)$ on $[975,N]$. Beyond $N$ we have $|J+i|\le\sqrt2\,2^{-2000/342}<.03$, so $F(J)$ is within $.06$ of $F(-i)=-90k$. Thus $-.339<F(J)<-.001$ throughout $d\ge975$.

On this interval $|G(z)-b_0|<10^{-5}$, since $|G'(z)|\le e^{89k}\sqrt{k^2+(\pi/180)^2}<.03$ per degree. Hence $|H-J|<10^{-5}$ everywhere. On a segment within $.21$ of $-i$ the gradient norm of $F$ is at most $\sqrt{1+(180k/\pi)^2}/.79<2$, so the strict bounds $(-.34,0)$ persist for $d\ge975$. For $d_0\le d\le975$ write $U=G(z)+i$. The test gives $-73<\arg U<-72$ and $.19<|U|<.21$ over the entire perturbation. The sign of the derivative of $F(H)$ in $d$ is that of $\sin(\arg U-90+d-d_0)$, strictly negative on this interval. Initially $F(H(z,d_0))=F(G(z))=0$. Thus the required bounds hold over the whole strip away from the initial edge. The lower bound here also follows by comparison with $J$ and its minimum at 1125.

Also $|H+i|<.21$, so all arguments lie in $(-105,-75)$, with radii between .79 and 1.21. At these angles $F=0$ is the old incoming graph. The next incoming turn and the outgoing graph at the same lifted angle are below the swept region since $\log(1.01)-360k<-.34$. The outgoing point one turn earlier has radius $1.01R(\arg H)$, greater than the old incoming radius there. All still earlier turns, if present, lie farther out by interleaving. Thus there is no new boundary intersection.

**Separation of the new arms.** Write $U(z)=G(z)+i$. For every $l\le v\le k$ the test gives a single strict sign for
$$
 U\cdot U'+(180v/\pi)\det(U,U')
$$
over the entire perturbation. Hence $\log|U|+v\arg U$ is strictly monotone there, with a common direction for all $v$. Equality of two $H$ values with equal unwrapped angles would contradict this fact by using the secant decay of $G(d)$. Angles differing by a nonzero turn are impossible. The two $d$ values would differ by at least 350 degrees, forcing a ratio of at least $2^{350/360}$ between the two $R(d)$ values. The $|U|$ ratio is at most $21/19$.

The arms thus form a simple replacement. The swept region avoids the origin and is wholly in one argument chart. The former angular minimum $-600$ and the last mark with angle $-465$ remain unchanged. The new arm after that mark contains all three marks of every triangle on the motion.

## 4. Why every prediction stays inside

During the second motion $|Q-(1-i)|<.15$, so its argument is in $(-55,-35)$ and its radius is in $(1.26,1.57)$. It lies strictly in the old strip at lift $\arg Q-360$, where the upper radius exceeds two and the lower is less than 1.15. Its disk misses $H$.

For the first motion only lifted angles $y=x+\eta-360$ congruent to $(-105,-75)$ can matter. The range $y\ge-412$ rules out negative translates of that interval. On positive translates $x>640$, so $|Q|<\sqrt{2.70}\,e^{-640l}<.79$. On the unshifted interval $0<x<1000$, and $d(x)=d_0$. Then
$$
 F(Q)=F(q(0))-360k<-.36
$$
by the certificate. This last comparison checks the possible full-turn encounter between an earlier prediction and the later spiral. Every prediction therefore misses the swept region. The homotopy replacing the original segment by the edges and the cross-section at each increasing $d$ preserves its winding about each prediction. All stay strictly inside. Their angle lifts are also preserved. For example at the initial anchor sufficiently far down the exact tail the strip and its argument branch are unchanged. The difference between the two lifts is then a continuous multiple of one turn along the first motion.

The angle lift along the new arc agrees with the original lift at both joins because the swept region stays in one argument chart. Throughout the second motion $B$ occurs on the returning edge before $C=1$, and $A$ is on the terminal graph after $C$, finally arriving at $P$. We have $75<c<105$. Hence the lift
$$
 \theta_Q=\theta_B-315+\arg(1-iC/B)
$$
persists by continuity. The argument on the right stays on the principal branch as $\Re(1-iC/B)>0$. Both winding labels persist because the two chords of the triangle miss $Q$, and the moving boundary arcs miss every prediction.

At the pivot the side is one. For finite large $d$, $a=d-\arg J(d)$ tends to infinity. At $a=135+360n$ and $315+360n$ the triangle equation gives $C/B=i(1\pm\sqrt2 |A/B|)$ respectively. For large $n$ these are positive quarter turns and $|C|-|B|=\pm\sqrt2 |A|$. Successive first hits of these levels alternate and tend to the same pivot triangle. In fact $|A|<.16|C|$ on the first motion and $|B|\ge|C|$, whereas on the second $|A|<.15$ and $|B|>.79$. A motion starting at $x=X$ therefore has side at least $.64R(X)$.

The incoming angle can decrease by at most 30 degrees and the greatest possible radial rise on the inserted part or across its endpoints is bounded by $1.21/.79<1.54$, since the untouched graph decreases.

## 5. A square on the unmodified example

The [phase theorem](pivot-passage.md) applies to the very curve constructed above. Compute in the original frame, since the final similarity adds a constant to $T=\theta+360\log_2 r$. The lifted angle has global minimum $-600$ on the radial join. Its **last** occurrence is the incoming endpoint $G(-600)$. Thus the arm to test excludes the radial segment itself. The inserted spirals are contained in a single angular chart and have the same endpoint lifts as the small arc they replaced.

On the untouched parts of this arm,
$$
 T(G(y))=
 \begin{cases}
 -y/19&-600\le y\le N,\\
 -N/19&y\ge N.
 \end{cases}
$$
On the two inserted edges, $|H+i|<.21$ gives $.79<|H|<1.21$ by the triangle inequality. Their lifted angles are in $(-105,-75)$. Consequently
$$
 -228<-105+360\log_2(.79)<T(H)<-75+360\log_2(1.21)<25 .
$$
The [integer checks](../tests/test_pivot_example.py) verify the endpoint bounds by taking powers. Since $600/19<32$ and $-2000/19>-228$, the full incoming oscillation is less than $260^\circ$, below $331^\circ$. The theorem therefore supplies a square of positive side on this completion. The particular family above keeps $Q$ strictly in the interior.

### Exact construction on the same curve

Keep the join at $-600$ and use the solution $d_0$ of §2. Write $h=G(d_0)$, $b=-i+(1+i)h$, $q=1-i+ih$, $\beta=\arg b$ and $\eta=\arg q$. Put
$$
 x_*=-240-\eta,\qquad C=G(x_*),\quad B=bC,\quad A=hC,\quad Q=qC.
$$
The equation for $d_0$ gives $B=G(x_*+\beta)$. We also have $A=G(x_*+d_0)$. The angles of $B,C,A$ lie respectively in $(-284,-283),(-197,-196),(766,767)$, so all three lie on unchanged parts of the incoming graph. The ray of $Q$ is exactly $-240$, the same physical ray as $-600$. Moreover
$$
 \frac{|Q|}{R(-240)}=|q|e^{k\eta}\in(2^{.42},2^{.60})
 \subset (1.01,2^{360/342}).
$$
Hence $Q$ is strictly between the endpoints of the radial join. The interval check gives $2.308<|Q|<2.310$ and **$1.597<|B-A|<1.598$** before the final similarity. Locally varying $x_*$ keeps all three marks on the boundary. The prediction crosses the join transversely because its argument changes with derivative one. This calculation by itself gives no connection between this small interval of triangles and the particular motion of §§2–4.

## 6. Capturing the alternating family itself

Keep the same functions, the inserted double spiral and the entire triangle motion. Shorten both old graphs to start at $-405$ and put the joining segment there. Interleaving and simplicity are unchanged. Every point of the motion used on the boundary survives. The insertion lies wholly in the retained angular chart and still misses the other arm. The two constant terminal phases are unchanged.

At $d_n=1125+180n$ for every integer $n\ge0$, write $r=R(d_n)$ and $s=(-1)^n$. Direct substitution gives
$$
 A=s r e^{45i},\quad B=-i(1-s\sqrt2 r),\quad C=1,\quad
 Q=(\sqrt2-s r)e^{-45i}.
$$
Thus $|C|-|B|=s\sqrt2 r$ alternates strictly while $Q$ is **on the joining segment** each time. Indeed its angle is $-405$ modulo a turn and
$$
 1.01 R(-45)<1.20<\sqrt2-.15\le |Q|\le\sqrt2+.15<2<R(-405).
$$
The pivot itself gives a fourth contact as well. The angle of $Q$ crosses the radial segment at every displayed finite level. For example the derivative of the imaginary part of $e^{45i}Q$ there is $-s r\pi/180$, nonzero. The side is at least $.64$ throughout this second motion and tends to one. This is a connected family of genuine three-contact triangles, including its exterior predictions. It yields infinitely many distinct positive squares on the shortened completion.

The two completions have exactly the same alternating triples. Changing the distant return alone changes whether this family hits. In the original completion the fourth corner stays inside on the entire displayed motion. In the shortened completion the alternating levels themselves give the hits. The comparison isolates the missing information about the return.

## Verification

The [test file](../tests/test_pivot_example.py) uses the [integer spiral arithmetic](../tests/spiral_intervals.py) and the [quarter-rise angle enclosure](../tests/test_quarter_rise.py). It checks the endpoint signs using 100 intervals of decay rates and the full $d$ range using 280 intervals of width 0.1 degree. Root brackets, derivative signs, phase bounds and the estimates for the replacement use outward integer enclosures. The construction and the homotopy arguments are paper proofs.
