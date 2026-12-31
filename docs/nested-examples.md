# Two tests of the nested transport obstruction

December 29, 2026 · Square Peg research

Use the definitions from [the main proof](nested-transport.md). These are explicit Jordan curves containing squares. The first realizes the remaining type of exit. The second supplies a nested pair everywhere on the complementary arc while avoiding every 225° pair. It has no connected choice of the required inside triangles across a fixed cap.

## An exterior pivot exit with two further nested triangles

This construction realizes an exterior $B=P$ exit together with both inner triangles on the same incoming arc, at the same $C$. A second $B=P$ exit on this curve has its partner inside. The example has squares, so it excludes a shortcut that uses only existence of these configurations.

Use the positive pitch and degree-valued twisted phase $T$ from the unit model. Take outgoing phase $f=0$ through radius two, interpolate linearly through $(2\sqrt2,-9),(3,-12),(5\sqrt2/2,-9),(4,0)$, and continue with phase zero to radius 64. Take the circular arc to $216^\circ$ and then the exact incoming spiral at phase $216^\circ$ back to $P=0$. Modify the outer arc by the following indentation. Let $m=126^\circ$ from radius 1.9 to 2, interpolate linearly to $100^\circ$ at radius 2.5, and use $100^\circ$ thereafter. Replace the open outer arc from $99^\circ$ to $101^\circ$ by the path inward on $T=m-1^\circ$ to radius 1.9, across to $m+1^\circ$, and outward along that phase graph. The indentation is strictly between the original traces and lies entirely beyond radius 1.65. Radial untwisting verifies simplicity and positive orientation. The first passage and distant sector conditions hold, and all listed incoming marks are after the last support contact $E$. Indeed the convex hull of the retained circular pieces contains the disk of radius $64\cos72^\circ>12$ since the largest missing angular interval is $144^\circ$.

For $s=2,5/2$ take $A$ at incoming radius $s$, $B=P$ and $C$ at outgoing radius $s\sqrt2$. Then $C=(1-i)A$, $Q=-iA$ has phase $126^\circ$, and $T(A)-T(C)=225^\circ$. At $s=2$ the indentation excludes $Q$, whereas at $s=5/2$ the partner is inside. The arc $C$ to $A$ turns through $405^\circ$ about $B$. The arc $A$ to $P$ stays inside radius $s$ except at its start, so its closures have winding zero about $C$ and $Q$. Along $P$ to $C$, the relative polar angles at radius $s$ about the origin with reference rays $A$ and $Q$ are $f(s)-216^\circ$ and $f(s)-126^\circ$. They lie in $(-360^\circ,0)$ and finish at $-405^\circ,-315^\circ$. For observer $O=A,Q$, use the branch of $\arg(\gamma/O-1)$ in $(-270^\circ,-90^\circ)$ inside the observer radius and within $90^\circ$ of the relative polar angle outside. The branches agree at crossing by the equal-radius bisector. Their changes from $-180^\circ$ to $-450^\circ,-270^\circ$ give net turns $-270^\circ,-90^\circ$. Thus $n=(-1,1,0)$, $w_A=w_C=0$ and $w_B$ equals the inside indicator.

At the first of these exits, with $|C|=2\sqrt2$, choose two more incoming pairs. In degree units put
$$
 \beta=2^{-p/360}\exp(ip),\quad z=1+i(\beta-1),\quad q=z+\beta-1 .
$$
Solve $\arg z+360\log_2|z|-135=0$. Put $A=C/z$, $B=\beta A$, $Q=qA$. The phase equation puts $A,B$ on the incoming spiral in that order. The [interval test](../tests/test_notched_exit.py) checks strict opposing endpoint signs in each $p$ interval, along with the displayed bounds throughout.

| Sign | $p$ | $\lvert A\rvert$ | $\lvert B\rvert$ | $\lvert Q\rvert$ | $T(Q)$ |
|---|---|---|---|---|---|
| Inside | $(493.562,493.566)$ | $(1.94,1.95)$ | $(0.75,0.76)$ | $(2.18,2.19)$ | $(159,160)$ |
| Outside | $(125.607,125.611)$ | $(1.88,1.89)$ | $(1.47,1.48)$ | $(2.57,2.58)$ | $(235,236)$ |

These phases give the stated sides even with the indentation. With indices for the outer exit and the two further pairs, the strict order is $A_1,A_2,A_3,B_3,B_2,B_1=P,C$. The arc $C$ to either new $A$ stays strictly beyond the corresponding $|B|$, since even the indentation stays at radius at least 1.9. Its polar turn about the origin is $360^\circ-\arg z\in(360^\circ,450^\circ)$, so the turn about $B$ differs by less than $180^\circ$ and must be $405^\circ$ by its residue modulo $360^\circ$. The arc $A$ to $B$ lies inside both observer radii $|C|,|Q|$. Along $B$ to $C$ the lifted relative polar angles at the two crossings are $-216^\circ$ and $f(|Q|)-T(Q)$, both in $(-360^\circ,0)$. At $C$ they are $\arg z-360^\circ$ and $\arg z-\arg q-360^\circ$. The test checks $\Re z>0$, $\Im z,\Im q<0$ and $\Im(z\bar q)>0$. Thus the respective endpoint argument branches of $\gamma/O-1$ lie in $(-540^\circ,-360^\circ)$ and $(-360^\circ,-180^\circ)$, starting in $(-270^\circ,-90^\circ)$. The only allowed turns are $-270^\circ$ and $-90^\circ$ respectively. This gives all required winding labels on the nested triple. The calculation leaves open whether the correct signed transport reaches such exits.

## A nested pointwise two-sign sweep with no 225° pair

**Claim.** On one Jordan completion there is no ordered pair from the 225° test, yet for **every** $C$ in the open complementary arc $\Gamma\setminus W$ there are triangles of both signs, with $A,B$ on the same incoming arc $W=\Gamma[E,P]$, in the strict parameter order $A_+,A_-,B_-,B_+$. They have $n=(-1,1,0)$ and the respective $w=(0,1,0),(0,0,0)$ from the preceding pivot example. The side of each predicted square exceeds $|C|/4$. The completion itself has squares. This tests the pointwise requirement without the hypothesis of square exclusion, a prescribed signed count or a connected selection of the individual witnesses.

### The curve

All angles in this argument are in degrees. Use the logarithmic radius $t=\log_2 r$, $L=10^{-6}$ and $H=378000001$. Define
$$
 v(t)=360+L\min(378000000,\max(0,t-1)),\qquad
 D(t)=396-v(t)/2,\qquad
 \Psi(t)=-\int_0^t v(s)\,ds.
$$
Use the physical polar angles $\Psi$ on the outgoing and $\Psi+D$ on the incoming trace, each with $t\le H+10$. Close the arms by the increasing $27^\circ$ arc at $t=H+10$. This is an extremely large finite example. Untwisting by the continuous radial rotation $-\Psi$ shows it is a positive Jordan curve, since $27\le D\le216$. The arms are the specified model through radius two. The first passage bounds hold, and the incoming twisted phase crosses $170^\circ$ beyond radius two. The pieces away from the pivot are regular with ordinary corners, so the previous regular-join theorem guarantees a square.

Every point of the last full incoming turn has logarithmic radius between $H+10-360/738$ and $H+10$. Every point at strictly smaller radius is interior to the convex hull, since the pivot is interior and each ray meets this full turn. Thus $E$, the last supporting point, is on that turn, possibly at its start. In particular the open complementary arc consists of the outgoing trace, circular points and at most the first full incoming turn.

The lifted twisted phase on the traces equals $\Psi(t)+360t$ with offsets $0,D(t)$ respectively, and on the circular arc the offset lies between them. Suppose $Y$ has logarithmic radius $u$, $X$ has radius parameter $u\pm1/2$. The rise $T(Y)-T(X)$ is bounded above by
$$
 D(u)+\int_u^{u+1/2}(v(s)-360)\,ds
 \le 216+L/8 <225.
$$
This excludes every ordered pair in the test.

### Finding the two triangles

Fix $C$ in the complementary arc, write $t=\log_2|C|$, $v=v(t)$, $d=D(t)$, and $\arg C=\Psi(t)+\theta$. The relevant parameter sets are
$$
 360\le v\le738,\quad \theta=0,\qquad\text{or}\qquad
 v=738,\quad 0\le\theta\le27.
$$
Always use the second test when $v=738$. For $-2\le x\le0$ and $0<p<2000$ take incoming marks at parameters $a=t+x$ and $b=a-p/v$ for $A,B$ respectively. Set
$$
 \beta=B/A,\quad z=1+i(\beta-1),\quad q=z+\beta-1,\quad u=v\log_2|z|.
$$
For the moment $Az$ is the candidate for $C$, and $Aq$ is the predicted partner. We show that both signs can realize $C=Az$.

The [interval test](../tests/test_two_sign_sweep.py) uses the following bounds. In them $\varepsilon$ denotes a possibly different error in $[-10^{-4},10^{-4}]$ at each occurrence.
$$
 \beta=2^{-p/v}\exp(i(p+\varepsilon)),\qquad
 F=\arg z+D(a)+\int_a^{a+\log_2|z|}v(s)\,ds-\theta-360
   =\arg z+d+u-\theta-360+\varepsilon,
$$
$$
 G=\arg q+D(a)+\int_a^{a+\log_2|q|}v(s)\,ds
   =\arg q+d+v\log_2|q|+\varepsilon.
$$
The exponential here uses degree arguments. Indeed $0<p/v<6$, $|a-t|\le2$ and $|b-t|<8$. The $\beta$ phase error is at most $6\cdot8L+3L$. The last two errors are at most $2\cdot2L+L$ when $1<|q|<|z|<3$. Also $|D(a+\log_2|q|)-d|\le L$.

For each parameter value and sign, the integer interval certificate gives a closed bracket of $p$ such that the following inequalities hold throughout $-2\le x\le0$ and that bracket.
$$
 1<|q|<|z|<3,\qquad |z|>4/3,\qquad
 \Re z>0,\quad \Im z<0,\quad \Im q<0,\quad \Im(z\overline q)>0.
$$
It also checks $u>360$ throughout the second parameter set. The two faces in $p$ have strictly opposite signs of $F$. For the inside choice $0<G<d-10^{-4}$ everywhere, while for the outside choice $d+10^{-4}<G<360$.

The certificate additionally verifies
$$
 |z_+|<1.473<|z_-|<1.6,\qquad
 |\beta_+|<1/3<2/3<|\beta_-|.
$$
For any pair of resulting witnesses $|A_+|>|A_-|$ follows from the bounds on $|z|$. Also $|B_+|=|C||\beta_+|/|z_+|<|C|/4$ and $|B_-|=|C||\beta_-|/|z_-|>5|C|/12$. This proves strict nesting because the incoming radius decreases.

For clarity, the test covers the first parameter range by the intervals $[360,480],[480,738]$ for the inside sign and $[360,738]$ for the outside sign. At the terminal speed it covers $\theta$ from $0$ to $27$ with cuts at $8,14,19,24$ for the inside sign, using the full interval for the outside sign. It subdivides whenever strict bounds fail. The nine resulting numbers of cells are $158,230,115,5,2,2,4,2,5$, totaling 523. Floating point suggests rational brackets only. Each accepted bracket is independently checked by integer intervals, with angles computed after rotation to reduce the arctangent argument to $[-1/3,1/3]$.

The other equation $x+\log_2|z|=0$ has opposite strict signs on the two $x$ faces. The two-dimensional intermediate value theorem now yields a simultaneous zero with $F=0$. Equivalently the map has nonzero degree by a linear homotopy to the two centered rectangle coordinates with suitable signs. At this zero $|Az|=|C|$ and the lifted angle $\arg A+\arg z$ equals $\arg C+360$, so $Az=C$. If $v<738$ the marks $A,B$ lie below the last incoming turn. If $v=738$, the bound $u>360$ puts them there too. Thus both belong to $W$. The condition on $G$ locates $Q=Aq$ strictly on the chosen side, since it measures the angle from the outgoing ray at radius $|Q|$. The four predicted vertices are distinct with side
$$
 |C-A|\ge |C|-|A|>|C|/4.
$$

### Checking the labels

The directed arcs have positive order $A,B,C$. The short incoming subarc $A$ to $B$ lies strictly inside the radii of $C,Q$, so $n_C=w_C=0$.

The arc $C$ to $A$ stays at radius at least $|A|>|B|$. Its polar turn about the origin is $360-\arg z$ in $(360,450)$. The turn about $B$ differs by less than $180$ by positive projection at the two endpoints. Being $45$ modulo $360$, it equals $405$, hence $n_B=1$.

For the arc $B$ to $C$, observe first from $A$ and then from $Q$. For either observer $O$ this arc crosses radius $|O|$ only once, on the outgoing trace. The lifted polar angle of $\gamma/O$ there is $-D(a)$ for $A$ and $-G$ for $Q$, in $(-360,0)$. Thus the argument of $\gamma/O-1$ starts in $(-270,-90)$ and continues to the outer branch within $90$ of the polar angle, by the equal-radius bisector. At $C$ the relative polar lift is $\arg z-360$ for $A$ and $\arg z-\arg q-360$ for $Q$. The former belongs to $(-450,-360)$, the latter to $(-360,-180)$ by $\Im(z\overline q)>0$. Subtraction of one preserves the open half-plane in each case, so the argument of $C/O-1$ ends in $(-540,-360)$ for $A$ and $(-360,-180)$ for $Q$. The turns are $90$ and $-90$ modulo $360$ respectively. The only possible values are therefore $-270$ and $-90$, giving $n_A=-1,w_A=0$. The sum of the three $w$ values is the partner's inside indicator, which supplies $w_B$.

### Why these choices cannot give connected transport

The obstruction is visible even between offsets $0$ and $24^\circ$ of the closing arc. Restrict to the inside sign and the necessary label $n_B=1$. For any such representation with $C$ on this portion of the cap, put $p=738\log_2(|A|/|B|)>0$. At offset zero **every** inside witness has $p<1300$, and at offset $24^\circ$ every inside witness has $p>1300$. Throughout this portion $p=1300$ is impossible.

Indeed $|A|>|C|/4$ since $|C|\le(1+\sqrt2)|A|$. The physical lift along $C$ to $A$ about the origin must differ from the $405^\circ$ turn about $B$ by less than $180^\circ$, since its radius stays strictly above $|B|$. Put $\beta=B/A$ and $z=1+i(\beta-1)$. Since $-90^\circ<\arg z<0$, the lift equals $360^\circ-\arg z$. Therefore
$$
 F=\arg z+738\log_2|z|-333-\theta=0.
$$
If $|\beta|\le1/256$, then $z$ differs from $1-i$ by at most $1/256$, so the error in $F$ compared to $-9-\theta$ is at most $(180/\pi+738/\log 2)/255<5$ by the logarithm series. Thus $p<5904$ and both marks lie in the terminal constant-speed part. The formula $\beta=2^{-p/738}\exp(ip)$ is exact in degree units.

The additional interval test rules out $1300\le p\le5904$ at offset zero with 159 cells, $0\le p\le1300$ at offset $24^\circ$ with 88 cells, and $p=1300$ throughout with one cell. The test first discards $|z|^2\le3/2$ since $\arg z<0$ and $369\log_2(3/2)<333$. All remaining cells either have $F$ strictly nonzero or $1<|q|<|z|$ with $\arg q+738\log_2|q|+27$ strictly in $(-333,0)$ or $(27,360)$, putting $Q$ outside.

Consequently a connected subfamily with $C$ confined to this cap portion cannot meet both end offsets. A compact connected family sweeping across it in the punctured parameter interval would give such a subfamily. To see this, separate the end levels by a clopen partition of the family restricted to the closed portion if no such component exists. Adding all lower parameter values to the lower part and all higher ones to the upper part disconnects the original family. Thus the example specifically distinguishes pointwise availability from connected transport.

### A directly certified crossing across diagonal equality

For the second example the square can be found on the terminal part without using the unrestricted interior of the spiral. Write $R$ for the outer radius. For $1215\le p\le1219$ put
$$
 \beta=2^{-p/738}\exp(ip),\quad
 z=1+i(\beta-1),\quad q=z+\beta-1 .
$$
Take $A$ on the final incoming spiral at radius $R/|z|$, $B=A\beta$, $C=Az$ and $Q=Aq$. The [64-cell test](../tests/test_cap_path.py) proves $|z|>4/3$, $1<|q|<|z|<3$, and
$$
 0<\arg z+738\log_2 |z|-333<27.
$$
Thus $C$ is on the circular cap, $A,B$ lie on the exact final spiral and $Q$ has radius in the final constant-speed range. The value $27+\arg q+738\log_2|q|$ crosses $27$ from below to above between the two ends. At a zero of its difference from $27$, $Q$ lies on the incoming spiral. This gives a square of side strictly greater than $R/4$.

Replace $i$ in the formula for $z$ by $\exp(i\phi)$ for $\phi$ in a sufficiently small closed interval around $90^\circ$, keeping $q=z+\beta-1$. All strict inequalities used here persist by compactness. The four points now give a rhombus when the same scalar difference vanishes. The opposite endpoint signs give a compact connected set of zeros across the angle interval by one-dimensional degree continuation. Its diagonal ratio $\tan(\phi/2)$ takes values on both sides of one, with positive lower bounds on all six distances. This direct construction is specific to the terminal spiral and cap.
