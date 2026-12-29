# Reversing incoming arcs and a farthest-point argument

Square Peg research · December 29, 2026

**Main result, §4.** For the exact 216° spiral tip, take a point farthest from the tip on the whole Jordan curve. Follow the incoming arc from that point to the tip. Suppose that whenever the lifted angle advances by 90° to 180° between two points in this order, the second radius is at most the first. Then the curve inscribes a square of positive side. There is no restriction on spiral pitch. Both angle and radius can reverse infinitely often. We also show how to restrict some of the comparisons to a single annulus. The last part of §4 extends this argument to arms that merely approach the two specified phases after untwisting.

This leaves a specific obstruction. An arbitrary completion may have a genuine outward rise across a quarter turn or more. We constrain the three points that could allow escape. We have not eliminated every such rise.

The proof uses the same exact tip as the [height argument](height-return.md). It avoids the need to continue the three nested trapezoids all the way to the pivot. In §§1–3 two families of inscribed right triangles start with their predicted fourth corners inside. A supporting line forces at least one prediction outside. The wider angular window in §4 works independently using just one family and a bounding disk. Its moving marks need not be those of a preassigned trapezoid.

## 1. Scope and two tests

Orient the Jordan curve positively. Identify the plane with the complex numbers. Near $P=0$ assume the outgoing arm at radius $r$ has angle $-k\log r$ and the incoming arm has angle $216^\circ-k\log r$, where $k=2\pi/\log 2$ and the logarithmic term is in radians. No assumption is made on the intervening part of the curve except those stated below. Choose a supporting point $E$ before $P$ and let $W$ be the arc from $E$ to $P$. On the punctured arc write $r_X=|X|$, take a real continuous argument $\theta_X$ and put
$$
  T_X=\theta_X+360^\circ\log_2 r_X .
$$
Use degrees for displayed angular windows. Use radians in logarithmic slopes. All angle differences refer to this single lift. In particular the final incoming angle tends to positive infinity. A reflected and reoriented version exchanges the two arms for the opposite pitch.

**Theorem 1.** Either test suffices for a square of positive size.

* **Separated angles.** For points $U,V$ on the punctured $W$ with $10^\circ\le\theta_V-\theta_U\le405^\circ$, regardless of parameter order, require
  $$
    0.08\le\frac{\log(r_U/r_V)}{\theta_V-\theta_U}\le0.125 ,
    \qquad\text{denominator in radians}. \tag{1}
  $$
* **Phase band.** For points on the punctured $W$ whose lifted angles differ by at most 405 degrees, require $|T_V-T_U|\le12^\circ$.

Section 3 gives weaker versions using only three intervals of angular differences during the motion and local comparisons at its ends. Neither theorem requires smoothness, a local graph, finite variation or bounded curvature. In particular (1) imposes no differential slope bound. The conditions only need to hold for one choice of $E$. Theorem 2 in §4 uses an entirely different comparison. Section 5 gives a separate estimate on rapid radial loss even on subarcs away from a support.

### What these tests allow

Here is a family illustrating (1). Use radians and an increasing parameter $u\ge0$. Put
$$
 \theta(u)=u+0.003 w(u),\qquad \log r(u)=-M(u)+0.00035 w(u).
$$
Let $M(0)=0$, all its secant slopes be in $[0.09,0.111]$ and $M$ eventually have slope $\log 2/(2\pi)$. Let $w$ be continuous, bounded by one in absolute value and supported in $[1,L]$ for some $L>1$. The lift is injective since $0.00035\theta-0.003\log r$ is strictly increasing. Equal radii require $|u-v|\le0.0007/0.09$, excluding a full turn of separation, so the planar arc is simple too. At a 10° or larger forward angle difference the parameter difference is positive. For this pair the error in replacing the log drop by the corresponding secant slope of $M$ times the angular advance is at most $0.0007+0.111(0.006)<0.0014$. This proves (1).

The error function can have steep oscillations of alternating signs on infinitely many intervals shrinking to a point. For example multiply $(u-2)\sin((u-2)^{-2})$, defined as zero at 2, by a continuous cutoff equal to one near 2 and zero off $[1,3]$. Both radius and angle reverse infinitely often. Choosing a long region with $M'=0.09$ makes the total variation in lifted $T$ as large as desired. Rotating a copy by $-216^\circ$ gives a disjoint outgoing arm except at zero by the same equal-radius estimate. The two starts at radius one can be joined by the positive 216° circle arc. This gives the specified model after an overall similarity, with an actual support at the start of $W$.

## 2. Transport with the anchor on the incoming arc

Move an anchor $B$ along $W$, starting very close to $P$ and moving toward $E$. For each sign $j=+1,-1$, choose two marks $A,C$ after $B$ on $W$ satisfying
$$
  C=A+ji(B-A),\qquad Q=B+ji(B-A).
$$
If $Q$ meets the curve, these four points form a square. The side is $|A-B|$. In this paper the order of the four points around the curve need not be their order around the square.

Divide by $B$ and write
$$
 A/B=r e^{ia},\quad C/B=s e^{ic},\quad
 Z=ji+(1-ji)r e^{ia},\quad q=Q/B=1+ji(1-r e^{ia}).
$$
Here $a=\theta_A-\theta_B$, $c=\theta_C-\theta_B$. Exponentials of angles in degree windows include the conversion to radians. The equation to solve is $s e^{ic}=Z$.

| Mark | Lifted angle window | Required radius ratio |
|---|---:|---:|
| $A$ for both signs | $360^\circ$ to $405^\circ$ | $0.39\le r\le0.63$ |
| $C$ for $j=+1$ | $18^\circ$ to $72^\circ$ | $0.80\le s\le1.10$ |
| $C$ for $j=-1$ | $265^\circ$ to $345^\circ$ | $0.45\le s\le0.70$ |

Both tests in §1 imply this table. For the second, with angles in degrees, a ratio at difference $v$ lies between $2^{(-v-12)/360}$ and $2^{(-v+12)/360}$.

### The four faces

On the 360° face, $|Z|^2=r^2+(1-r)^2$ for both signs. This is strictly between $0.70^2$ and $0.80^2$. At 405° we have $|Z|^2=1+2r^2>1.10^2$ for plus, and $|Z|=1-\sqrt2 r<0.45$ for minus. Throughout the $A$ window the argument of $Z$ lies strictly inside the respective $C$ window. The [integer test](../tests/test_spiral_support_wall.py) checks positive and negative imaginary parts after rotations by minus the lower and upper angles, respectively. Each window has width below 180°, so the two strict signs determine the desired argument branch.

Thus the residuals
$$
 j(|Z|-s),\qquad c-\arg Z
$$
have strict negative and positive signs on the corresponding opposite faces of their angular rectangle. The residuals are functions of the **curve parameters** of $A,C$ at any fixed $B$. Their common zero set on the entire anchor interval is compact. The bounded angle differences keep both marks away from $P$ uniformly, since the chosen anchor interval is compact away from $P$. Positive angle gaps keep the marks away from $B$ and from one another.

### Why the degree survives a reversal

Parametrize the two later marks independently, from $B$ to a point sufficiently close to $P$ that both final lifted angle differences exceed 405 degrees uniformly. Use the open set where both angle differences are in their windows. This set can have many pieces. On it deform the two residuals linearly to the two actual angle differences minus the midpoints of their windows. The face signs exclude boundary zeros. The final scalar functions each have degree $+1$ over their whole parameter interval by the opposite endpoint signs. Excision gives the same degree on the indicated open set for their product. Thus the original two-dimensional degree is one, including when the angle maps have folds or constant pieces.

A compact connected set of actual triples meets both ends of the anchor interval. Otherwise compactness and equality of components with intersections of clopen neighborhoods supply a clopen part of the zero set containing the initial slice and missing the final slice. Its degree is locally constant as the anchor varies. To see this, isolate a compact slice by an open neighborhood with zero-free boundary, then use compactness of the selected and discarded sets to retain this isolation for nearby anchors. Homotopy invariance and excision apply on this fixed neighborhood. One obtains degree one initially and zero finally, a contradiction. Only connectedness is used.

At the initial anchor the entire later subarc is the exact incoming spiral. At **every** solution in either window the predicted $Q$ is strictly inside. In fact $r=2^{-a/360}$ and $s=2^{-c/360}$ in degrees. The interval calculation checks that the phase of $q$ after adding 216° is strictly between zero and 216° modulo a turn. Taking $B$ sufficiently small puts every prediction within the disk where the two arms are exact and no join occurs. Radial untwisting is an orientation-preserving homeomorphism fixing zero, and the interior there is exactly that open sector.

## 3. The supporting line forces a fourth contact

Divide the whole plane by $E$, so $E$ becomes 1. Since the pivot lies strictly inside the convex hull by the spiral turns, the closed half-plane containing the curve at that support has the form
$$
 x-g y\le1
$$
for some real $g$. Write $\mathcal L_b(x+iy)=x-by$.

In the separated-angle test end the positive family at $B=E$. End the negative family at any anchor where $\theta_B-\theta_E=10^\circ$, which exists by continuity. In the phase-band test end **both** at $E$. The following bounds hold at every terminal zero. The coordinates in the table are those of $Q/E$, not $Q/B$.

| Test | Threshold $b$ | Positive family | Negative family |
|---|---:|---|---|
| Separated angles | 0.21 | $y>0,\ \mathcal L_b>1$ | $y<0,\ \mathcal L_b>1$ |
| Phase band | 0.23 | $y>0,\ \mathcal L_b>1$ | $y<0,\ \mathcal L_b>1$ |

If $g\le b$, every terminal prediction of the positive family lies beyond the support. If $g\ge b$, the negative family has this property. For the chosen family the continuous prediction on the connected set of triples therefore goes from inside to outside. It meets the boundary, proving Theorem 1. The side throughout is at least $0.37\min |B|>0$, where the minimum is over the fixed compact anchor interval. This does not take a limit as $B$ tends to the pivot.

### How the projections were certified

For an angular box let $x+iy=(1-ji)e^{ia}$ and $d+ie=e^{ic}$, using $e$ here as a real coordinate. At a zero we have
$$
  r x=s d,\qquad r y+j=s e,\qquad s^2=1+2r^2+2j r y.
$$
If $f=j(xe-yd)$ is separated from zero, the exact formulas $r=d/f$, $s=x/f$ give additional bounds. When that division is unavailable the box is retained until another check succeeds or it subdivides. We intersect the resulting $r$ interval with $s$ times the allowed ratio for the angular difference $a-c$. This comparison between the two moving points matters in the negative case. All three angular differences are in $[10^\circ,405^\circ]$. Finally evaluate
$$
 q=1+j r\sin a+ij(1-r\cos a).
$$
Only in the separated-angle negative case is a further rotation by 10° and scaling by the admitted $r_B/r_E$ needed. The calculation uses the [outward integer arithmetic](../tests/spiral_intervals.py) at scale $10^{20}$. The sine, cosine, exponential and logarithm remainder estimates are those of the [spiral degree certificate](../research/2026-12-16-c4-spiral-degrees.md). All tests are strict. No box is accepted based on a sample.

| Window | Initial boxes | Separated-angle terminal boxes | Phase-band terminal boxes |
|---|---:|---:|---:|
| Positive | 62 | 272 | 180 |
| Negative | 60 | 883 | 996 |

### Local form

The proof needs only the three coarse radius ranges in §2 along each moving anchor interval. Even those bounds can be replaced by the four strict face signs and a continuous argument for $Z$ inside the indicated window. The narrow comparisons in §1 are needed **only at the terminal solutions**, between $B,A$, $B,C$ and $C,A$, and for the shifted anchor against $E$ when it is used. This permits substantial changes of pitch away from the support.

## 4. An unrestricted alternative on a wider window

There is another way to use the same triangle equation that requires no secant bound. Fix any subarc of the incoming side ending at the pivot, with an arbitrary earlier endpoint, even one that is not a support. Keep only $j=+1$ and the wider conditions
$$
 B\text{ before }C\text{ before }A\text{ before }P,\qquad
 135^\circ\le a\le495^\circ,\qquad 0^\circ\le c\le180^\circ. \tag{2}
$$

**Claim.** On a square-free completion at least one of the following happens on this subarc.

1. An actual triple with $Q$ inside reaches $a=135^\circ$ or $495^\circ$ with $c=90^\circ$ and $s=1+\sqrt2r$. In particular the later point $C$ is farther from the pivot than $B$.
2. An actual triple with $Q$ inside reaches $c=0$ or $180^\circ$ and $s^2=2r^2-1$. Either $C$ is farther out than $B$, $A$ is farther out than $C$, or $r=s=1$.
3. Every anchor from the earlier endpoint to a sufficiently small model point admits an actual triple in (2) with $Q$ inside. A single compact connected family spans this anchor interval.

In the first two alternatives the face is reached by a connected family starting in the exact germ. The statement can be applied again with the subarc endpoint moved inward. The ratio $r=s=1$ on the second face requires $c=180^\circ$ by injectivity and $a=270^\circ$ by the equation. If radius does not increase on ordered pairs with lifted angle gap 90°, take an intermediate mark $X$ between $B$ and $C$ at gap 90° from $B$. Then $|B|\ge|X|\ge|C|=|B|$, so $X=iB$ and $B,X,C,A$ give the square.

**Proof.** At the initial model anchor set $\lambda=\log 2/(2\pi)$, convert angles to radians and write
$$
 Z=i+(1-i)e^{(-\lambda+i)a},\qquad
 L(a)=\log|Z|+\lambda\arg Z .
$$
Up to 225° the imaginary part of $Z$ is at least one. From 225° onward $2^{-5/8}<1/\sqrt2$ keeps $Z$ strictly in the upper half-plane. The exact arm gives a solution precisely at $L(a)=0$, with $c=\arg Z$. The cancellation in the derivative gives
$$
 L'(a)=(1+\lambda^2)\frac{\Re Z}{|Z|^2}.
$$
It is negative on the open interval from 135° to 315° and positive on the open interval from 315° to 495°. At both ends $|Z|>1$. At 315° we have $|Z|=1-\sqrt2\,2^{-7/8}$ and $L<0$. There are precisely two simple solutions. The [wide-window interval test](../tests/test_wide_spiral.py) places the first angle in $(267^\circ,269^\circ)$ with $Q$ outside and the second in $(377.20^\circ,377.22^\circ)$ with $Q$ inside. On each bracket $1/2<|Z|<1$, so the phase before reduction lies in $(-360^\circ,180^\circ)$. The positive rotated real part and sign change of its imaginary part check the zero without confusing different turns. The inside solution has local degree of magnitude one, since eliminating $c$ using the angular equation leaves the simple scalar zero. The model coordinates are regular and monotone in angle.

Over a compact interval of anchors, the weak inequalities in (2) give a compact zero set. The angular differences are bounded above, so the marks stay away from the pivot. A collision within a triangle would identify all three vertices, which is incompatible with the strictly positive lifted gap $a$. Thus no order equality is an escape. On a square-free curve the partner sign stays fixed on a component. Apply the same clopen degree argument to the inside zeros, with the possible destinations now including the four angular faces. The degree used here is that of the two real coordinates of $Z-C/B$ in the curve parameters, which requires no argument choice away from the initial zeros. Either a connected family reaches a face or one reaches the final anchor. On both $a$ faces $Z=i(1+\sqrt2r)$. On the $c$ faces use $r^2=|C/B-i|^2/2=(1+s^2)/2$. These give exactly the alternatives above.

### The farthest point removes the pitch restriction

**Theorem 2.** Let $E$ maximize distance from the pivot over the **entire** Jordan curve. On the incoming arc $W$ from this $E$ to $P$ assume just
$$
 U\text{ before }V,\qquad 90^\circ\le\theta_V-\theta_U\le180^\circ
 \quad\Longrightarrow\quad r_V\le r_U. \tag{F}
$$
Then the curve contains a square of positive side. This includes arbitrary angular reversals with nonincreasing radius and allows local increases in radius. There is **no bound on pitch**, instantaneous or averaged. The lift can turn back, so an angular difference is the signed net change between the indicated parameters, with full turns retained. If several points maximize radius, just one of their incoming arcs has to pass the test.

**Proof.** First (F) gives the comparison for every ordered gap at least 90°. Subdivide the advance into equal steps of 90° to 180°, taking successive first hits of the intermediate angles and using the specified last point. This works by continuity even on an arc with arbitrarily many folds.

There are two useful identities. Put $z=A/B$. From $C/B=i+(1-i)z$ and $q=1+i(1-z)$,
$$
 |Q|^2+|A|^2=|B|^2+|C|^2,\qquad
 s^2-r^2=|z-(1-i)|^2-1 .
$$
Thus $s<r$ puts $z$ strictly in the open unit disk centered at $1-i$. This disk lies in the fourth quadrant. In (2) this means
$$
 270^\circ<a<360^\circ,\qquad 90^\circ<a-c<360^\circ,\qquad r>\sqrt2-1 .
$$
Since $C$ comes before $A$, (F) rules this out. In particular $s\ge r$ for every triangle in (2). Also $r\le1$ by the gap from $B$ to $A$.

* On either $a$ face, $c=90^\circ$ and $s=1+\sqrt2r>1$, directly contradicting (F).
* On a $c$ face the equation $s^2=2r^2-1$, together with $r\le s$ and $r\le1$, gives $r=s=1$. The equality argument above produces a square.
* The remaining destination is $B=E$. Every point inside the Jordan curve has modulus strictly less than $|E|$. Indeed the exterior of the closed disk belongs to the unbounded component and an interior point has an open neighborhood. Thus an inside prediction would require $|Q|<|B|$. The first identity now gives $s<r$, a contradiction.

Equivalently, follow the connected component of the initial inside solution in the full compact set of triangles. If its prediction stays inside, the same degree argument forces a face or the final anchor. These destinations have just been excluded or give a square. Otherwise the prediction meets the boundary by connectedness. On this compact set $|A-B|$ has a **strictly positive minimum** because equality would identify the parameters and force $a=0$. Each hit gives four distinct boundary points. This does not select any particular one of the three earlier trapezoids.

### A smaller set of comparisons

It even suffices to impose (F) for gaps $[90^\circ,135^\circ]$ everywhere, and for gaps $(135^\circ,180^\circ)$ only when
$$
   R/\sqrt5 < r_V < R/\sqrt2,\qquad R=|E|.
$$
Indeed subdivision now covers all gaps at least 180° because the intervals $[90n,135n]$ overlap for integers $n\ge2$. The two $a$ faces use only the 90° comparison. On the $c$ faces write $C/B=\pm s$. Then $A/B=(1\pm s+i(\pm s-1))/2$. If $s>1$, $a$ is between 225° and 270° or between 360° and 405°, impossible since then $r>1$. If $s<1$, $s<r$ and the gap from $C$ to $A$ lies in $(90^\circ,135^\circ)$ or $(315^\circ,360^\circ)$, also impossible. Equality still gives the square.

At the farthest anchor it remains to check a rise $s<r$ with $d=a-c\in(135^\circ,180^\circ)$. Write $t=s/r\in(0,1)$. Dividing the triangle equation by $A$ gives
$$
  1/r^2=|1+i-it e^{-id}|^2
       =2+t^2-2t(\sin d+\cos d)\in(2,5).
$$
Here $-1<\sin d+\cos d<0$. This places the later mark in precisely the annulus where the additional comparison applies. This refinement allows large increases even at some angular gaps exceeding a quarter turn.

### What a square-free completion would have to do

Without any angular or radial regularity, at every farthest anchor the incoming arc would have to contain a **strict outward rise** of the restricted kind just identified. There is stronger information than the existence of such a pair. Either a connected family reaches one of the exact face configurations, or it reaches the farthest anchor with $A/B$ in the disk above and $|A|>(\sqrt2-1)R$. The rise at that anchor cannot be hidden in arbitrarily small scales. A face at an intermediate anchor may occur on a much smaller scale. Its equation and the inside condition remain essential.


### Robustness at a tip that is only asymptotically spiral

Theorem 2, including the smaller set of comparisons, also holds if the exact tip is replaced by the limits
$$
 \lim_{\text{outgoing }X\to P} T_X=0,\qquad
 \lim_{\text{incoming }X\to P} T_X=216^\circ
 \quad\text{modulo one turn}.
$$
These are limits along the two ends, without a smoothness or monotonicity assumption. For sufficiently short tails, use the continuous lifts in small neighborhoods of the limiting phases. In particular the incoming angle tends to positive infinity. We give the details because closeness of two curves alone would not transport an individual root.

First untwist radially, keeping radii and taking $T$ as angle. This is a homeomorphism of the plane, isotopic to the identity by scaling the twist. For any two sufficiently narrow disjoint cones about the limiting rays, both terminal arcs in the new coordinates lie in their respective cones. Off the cones and sufficiently close to the origin, the sector from 0° to 216° counterclockwise is inside, and the other sector is outside. Indeed replace each short arc by its segment from the origin to the same endpoint, homotoping in its convex cone. Winding about a test point off the cones is unchanged. The rest of the curve misses a small disk about the origin by compactness. On a sufficiently small test circle the new loop has just the outgoing and incoming radial segments. Crossing the outgoing segment counterclockwise increases winding by one. The original windings are zero or one by positive Jordan orientation, proving the assertion.

For fixed $B$ sufficiently near the tip, and for **all** later marks in the closed windows (2), the ratios $r,s$ differ from $2^{-a/360},2^{-c/360}$ by quantities tending uniformly to zero. This follows by subtracting $T_B$ from $T_A,T_C$. Thus the residual in the two curve parameters is a uniformly small perturbation of the model residual evaluated at the actual angle differences. Choose two disjoint small closed rectangles about the two model roots, in the open windows with $0<c<a$. Off their interiors the model residual has positive minimum modulus by compactness. Inside the rectangles the predicted point is nonzero and its untwisted angle stays strictly in the respective open sector, after making the rectangles and tails sufficiently small. This uses the strict initial interval checks and
$$
 T_Q = T_B + \arg q + 360^\circ\log_2 |q| \pmod {360^\circ}.
$$
All the predictions here are within the small disk in the preceding paragraph. The only inside zeros are in the rectangle about the second root.

Their **total** local degree still has magnitude one. Use the open parameter triangle $B<C<A<H$ in curve order, ending at a fixed later mark $H$ whose lifted advance exceeds 495°. Choose it so all subsequent advances exceed 495° as well. Restrict to the preimage of the open second rectangle. The linear homotopy to the model residual at the actual angles has no boundary zero by the uniform bound. In the model the only zero in this rectangle is regular. The angle map has degree of magnitude one there, including on a folded arc. Indeed homotope the continuous angle function on the whole parameter interval to its linear interpolation with the same endpoints, using the same function for both marks. The triangle boundary maps into $c=0$, $c=a$ or $a=\theta_H-\theta_B$, all disjoint from this rectangle throughout. The linear map has a single regular preimage. By excision and the local change of target coordinates at the regular model root, the stated total degree follows.

Now the compact continuation proof of §4 applies to the inside slice of zeros with this total degree. It only needs the nonzero degree of that slice. No single root has to vary continuously with $B$. The compact separation and the farthest-point proof are unchanged.


## 5. Steep radial decay is incompatible with continuation

Let $\mu_*$ be the unique positive solution of
$$
 e^{-\mu_*\pi/2}+\sqrt2\,e^{-7\pi\mu_*/4}=1.
$$
The left side decreases from $1+\sqrt2$ to zero. Integer enclosures give $0.261151<\mu_*<0.261152$.

**Theorem 3.** Suppose neither face exit in §4 occurs on the incoming subarc. In particular this follows under square exclusion if (F) holds just on this subarc. No globally farthest point or even supporting point need be present here.

For $U$ before $V$ set
$$
 M(U,V)=\max_{X\in[U,V]}(\theta_X-\theta_U),\qquad
 R(V)=\max_{X\in[V,P]}r_X.
$$
Here $M$ is in radians. If the completion is square-free then
$$
 \boxed{\quad R(V)\ \ge\ 0.34\,r_U\, e^{-\mu_* M(U,V)}.\quad} \tag{3}
$$
If radius never increases, $R(V)=r_V$. With reversals, the conclusion forces a return to the indicated radius if the arc dips below it. This uses the maximum angular advance reached within the interval. The net angle alone would miss a forward turn followed by a reversal.

For example, during a monotone one-turn advance a fall below 6.58 percent of the starting radius followed by no recovery forces a square. For $N$ full turns the retained fraction is at least $0.34\,e^{-2\pi\mu_*N}$. Thus a loss at a fixed rate greater than $\mu_*$ per radian cannot persist over arbitrarily long advances. The prefactor allows a finite initial loss.

There is also a local test without the prefactor. At any anchor $B$ one cannot have $r_X/r_B\le e^{-m(\theta_X-\theta_B)}$ with one $m>\mu_*$ for **all** later points in both of the windows of (2). This tests only the angular differences $[0^\circ,180^\circ]$ and $[135^\circ,495^\circ]$.

**Proof.** For a fixed anchor, an actual representation (2) implies for every real $m$
$$
 1=s(\sin c-m\cos c)+\sqrt2\,r\big(\cos(a-7\pi/4)+m\sin(a-7\pi/4)\big). \tag{4}
$$
This is the imaginary part minus $m$ times the real part of $i=C/B-(1-i)A/B$. For $|v|\le\pi$ we have
$$
 e^{-mv}(\cos v+m\sin v)\le1 ,
$$
because the derivative is $-(1+m^2)e^{-mv}\sin v$ and the maximum is at zero. Thus a triple is impossible if $m>\mu_*$ and simultaneously $s\le e^{-mc}, r\le e^{-ma}$. The first term in (4) would be at most $e^{-m\pi/2}$ and the second at most $\sqrt2\,e^{-7m\pi/4}$. Negative factors already give the claimed upper bounds.

For (3), suppose it fails. Pick $m$ just above $\mu_*$ so that $R(V)<0.34\,r_U e^{-mM(U,V)}$. Maximize $\log r_X+m\theta_X$ on $[U,V]$, calling a maximizer $B$. It is before $V$ since
$$
 r_B\ge r_U e^{-m(\theta_B-\theta_U)}\ge r_U e^{-mM(U,V)}>R(V).
$$
Apply §4 with the earlier endpoint $B$. Take a resulting triple over $B$, with the order $B,C,A$. The case of an anchor already deep in the exact model poses no problem since one can start still closer to $P$.

* If both marks are before or at $V$, maximality gives $r\le e^{-ma}$ and $s\le e^{-mc}$, which we just excluded.
* If $C$ is at or after $V$, both $r$ and $s$ are at most $R(V)/r_B<0.34$. This contradicts $1\le s+\sqrt2r$.
* In the remaining case $C$ is before $V$ and $A$ is after it. Here $s e^{mc}\le1$. We claim $r e^{mc}>0.34$. Indeed $2r^2=|s e^{ic}-i|^2$, so with $h=e^{mc}$,
  $$
  2r^2 h^2=(h\cos c)^2+(sh-h\sin c)^2
  \ \ge\ (h\cos c)^2+\max(0,h\sin c-1)^2 .
  $$
  For $0\le c\le\pi$ this last expression is nondecreasing in $h$. The [integer test](../tests/test_wide_spiral.py) uses $m=0.261151$ and 2,048 subintervals of $[0,\pi]$ to bound it strictly above $2(0.34)^2$. Since $\theta_C-\theta_U\le M(U,V)$,
  $$
  R(V)\ge r_A>0.34\,r_B e^{-mc}
     \ge0.34\,r_U e^{-m(\theta_C-\theta_U)}
     \ge0.34\,r_U e^{-m M(U,V)}.
  $$
  This contradicts the assumption in the last case as well.

The distinction between a moving maximum and a fixed anchor is important. One cannot replace $r_B$ by $r_U$ in the bound after $V$. The third case is what pays for stopping the angular comparison at $V$.

### A consequence for the actual escape problem

With no conditions on $W$ at all, a failure of (3) on any incoming segment of a hypothetical counterexample forces one of the two specific **inside** triangles on a face of (2) in the tail from $U$ onward. Thus the failure cannot be explained solely by a diffuse change of pitch. It requires an exact angular and radial relation at three distinct points. The wide-window argument alone does not rule out those relations in a folded arc.

## 6. An additional test on the original nested families

For comparison, the outer-exit argument of the [previous proof](height-return.md) extends in a different direction. Here angle is strictly increasing on $W$ and logarithmic radius satisfies, in radians,
$$
 -b\le\frac{\Delta\log r}{\Delta\theta}\le d,\qquad
 0<b\le1,\quad d\ge0,\quad b^2+2bd\le1. \tag{5}
$$
This permits radial reversals. For example $b=0.12$ permits an upper slope $d=4.1$. The outer exit is impossible under (5), regardless of total twist.

Indeed at each angle another full turn later the radius must be strictly smaller. The continuous difference cannot vanish by simplicity and is negative on the terminal germ. Thus $1-X$ never meets the nonpositive real axis for a later point with normalized coordinate $X$ relative to an earlier point. At the putative outer exit divide by $A_1$ and use the previously established lifted chord identity. With $X_j=A_j/A_1$, $Y_j=B_j/A_1$ and their lifted angles $\alpha_j,\beta_j$ relative to $A_1$,
$$
 Y_j=(1+i)(X_j-1),\quad\beta_j=225^\circ+\operatorname{Arg}(1-X_j),
 \quad 0<\alpha_2<\alpha_3<\beta_3<\beta_2<405^\circ.
$$
No $\alpha_j$ can reach 360° since then $\beta_j\le225^\circ$. Both $\alpha_j$ lie on the same side of 180°, since crossing 180° would put the two $\beta_j$ in increasing order across 225°. Equality at 180° also fails that ordering. Above 180° we have $\beta_2<\alpha_2+45^\circ$ by adding 1 to $-X_2$. Every forward chord on the subarc from $X_2$ to $Y_2$ lies between angles $\alpha_2+90^\circ-\arctan d$ and $\beta_2+90^\circ+\arctan b$. This follows by integrating the almost everywhere tangent of the Lipschitz log-radius graph. The cone width is less than 135° since $bd<1$. That contradicts the 135° separation of the forward chords in $Y_2-Y_3=-(1+i)(X_3-X_2)$.

Below 180° use radians, interpolating $X=s e^{i\alpha}$ between the two $X_j$ with $\log s$ affine and $m=-(\log s)'\in[-d,b]$. We have $s\ge e^{-b\alpha}>\cos\alpha-b\sin\alpha$, by differentiating $e^{b\alpha}(\cos\alpha-b\sin\alpha)$. Now
$$
 \frac{d}{d\alpha}\left(\operatorname{Arg}(1-X)+\frac{\log|1-X|}{b}\right)
 =\frac{s}{|1-X|^2}
 \big((1/b+m)\sin\alpha+(1-m/b)(s-\cos\alpha)\big)>0 .
$$
For $m=b$ this is immediate. Otherwise the bracket strictly exceeds $(1/b-b+2m)\sin\alpha\ge0$. The endpoint values, however, are nonincreasing since $\theta+\log r/b$ is nondecreasing from $Y_3$ to $Y_2$. This excludes the outer exit. It does not, on its own, exclude the inner one.

## 7. Status and next obstruction

The next target is to exclude a **strict outward rise in the actual connected family**. On the two $a$ faces the later mark $C$ is exactly at a quarter turn and its radius grows by $\sqrt2\,|A|$. On the $c$ faces the realignment obeys $s^2=2r^2-1$. At the farthest anchor, the rise instead has to put $A/B$ in the open disk of radius one about $1-i$. An arbitrary folded arc may still allow one of these alternatives. Neither this argument nor the other support and decay tests prove the unrestricted conjecture.

The [Lean module](../SquarePeg/SpiralSupportWall.lean) proves the opposite-radii identity, strict rise at the farthest anchor given the inside bound, the angle constraint on a rise, the equality squeeze, the support comparison, positive separation estimate, extraction from an actual hit, connected crossing from a supplied degree count, and the calculus maximum and algebra behind the decay estimate. The topological degree calculation and the reduction to the angular windows are paper arguments. Numerical bounds are outward integer enclosures in the two linked tests. No full formalization or independent peer review of the combined theorem is claimed.

The lead developed the two supporting-line tests and the wide-window estimate. Three additional researchers worked on reversing radial order, lifted turns at the inner exit and varying pitch at the outer exit. An independent check of the support comparison highlighted the need for the ratio between the two later marks. A second internal check covered the ordering, identities and decay estimates of §§4–5, including all three interval tests. Two additional checks confirmed the farthest-point argument and the extension to 495°. The lead checked the symmetric lower endpoint of 135°. A second reader checked the annular refinement and the paper argument for limiting phases. The full ten-role review did not run.

A related result on arcs crossing each radius once with a power turning bound appears in [Jandhyala, Theorem 1.13, version dated December 16, 2026](https://hexagonmath.org/pdf/2612.02851v1#page=4). The proofs here do not use a regularity theorem for the rest of the curve.
