# Signed degree near a folded spiral tip

This note computes the local degree for a positively oriented Jordan curve with the [limiting spiral phases](pivot-passage.md). The two terminal arms may fold arbitrarily often, including in radius. We use an isotopy of the entire Jordan curve in small sectors. This lets us transfer the degree without asserting that individual roots, their orders, or their windings survive a fold.

## 1. The slice

Use $P=0$, $r_X=|X|$ and a continuous polar angle $\theta$ on the punctured closed Jordan domain. Measure angles in degrees. Put $T_X=\theta_X+360\log_2 r_X$. Assume $T_X\to0$ on the outgoing end and $T_X\to216$ on the incoming end. Orient the torus of two boundary parameters by increasing $B$ parameter followed by increasing $C$ parameter. Define
$$
 A=\frac{(1-i)B+(1+i)C}{2},\qquad
 Q=\frac{(1+i)B+(1-i)C}{2},\qquad
 \Phi_\rho=(F,r_Q-\rho),
$$
where $F$ is the signed distance of $A$ from the curve, positive inside. All these functions are defined on the whole torus. At a zero use the following tests.

* $Q$ is in the closed Jordan domain and $w=\theta_A-\theta_Q\ge180$, with $w=+\infty$ at $A=P$.
* The marks are distinct with positive cyclic order $B,C,A$.
* Close each positive boundary arc $B\to C$, $C\to A$, $A\to B$ by the straight chord back to its start. The windings about the respective opposite marks $A,B,C$ are $(0,0,0)$. Those of the same three loops about $Q$ are $(0,0,1)$.
* For a boundary observer $R$ distinct from $A$, write $W_R$ for the lifted angle of $A-R$ minus that of $Q-R$ on the closed Jordan domain with $R$ removed. Require $W_B=90$ and $W_C=270$. The difference of the two arguments is independent of the choice of lift. See the [observer argument](angle-observer.md).

**Claim.** For all sufficiently small $\rho>0$ the selected zeros form a compact relatively open subset of the zero set of $\Phi_\rho$, and their total two-dimensional degree is $+1$. In particular none has $Q$ on the curve or $w=180$.

The degree on such a subset means the Brouwer degree over an isolating open neighborhood, with zero-free boundary and no other zeros. The final calculation can be made in a single chart around $(P,P)$ in the parameter torus. The map need only be continuous.

## 2. Exact-model inputs and separation

Use the two infinite model arms with constant $T=0,216$. Their common similarities
$$
 D_\lambda(z)=\lambda e^{-360i\log_2\lambda}z,\qquad\lambda>0
$$
preserve $T$ with the indicated lift. Here and below exponents written in degrees include the degree-to-radian conversion.

The model input is the complete [diagonal enumeration](spiral-closure.md) with the [orientation reversal for the 216 degree tip](spiral-cancellation.md) and the [angle checks](../tests/test_angle_lifts.py). A noncollapsed triple on the two arms can be rescaled to unit absolute parameter gap between $B$ and $C$, using the signed radial parameter with the outgoing arm positive. Choosing which endpoint comes first accounts for both diagonal predictions. The exact checks give these facts.

1. No noncollapsed model triple has $Q$ on the two arms. With $Q$ in the closed model domain and $w$ computed from the branch $T_Q\in[0,216]$, no such triple has $w=180$ modulo 360. The integer enclosures give distance greater than 0.328 degrees from that residue for all 122 interior predictions among the 164 normalized triples. These exclusions use both cyclic orders and every winding label.
2. Of the triples with $Q$ inside, the cyclic order and the two triples of winding labels, even before testing $w$, select precisely the nine roots of [the previous signed count](pivot-passage.md). In each case $B,C$ are incoming. There are five incoming and four outgoing choices of $A$.

For clarity, on a sufficiently small exact piece the winding labels involving arcs through the distant part of the curve are independent of its shape. For a given observer $U$ among the four points, choose fixed cuts of the arms with the intervening distant arc bounded away from the tip. For all sufficiently small configurations that arc satisfies $|Z|>|U|$ throughout. The change of angle about $U$ along it is the change in $\theta_Z$ plus the endpoint difference of the principal argument of $1-U/Z$. The lifted angle change is fixed by the two prescribed phases. The remaining pieces are on the exact arms. This justifies using the local labels for arbitrary returns.

Here is the argument for the angle check about $Q$ in the enumeration. On either exact arm use $\theta_X$ as a reference direction for $X-Q$ when $|X|>|Q|$. At smaller radii use $\theta_Q+180$ on the incoming arm and $\theta_Q-180$ on the outgoing arm. In each case the actual argument differs from its reference by less than 90 degrees. At equality of radii the difference $\theta_X-\theta_Q$ is the terminal phase minus $T_Q$, in $(0,216)$ or $(-216,0)$ respectively. Thus the branch limits from the two radius ranges agree, by the argument of $e^{i(\theta_X-\theta_Q)}-1$. Crossing the pivot in positive order adds one turn to the reference on the outgoing arm. Crossing the distant arc uses the endpoint calculation above. Subtract the angle contributed by the straight segment in the forward direction, respectively $-90,45,45$. The chord's reversed direction contributes its negative. The error of the resulting turn count before rounding is strictly less than half a turn. This gives the unique integer used in the test.

All nine roots also pass the observer tests. On the exact tails follow $A$ to $P$ along its arm, then $P$ to $Q$ along the spiral of constant phase $T_Q$ inside the domain. This last path lies in the exact sector at a sufficiently small scale. The previous calculation gives $|A|<|B|<|Q|$ and $270<u=\theta_B-\theta_Q<360$. For example, $45<c=\theta_C-\theta_B<135$ and $|C/B|<1$ give $|\arg(1-iC/B)|<45$, with $u=315-\arg(1-iC/B)$. For a point $Z$ of the path with $|Z|\ge|B|$, the angle $\theta_Z-\theta_B$ runs from $T_Q-216$ to $-u$, strictly in $(-360,0)$. Hence $Z/B-1$ avoids the nonnegative real axis throughout, also when $|Z|<|B|$. Its argument in $(0,360)$ starts in $(90,270)$ and ends in $(0,180)$ since $\sin(-u)>0$. Their difference is congruent to 90 by the square geometry, so $W_B=90$.

As the observer $R$ travels from $B$ to $C$ on the arc avoiding $A$, the change in $W_R$ is the change in the argument of $A-R$ minus that of $Q-R$. The two zero windings on this arc give $90-(-90)=180$ from the chord angles. Hence $W_C=270$.

We next record an exclusion stable under small angular errors. Suppose the three boundary phases are each within $\epsilon$ of either 0 or 216, $-\epsilon\le T_Q\le216+\epsilon$ and $w\ge180$. Zero boundary marks are allowed without a phase. Normalize by $D_{1/r_Q}$ for $r_Q>0$. In the new coordinates
$$
 |Q|=1,\quad |A|\le2^{(36+2\epsilon)/360},\quad
 |B|,|C|\le(1+|A|)/\sqrt2.
$$
Indeed the first bound on $|A|$ follows from the definition of $w$ and the last ones from $B=(1-i)(Q+iA)/2$, $C=(1+i)(Q-iA)/2$.

Let $\epsilon\downarrow0$ and pass to convergent subsequences of the coordinates, the available arm choices and $T_Q$. Every limit is on the model arms for $A,B,C$ and in the closed model domain for $Q$. The following degeneracies are impossible.

* $A=0$ would give $C=iB$ with $|B|=|C|>0$. The arm phases cannot differ by 90 modulo 360.
* $B=0$ or $C=0$ would give $A=iQ$ or $A=-iQ$, respectively. Then $w$ would lie in $[180,216]$ and equal $90$ or $-90$ modulo 360.
* A collision of two vertices would give $A=Q$, again forcing $w\in[180,216]$, now equal to zero modulo 360.

In the last two cases $A\ne0$, so $w=T_A-T_Q-360\log_2|A|$ in the normalized coordinates has a finite limit after taking the indicated subsequence. By the first model input the limit also misses $w=180$ and both boundary values of $T_Q$. Consequently, for some fixed sufficiently small $\epsilon>0$, all these separations hold uniformly, regardless of the actual cyclic order and windings. In particular $T_Q$ stays in a compact subinterval of $(0,216)$ and away from the two $\epsilon$-wide cones about its endpoints.

## 3. Straightening the arms inside two sectors

Untwist by the plane homeomorphism rotating the circle of radius $r$ through $360\log_2 r$ degrees, fixing the origin. Use two closed circular sectors centered on the rays 0 and 216, both of half-width smaller than the $\epsilon$ chosen in §2. Their common radius is chosen sufficiently small that the curve in the punctured closed disk lies in the open angular ranges of the two sectors, with the correct lifted phases on each arm. This follows from the limiting phases and compactness away from the two ends.

Starting at the origin on either arm, take the initial subarc up to its **first** hit of the outer circle. It is a crosscut of the corresponding closed sector disk. Its interior is in the interior of that disk. There is a boundary-fixing homeomorphism of the disk carrying the crosscut to a simple arc that is radial along the central ray near zero and bends to the given endpoint farther out. Indeed each crosscut divides its disk into two Jordan disks. Match the boundary arcs by the identity and the crosscuts by the same endpoint-preserving homeomorphism on both sides. Jordan–Schoenflies and extension of a circle homeomorphism to the disk give the required maps on the two pieces, which agree along their common boundary.

By the Alexander trick isotope each such map to the identity relative to the boundary. Run the isotopies from the identity to the chosen maps, extending by the identity elsewhere. The sectors meet only at their fixed origin. Apply this ambient isotopy to the entire untwisted curve, including any later reentry into a sector. Then undo the untwisting. The resulting family of positive Jordan curves has the original curve at time zero and exact tails at time one. At the last time the images of the compact remaining arc avoid some neighborhood of zero. The transferred parameter on an exact tail need only be monotone.

Here is why a single small range of $\rho$ suffices throughout. A closed-disk parametrization of the initial Jordan domain carried by the isotopy gives continuous parametrizations of the whole family. Remove the one parameter mapping to $P$. The product of the remaining disk with the time interval is contractible, so the argument lifts continuously with the normalization fixed at time zero. The sectors keep the boundary phases in their indicated ranges. A point in a sector interior stays in that sector interior under the isotopy, and points outside the two closed sectors are fixed. Thus on the small punctured untwisted disk the sector counterclockwise between the two narrow cones remains interior and the other sector remains exterior. At time zero this is the [sector argument for the limiting phases](pivot-passage.md). A connected relative neighborhood of the deleted point in the disk, still connected after deleting that point, can be chosen to map inside the small disk at every time. On its punctured product with the time interval the missing sector fixes the branch $-\epsilon\le T\le216+\epsilon$ by continuity from the boundary. It contains all sufficiently small domain points uniformly by compactness of the complement in the parameter disk times the time interval.

In particular $\theta_Q$ tends uniformly to infinity at $r_Q=\rho\downarrow0$ for $Q$ in the closed domain. The lower bound $w\ge180$ then forces $A\to P$ uniformly, since the lift is bounded off every fixed neighborhood of $P$. The linear formulas give $B,C\to P$ as well. Thus §2 applies at every time for all sufficiently small fixed $\rho$.

## 4. Preserving the degree and computing its sign

The signed distances vary continuously, by uniform motion of the compact boundary and constancy of the inside sign off that boundary locally in time and position. At the relevant zeros the inverse boundary parameter of $A$ also varies continuously by compactness and injectivity at each time. Cyclic order is locally constant since there are no collisions. The winding labels are locally constant since each opposite observer misses its loop and $Q$ is strictly inside and misses the chords of the noncollapsed triangle. The observer differences are continuous as well. In the parametrizing closed disk join the preimages of $Q$ and $A$ by a segment. Its image avoids the boundary observer $B$ or $C$, since all but the last point lie in the interior. Its change of argument about that observer varies continuously, and the square equation fixes the value modulo 360. Thus each observer difference is locally constant on the relevant triples.

Consequently the selected part of the joint zero set over the time interval is both closed and relatively open. The strict separations of §2 exclude all changes through $w=180$ or $Q$ on the curve. For each time isolate the selected compact zeros in an open subset of the torus with zero-free boundary. Compactness of the selected zeros and their complementary zeros over all times shows that the same subset isolates the corresponding zeros for nearby times. Homotopy invariance and excision give a constant total degree. A fold could introduce further zeros of either sign. No individual matching of zeros is needed.

At time one normalize each selected root by scaling to $r_Q=\rho$. This gives exactly one representative per model root in the selected list. Use the incoming lifted angles $\theta_B,\theta_C$ as local coordinates, both increasing in the curve parameters. The map to $(\theta_B,c)$ with $c=\theta_C-\theta_B$ also preserves orientation. Along a fixed model root $c=c_*$ scaling makes $F$ identically zero, and $r_Q$ is a positive multiple of $2^{-\theta_B/360}$. Thus $\partial_{\theta_B}F=0$ and $\partial_{\theta_B}r_Q<0$ in these coordinates. The determinant of $(F,r_Q-\rho)$ has the sign of $\partial_c F$. The signed distance is smooth locally at this exact nonzero smooth boundary mark, and the [nine simple crossings](pivot-passage.md) give three positive and two negative incoming $A$ contributions and two of each sign for outgoing $A$. Their sum is $+1$, as claimed.

## 5. The larger slice with a marked diagonal

We now change the first test to $w\ge-180$, keeping the order, winding labels and the two observer labels. On the positive arc $B\to C$ add a parameter $s\in[0,1]$ increasing from $B$ to $C$ and write $X=X(s)$ for that mark. Use the extra equation and tests
$$
 H=\det(Q-A,X-A)=0,\qquad X\in(A,Q),\qquad
 W_X=180,\qquad x=\theta_X-\theta_Q\ge180.
$$
Here $(A,Q)$ is the open segment. At $X=P$ use $x=+\infty$. This is the slice used in [the continuation](angle-passage.md). We claim that the degree of $(F,r_Q-\rho,H)$ on the selected part, with the added parameter last, is again **+1**. No reversal restriction is used in this calculation.

**Uniform separation during straightening.** Use the same small-sector isotopy. The weaker bound on $w$ still gives $A,B,C\to P$ uniformly as $\rho\to0$, and the segment gives $X\to P$. In the normalization $r_Q=1$ the new bound is $r_A\le 2^{(396+2\epsilon)/360}$. To justify choosing a single sufficiently narrow pair of sectors, argue as in §2 by taking phase errors tending to zero and then a convergent subsequence. The marks on the boundary have phase 0 or 216 in the limit whenever their normalized radius has positive limit. The prediction has limiting phase in $[0,216]$.

* The equal-radius quarter turn still excludes $A=0$.
* If $B=0$, then $A=iQ$, $C=(1+i)Q$. Since $r_A=1$, $w=T_A-T_Q\in[-216,216]$ must be 90. Hence $T_A=216$, $T_Q=126$ and $T_C\equiv126+45+180=351$ modulo 360, impossible.
* If $C=0$, then $A=-iQ$, $B=(1-i)Q$. Now $w=-90$, $T_A=0$, $T_Q=90$ and $T_B\equiv90-45+180=225$ modulo 360, also impossible.
* A collision of square vertices gives $A=Q$ and hence $X=Q$ by the closed segment relation. The normalized radius of $X$ tends to one, so the limiting $x$ belongs to $[180,216]$ and is a multiple of 360. This is impossible.

The surviving limit is therefore a noncollapsed model triple. Section 2 excludes $Q$ on the boundary and $w\equiv180$ modulo 360. This excludes $w=-180$ directly. At $x=180$ the closed segment runs from $Q$ to a point on the opposite ray or through the origin, so the same residue would be necessary. The same argument excludes $X=0$ in the limit. Thus these separations hold uniformly at small enough phase errors. This argument uses every model triple with an interior prediction and makes no assumption about persistence of individual labels under a rescaled limit.

For a fixed sufficiently small $\rho$ there are no further ways out of the selected zero set during the isotopy. A limiting $X=A$ is impossible because the compact positive arc $B\to C$ excludes $A$ whenever the three marks are distinct in the chosen order. The limit $X=Q$ is impossible by interiority. The endpoints $B,C$ do not lie on $AQ$. The labels $W_X$ are locally constant among the collinear solutions with $X$ strictly between the endpoints, by continuity and the fixed residue 180. All other labels persist as in §4. Thus isolation and excision apply also to this three-variable degree. Only a neighborhood with $B\ne C$ is needed to define the positive arc parametrization.

**Degree at the exact end.** The enumeration in §2 leaves the same nine base points. On each corresponding positive arc every $X$ has $x\ge u>300$, since $B,C$ are on the increasing exact incoming tail. The signed count in the new variable is the scalar degree of $W_X-180$, namely one by its endpoint readings $90,270$. Indeed
$$
 H=-|Q-X|\,|A-X|\sin W_X
$$
has the same sign as $W_X-180$ near every selected root. Isolate these roots on the arc by a finite union of open intervals with zero-free endpoints. On an isolating product neighborhood of a base root and these intervals one can freeze the base variables in $H$ at their root values by linear interpolation of the two residual functions. The first two equations vanish only at the base root, where the third function stays unchanged. Product degree now gives the claimed factor one without transversality of the observer roots. Summing the nine base signs gives $+1$.

The signed count is over marked tuples. For an exact tip there are finitely many observer roots on each initial arc, since a compact subarc of the exact spiral has only finitely many intersections with a line by analyticity. For a limiting tip the clopen selection in [the main proof](angle-passage.md) needs no finiteness.
