# What moving the interior point forces

December 28, 2026 · Square Peg research · Paper proofs and selected Lean checks

**The general contradiction remains open.** The local test alone admits a counterexample to the proposed intermediate claim. A [single Jordan curve with a square](spiral-probes.md) realizes the entire earlier open neighborhood of four readings around **every** interior point with uniform positive margins. Thus a proof must use further consequences of square exclusion.

**Stronger result.** Under square exclusion the two radial errors have nonzero winding on one connected set. A particular direction of this error gives an **exact right isosceles triangle** $XYZ$ on the curve. The probe $O$ lies on its circumcircle and a fourth distinct boundary point $W$ lies strictly between $O$ and the missing square corner $P$. This remains true when we prescribe $O$ continuously as a function of the four labels. It places the extra contact inside the circumdisk and on a specified segment. Earlier [circumcircle work](../research/2026-12-14-c4-angular-circumcircle-direction.md) gives useful incidence results for triples.

**Main progression in §§6–8.** Every interior point would lie on the open short side of a genuine inscribed rectangle. A single connected family keeps diagonal lengths equal and goes from coincident midpoints to perpendicular diagonals at positive size. A separate parity calculation permits a prescribed forward gap or an exactly constant positive base length instead of the probe. The two events need not coincide.

**Two tests for a square.** Section 4 below gives a test using a loop of probes and labels. The independent [squared-radius proof](polar-sweep.md) gives a square of side at least $\sqrt2 r$ if the curve lies between two parallel lines distance $2r$ apart and encloses an open disk of radius $r$. Neither geometric condition has been proved for arbitrary Jordan curves.

## 1. The labeled degree

Use a positively oriented Jordan embedding $\gamma$ of period one bounding $\Omega$. Write $M$ for the compact space of an initial label $y$ modulo one and four nonnegative forward gaps summing to one, in order $Y,Z,W,X$. A rule $O:M\to\Omega$ is continuous. Let $R_V=|V-O|$, $r=\operatorname{dist}(O,\Gamma)$, $s=\sqrt2$, $\kappa=(1+i)/s$. Write $\Delta_{UV}$ for the real change in lifted argument along the forward arc about the probe assigned to this tuple. The changes sum to $360^\circ$. Define
$$
 G=(\Delta_{WX}-225^\circ,\ \Delta_{XY}-45^\circ,\ \Delta_{ZW}-45^\circ),\qquad
 L_Y=R_Y-R_W-sR_X,\quad L_Z=R_Z-sR_W-R_X.
$$
Write $K=G^{-1}(0)$. All four gaps are positive on $K$, since the fourth angular increment $\Delta_{YZ}$ is also $45^\circ$. The compact set $K$ is in the interior of $M$. In a translated and rotated frame based at $O$ with $W=a>0$, $b=R_X$, one has
$$
 X=-\kappa b,\qquad Y=-i(a+s b+L_Y),\qquad
 Z=\bar\kappa(s a+b+L_Z).
$$
If both radial errors vanished the marks would be a positive square of side $|W-X|$. Assume from here through §8 that no square exists. The circle map $F=(L_Y+iL_Z)/|L_Y+iL_Z|$ is defined on a neighborhood of $K$.

**Claim.** The degree of $(G,F)$ at $(0,\kappa)$ is odd. The statement is local at the compact preimage in the four-dimensional labeled domain. No regularity of the angular level sets is assumed.

First take a constant probe. Use the proof of [the polar sweep, §§2–3](polar-sweep.md) with cut $225^\circ$ and first-stage radii $(1-t)R_V+tr$ as in [the earlier angular test](gap-sector.md). All radii stay at least $r$. At a square on the active face the other three changes are exactly $45^\circ$, and the two predicted radii are at least $(1+s)r$. The endpoint and unique-face arguments therefore apply verbatim. In particular the degree modulo two of
$$
 (X_t-Z_t-i(W_t-Y_t),\ X_t+Z_t-Y_t-W_t,\ \Delta_{WX}-225^\circ)
$$
is one near the face roots with the other three cuts strict. This is a degree in five variables, with $0<t<1$.

Here is the reduction to four variables. With $W_t,X_t$ fixed, subtract the predicted square positions from $Y_t,Z_t$. This replaces the two complex outputs by an invertible real linear change, since the linear part in the two errors is $(u,v)\mapsto(iu-v,v-u)$. On $\Delta_{WX}=225^\circ$ the predictions have directions $45^\circ$ beyond $X_t$ and $45^\circ$ before $W_t$, and radii $R_{W,t}+sR_{X,t}$ and $sR_{W,t}+R_{X,t}$. Use these formulas throughout a small neighborhood. Interpolating the predictions leaves the roots unchanged since the last test fixes this angle. In the two polar charts around the predictions, replace complex differences by differences of angle and radius. These operations preserve local degree modulo two. For detail, rotation by varying unit directions and multiplication by the invertible derivatives of the polar charts preserve the mod-two zero count by transverse approximation. The chart differences are homotopic to these linearizations in small neighborhoods, uniformly by compactness and positivity of the radii.

Divide the radial differences by $1-t$ and subtract one from the other. Up to ordering, the new test is
$$
 (G,\ L_Y-L_Z,\ L_Z-srt/(1-t)).
$$
The last coordinate has a unique zero in $t$ exactly for $L_Z>0$, where it has negative derivative. Equivalently use $srt/(1-t)$ as a coordinate on $(0,\infty)$ and shear by $L_Z$. The product property gives odd degree for $(G,L_Y-L_Z)$ on the positive branch. This is the asserted circle target in a local chart. Finally contract any probe rule to a constant via a homeomorphism $\Omega\simeq\mathbb D$. The images during this homotopy have compact union inside $\Omega$. No zeros can reach a parameter collision or an undefined phase, by the same angular and no-square arguments. This last homotopy uses the labeled domain and imposes no relabeling symmetry on the rule.

## 2. A whole connected component is necessary

Every phase target has the same degree by continuation around the circle. In particular **$F$ has no continuous real argument on $K$**. Otherwise extend that argument to the ambient compact space by Tietze extension. On a neighborhood of $K$ the ratio between $F$ and the exponential of the extension avoids $-1$. Adding its principal argument gives an exact lift there. Contract that lift to a constant argument missing the target, with $G$ fixed. All preimages stay on $K$, contradicting the odd degree.

Some connected component $C$ of $K$ already has no lift. Otherwise the same extension and correction supplies a lift near each component. In a compact metric space each such neighborhood contains a clopen neighborhood of that component, by equality of components and quasicomponents. A finite disjoint clopen refinement would allow the lifts to be pasted on $K$. On this **single** $C$ every continuous request $\theta:C\to\mathbb R$ is met somewhere by $F=e^{i\theta}$. If missed, the quotient would avoid one and have a lift, again giving a lift of $F$. This is a statement about connected sets and does not assume paths in them.

For a compact connected metric parameter space of probe rules and real phase requests defined on all of $M$ and jointly continuous in the tuple and parameter, the solutions also contain a compact connected subset projecting onto the entire parameter space. Indeed rotate the target by the continuous request, using homotopy through real requests to retain odd degree on each fiber. Each clopen part of the compact solution set has locally constant fiber degree by isolation and compactness. If each component missed a fiber, clopen neighborhoods missing fibers and a finite disjoint refinement would give total degree zero. Pairwise distances have a common positive minimum on this compact family. The minimum can depend on the parameter space.

## 3. Choose the slope that completes a true triangle

Ask for the direction $(1,s)$ in the $(L_Y,L_Z)$ plane. Write $L_Y=h>0$, $L_Z=sh$, $A=a+h$, $t=b/s$, $H=R_Y=A+2t$. Then
$$
 O=(0,0),\quad W=(a,0),\quad P=(A,0),\quad
 X=(-t,-t),\quad Y=(0,-H),\quad Z=(A+t,-A-t).
$$
In fact $X-Y=(-t,A+t)$ and $Z-Y=(A+t,t)$, so the latter is the clockwise quarter turn of the former. Also $P=X+Z-Y$ and $X-Z=i(P-Y)$. Thus $XYZP$ is a square with $X,Y,Z$ genuine. The midpoint discrepancy of the actual four marks is exactly
$$
 (X+Z-Y-W)/2=(h/2,0)
$$
in this frame. One coordinate vanishes. The other is positive. We have changed the constraints from the earlier equal-diagonal family and make no claim that $XYZW$ retains its two diagonal equalities.

$O$ is on the circle of diameter $YP$, since $OY$ and $OP$ are perpendicular. The actual fourth mark lies on the open segment $OP$ and its power with respect to this circle is $-ah<0$. Both $Y,Z$ are farther than $(1+s)r$ from $O$. The true triangle leg $\ell$ satisfies
$$
 \ell^2=(A+t)^2+t^2=A^2+sAb+b^2>(2+s)r^2,\qquad
 H/\sqrt2<\ell<H .
$$
The last pair follows from $2\ell^2-H^2=A^2>0$ and $H^2-\ell^2=2t(A+t)>0$.

This is strictly more geometric information than separate angular readings. It also gives a connected change of which three marks are exact. At the opposite positive slope $L_Y=sL_Z$ one can replace $X$ by $-\kappa(b+L_Z)$ and keep $Y,Z,W$. Varying the slope between the two endpoints in §2 gives a single connected set reaching both triangle types. Intermediate configurations need not be right triangles.

For comparison, the original equal-surplus direction $L_Y=L_Z=h>0$ gives
$$
 67.5^\circ < \angle XYZ < 90^\circ,\qquad
 H/\sqrt2\le |XY|,|YZ|<H,\quad H=a+s b+h.
$$
Indeed put $m=a+t+h$ and $d=(1-s/2)h$. The two vectors from $Y$ are $(-t,m)$ and $(m-d,t+d)$. Their dot product is $d(m+t)>0$, and the negative determinant exceeds $(1+s)$ times the dot product by
$$
 (a+t)^2+t^2+ah+(2-s)th>0.
$$
For the lengths use $H^2+u^2-sHu$ with $u=R_X$ or $R_Z$, both in $(0,sH)$.

## 4. A test that follows the selected mark

Here is a global obstruction expressed directly in the plane. Take a continuous closed loop of pairs $(O(v),Y(v))$ in $\Omega\times\Gamma$ with nonzero winding of the boundary label $q(v)=\gamma^{-1}(Y(v))$ around the parameter circle. No monotonicity is required.

**The loop must encounter the exact configuration of §3 with its own $Y(v)$ at the right angle.** In particular align the frame at a pair so $O=0$, $Y=-iH$, $H>0$. Some pair must allow
$$
 0<t<H/2,\qquad 0<a<H-2t,\qquad
 X=(-t,-t),\quad Z=(H-t,-H+t),\quad W=(a,0)
$$
on the boundary in order $X,Y,Z,W$. The angular lifts must agree as well. This gives a square criterion if a loop avoids all such triples. One quick exclusion at a pair is $H\le(1+\sqrt2)r$. Another is failure of the indicated one-variable match of $X,Z$ on the two prescribed rays.

To prove the assertion use $(G,F)$ with the triangle target and append the circle equation $e^{2\pi i(y-q(v))}=1$ on $M^\circ\times S^1$. The joint degree is defined since all preimages stay compact and in the interior. Contract the loop of probes inside $\Omega$, keeping $q$ fixed. At a constant probe the first four equations have odd **integer** degree $d$ in the oriented labeled domain, by §1 and reduction modulo two. For each solution of those equations the last test on the extra circle has degree $-\deg q$. Thus the joint degree is $\pm d\deg q\ne0$. For continuous data, approximate the first test near its compact preimage by a transverse test independent of $v$, then sum the last-circle degrees with the local signs. This also covers even nonzero label winding. Contractibility of the probes and square exclusion justify continuation back to the given loop.

**A forced descent in physical scale.** Choose a homeomorphism $B$ of the closed disk onto $\overline\Omega$ matching $\gamma$ on the circle, by Jordan–Schoenflies. Use the adaptive probe
$$
 O_\rho=B(\rho e^{2\pi i y}),\qquad 0\le\rho<1 .
$$
As $\rho\uparrow1$, $H=|Y-O_\rho|\to0$ uniformly in the labels. All four marks and $P$ approach $Y$ uniformly on solutions, by the formulas in §3. In contrast every solution at $\rho=0$ has $\ell>\sqrt{2+\sqrt2}\,\operatorname{dist}(B(0),\Gamma)=:\ell_0$.

For **every** continuous scale request $f:M\to(0,\ell_0]$ there is such a genuine triangle with $\ell=f$ at its own labels. Choose $\rho_1<1$ sufficiently close to one that every endpoint solution has $\ell<\min f$. Apply §2 on $[0,\rho_1]$ and use connectedness on $\ell-f$. The same connected set covers every ordinary scale between $\min f$ and $\ell_0$. The missing corner $P$ stays on a single side of the Jordan curve throughout that connected set, since it never crosses the boundary. This proves why a fixed lower bound for **all** adaptive witnesses near the boundary is impossible. It does not prove that no other, large witness exists at a given fixed probe.

## 5. A different approach to the boundary keeps the size

Fix any closed interval $J\subset(0,1)$ of forward offsets. Choose
$$
 O_{\rho,u}=B(\rho e^{2\pi i(w+u)}),\qquad u\in J,\quad \rho\uparrow1,
$$
where $w$ labels $W$. For each $\rho<1$ take a connected solution set of §3 covering $J$. Pass to a Hausdorff convergent subsequence in the compact space $J\times M$. Connectedness and surjectivity onto $J$ survive. The limiting probe is $Q=\gamma(w+u)$, uniformly separated from $W$ by injectivity and compactness. Hence $a=|Q-W|$ stays bounded below, and the frame in the direction $W-Q$ has a continuous limit. We retain the formulas of §3 with $b\ge0$ and $h\ge0$. If $h=0$, $P=W$ would yield an actual square of leg at least $a$, even if $b=0$. Thus $h$ is bounded below by a positive constant on this compact limit.

The four boundary marks $X,Y,Z,W$ are still pairwise distinct, with positive separation. Either $b>0$ somewhere, giving **five distinct boundary points** $Q,X,Y,Z,W$ with $W$ strictly between $Q$ and $P$, or $Q=X$ everywhere on this continuum. In the second case it covers every offset $u$ in $J$ with the exact configuration
$$
 X=Q=0,\qquad Y=-iA,\qquad Z=(1-i)A,\qquad
 W=a\in(0,A),\qquad P=A,\qquad x-w=u\pmod 1 .
$$
Thus $W$ is on the **open side** from $X$ to the missing corner. The sole possible collision here is the **probe** with $X$. The earlier $W=X$ collision in the different diagonal continuation is excluded here by the positive lower bound on $a$. We use the limiting coordinate identities only, since lifted arguments about a boundary probe can be undefined.

## 6. The half-turn gives an actual rectangle through the probe

This step uses the **one-corner** deformation of §3. It is different from the squared-radius argument. We prove the following consequence of square exclusion.

> Through every interior point passes the open short side of a positively ordered inscribed rectangle. Its short side is at least $2r$ and the other side is strictly longer. The conclusion persists for a continuous probe rule on the labels. One compact connected family also reaches the perpendicular-diagonal test of §7.

**Move just one predicted point.** Set $n=(W-O)/|W-O|$, $P=W+hn$ for $h>0$. With $X,Y,Z$ left unchanged use the five real equations
$$
 X-Z-i(P-Y)=0,\qquad X+Z-Y-P=0,\qquad \Delta_{WX}=c .
$$
The other three increments are initially restricted to be less than $c$. All angular readings use the original boundary arcs. At $c=225^\circ$ this system has odd degree by §§1–3. Indeed in the angular chart it is exactly $(G,L_Y-h,L_Z-sh)=0$ up to the local degree changes in §1. Resolving the radial variable gives the specified positive direction. All roots are captured because the unique-face calculation forces the actual lifts. In particular replacing $W$ by $P$ does not rotate the ray from $O$.

Continue $c$ from $225^\circ$ down to $135^\circ$. The calculation of [the polar sweep, §2](polar-sweep.md) applies with $a$ there equal to $R_W+h$ and $b=R_X$. It forces the other angles strictly below $c$ and strictly positive. A root has $h=|P-W|\le |P-X|+|X-W|\le2\operatorname{diam}\Gamma$ since $|P-X|=|X-Y|$. The endpoint $h=0$ gives a genuine square and is excluded. This proves compact protection and preserves odd degree. At $180^\circ$ the order along the straight line is exactly $X,O,W,P$.

**Pass to four original rectangle vertices.** In the frame with $O=0$, $W=a>0$, $X=-b<0$ on the $180^\circ$ face, put $L=a+b$. Initially $Y=-b-i(L+h)$ and $Z=a+h-i(L+h)$. Keep the same angular face, take $0\le v\le1$ and use the two predicted positions
$$
 Y_* = X-i(L+h)n,\qquad
 Z_* = W+(1-v)hn-i(L+h)n .
$$
Off the face take $L=|W-X|$. On the face the predictions at $v=0$ coincide with the preceding square test solved for $Y,Z$. Replacing them off the face preserves the degree as in §1. At a zero the other three increments have positive representatives strictly below $180^\circ$ with sum $180^\circ$, by the order of the two rays in the lower half-plane. The upper cuts force these representatives to be the actual lifts. Also $h\le |Y-X|\le\operatorname{diam}\Gamma$ and $h=0$ is excluded. At $v=1$ the actual points form a rectangle of width $L$ and depth $L+h$. In particular
$$
 X+Z-Y-W=0,\qquad |W-Y|=|X-Z|,\qquad
 (W-Y)\cdot(X-Z)=h(2L+h)>0 .
$$
Since $O$ is strictly between $X,W$, $L\ge2r$. This proof works without selecting a chord continuously.

## 7. One family reaches both tests at positive size

From the rectangle continue with a parameter $u\in[0,1]$. Put
$$
 p=uh,\qquad D=L+(1-u)h,\qquad
 Y_* = X-pn-iDn,\quad Z_* = W+pn-iDn .
$$
The same half-turn argument applies. At a root $D\ge L$ and $|Y-X|^2=p^2+D^2$, so $h=p+D-L\le 2\operatorname{diam}\Gamma$. The actual marks are isosceles trapezoids, allowing rectangles. Every pair is at distance at least $L\ge2r$. The diagonal vectors in the rotated frame are $(L+p,D)$ and $(-(L+p),D)$. Thus
$$
 \frac{X+Z-Y-W}{2}=uh\,n,\qquad
 (W-Y)\cdot(X-Z)=(1-2u)h(2L+h).
$$
A single compact connected set reaches every $u$, by the clopen degree argument. At $u=0$ **both midpoint coordinates vanish**. At $u=1/2$ the diagonals are **equal and perpendicular**. At $u=1$ their dot product is negative. Both tests hold together exactly when $h=0$. The gap is quantitative for a fixed compact probe family since the minimum of $h$ on this solution set is positive under square exclusion.

## 8. A prescribed gap without an angular hypothesis

For every closed band of forward gaps $\delta$ from $W$ to $X$ contained in $(0,1)$ a compact connected set covers the whole band times $[0,1]$ of trapezoid parameters in §7. In this version the base direction is $(W-X)/|W-X|$, and the lower bound for all distances is the minimum chord length on the band. We do **not** impose a probe on that base at the same time.

To change the cut it matters that the other angles in §6 were restricted. We give a separate parity proof which includes **all** lift choices.

**Count all half-turn faces.** Take a constant probe. Use the linear radial interpolation of §1, then straighten the angle and stretch to the ellipse as in [the sweep, §3](polar-sweep.md). On square-test zeros off the half-turn faces use the cyclically invariant weight
$$
 \omega=1-\sum_{\text{four edges}}\left\lfloor
              \frac{\Delta+180^\circ}{360^\circ}\right\rfloor\pmod 2 .
$$
At total collapse the four increments are multiples of $360^\circ$ summing to $360^\circ$. Thus the weight vanishes in a neighborhood of every collapsed root, including those of a noninjective intermediate curve. Every parameter collision at a root is a total collapse. Geometrically this is the winding modulo two of the straight-edged square about the probe, since each floor reduces an increment to its principal representative. The weight is one at the unique final ellipse orbit. Initially there is no noncollapsed square. A half-turn modulo a period means the probe is on an open square side. Two different sides cannot both contain it in their relative interiors. No such face is possible after the radial stage, since on the circle or the slightly stretched ellipse the two far square vertices would have radius greater than $1.1r$ for a base of length at least $2r$.

It follows that the **sum** of the labeled degrees modulo two over $\Delta_{WX}=180^\circ+360^\circ j$, $j\in\mathbb Z$, with **no other cut**, is odd. Indeed use the transverse approximation in the free quotient as in the sweep proof, keeping a neighborhood of collapsed roots at weight zero. On the resulting one-dimensional zero set the weight toggles precisely at the individual face crossings. Cutting out the weight-one pieces counts one endpoint at the ellipse and one at each crossing orbit. The same compactness argument works here since the closure of the weight-one roots and all crossing roots avoid collapse. There are only finitely many relevant levels by boundedness of the lifts. Each crossing orbit has a unique representative with $WX$ active.

**Transfer the count to §7.** Divide the stage-one positions about $O$ by $1-t$ and put $h=tr/(1-t)$. Initially all four radii become $R_V+h$. Keep $R_W+h$ while replacing the other three by $R_V+\xi h$ for $\xi$ moving from one to zero. On the half-turn face the predicted square depth is $L+(1+\xi)h$ where $L=R_W+R_X$. Thus $R_Y+\xi h\ge L+(1+\xi)h$ and $h$ stays bounded. The lower endpoint is still excluded by square exclusion. The angular rays at a zero are all distinct. A parameter collision is therefore impossible even with arbitrary period shifts. This proves continuation to §6 with only $W$ moved. Now apply its rectangle deformation and §7 at every level without imposing restrictions on the other three lifts. The predicted positions keep their four rays distinct throughout.

**Eliminate the period shifts.** Replace $n$ in the prediction equations by $(W-X)/|W-X|$, working where $W\ne X$. They are identical on every half-turn face. For each $j$ interpolate the last equation to the gap test by
$$
 (1-\eta)\Delta_{WX}+\eta\,360^\circ\delta=180^\circ+360^\circ j,
 \qquad 0\le\eta\le1 .
$$
At a limit with $W=X$ the original curve is embedded, so $\delta=0$ or $1$ and $\Delta_{WX}=360^\circ\delta$. Neither can satisfy the equation. Thus the base stays separated. All other collisions are excluded by the trapezoid formulas. At $\eta=1$ only $j=0$ survives. Consequently the degree at $\delta=1/2$ is odd. It remains odd on replacing $1/2$ by any requested gap in a compact subinterval of $(0,1)$, since $L$ then has a strictly positive lower bound. The argument of §2 proves the connected assertion. This deduction uses the total parity, without assuming the absence of individual shifted solutions.

### Independent check using a deformation through embeddings

There is a second way to obtain the initial half-gap degree. This one uses the standard planar Jordan–Schoenflies and isotopy theorems. Deform the parametrized positive embedding through embeddings to the standard positive parametrization of a centered ellipse with distinct semiaxes. For example one can match the two boundaries by an orientation-preserving homeomorphism equal to the identity outside a large disk, by the disk and annulus versions of Schoenflies, then use the Alexander trick. Impose on all four *parameter* gaps the cuts at $1/2$. No collapsed square lies in this compact cut, since each embedding is injective. Two faces cannot be active together at a square. At the final ellipse the unique transverse orbit lies strictly inside, and initially there are no squares. The quotient endpoint argument of the sweep therefore gives odd degree on the labeled face $\delta=1/2$ with the isotopy parameter as the extra variable. All genuine squares on this face satisfy the other three cuts automatically.

Now use the rectangle predictions of §6 with $n=(W-X)/|W-X|$, $L=|W-X|$ on the same half-gap slice throughout the isotopy and allow $h\ge0$. The width stays uniformly positive by compactness and injectivity. The depth $L+h$ is bounded by the maximum diameter, so the upper end of the $h$ interval may be kept free. At $h=0$ the prediction errors differ from the square test by an invertible real linear map. At the final ellipse there is no rectangle on the slice. Indeed every nondegenerate rectangle inscribed there is centered, by subtracting the opposite quadratic evaluations in two independent diagonal directions. But the half-gap makes the adjacent vertices $W,X$ antipodes. Thus the parity of the two-parameter boundary gives odd rectangle degree for the original curve on this slice. More explicitly, the only possible boundary roots are on the face $h=0$ of odd degree and on the initial-curve face, with the corner excluded by square exclusion. A relative transverse approximation gives a compact one-manifold with these endpoints. Continue in gap and trapezoid parameter as above.

### The base length can be kept exactly constant

Let $m=\min_w |\gamma(w+1/2)-\gamma(w)|>0$. For any fixed $0<\ell<m$ we can obtain a single compact connected family covering $0\le u\le1$ with **$|W-X|=\ell$ identically**. Thus each of its six distances is at least the same prescribed $\ell$. This version does not keep the probe fixed.

Indeed choose $1/2<d<1$ so close to one that every chord of forward gap $d$ is shorter than $\ell$. Work in the band $1/2\le\delta\le d$ and choose $\delta_*$ strictly between its endpoints. Use the four prediction errors and the fifth test $\delta-\delta_*$. Its degree is odd by the gap result. Homotope the fifth test linearly to $\ell-|W-X|$. Both tests are strictly negative throughout the first end of the band and strictly positive throughout the second end. Inside, the uniform bounds and collision exclusions of §7 continue to apply. The same reasoning handles a compact interval of prescribed lengths in $(0,m)$ at once, or a continuous request on the labels with values there. The connected conclusion again follows by clopen degree.

There is also a localized version. Fix any $d_0<1$ with $d_0>0$ and use its minimum chord length in place of $m$. The family can then be found with $\delta>d_0$. Hence the ordered arc from $X$ through $Y,Z$ to $W$ can be required to have arbitrarily small parameter length, provided the chosen physical length is correspondingly small. No bound on the ratio $h/\ell$ tending to zero follows from this argument.

## 9. Verification and the unresolved equality

[MovingProbes.lean](../SquarePeg/MovingProbes.lean) verifies the component implication given essentiality, concentration and acute-angle estimates, algebra of the triangle and disk, power and strip inequalities, and identities for the rectangle and equal-diagonal family. The degree calculations, label-loop argument, boundary limit, convex hull inference and ribbon construction are paper proofs.

The remaining question can now be asked on a family where one midpoint coordinate is identically zero and the diagonal lengths agree. Can one force the excess $h$ to vanish while the base length stays positive? Merely reaching $u=0$ and $u=1/2$ at different tuples cannot answer it. Another approach is to construct an avoiding loop as in §4 for every candidate. Neither step is proved here. A fifth contact or a contact inside a square side still falls short of a corner equality.
