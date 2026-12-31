# Empty sectors, rotating sectors and signed probe rows

December 29, 2026

## 1. Scope and conclusions

Keep the starting hypothesis of the [216° side construction](side-passage.md) and fix **the same common positively supported seed** at a sufficiently small initial side. Positive support refers to clopen neighborhoods at all the specified truncations. It does not distinguish one numbered simple root. Keep the additional mark $X$ and all labels. Suppose that the increasing union misses fourth contact and has a shrinking return at $Z=0$. Use the order and localization of [the two projections](double-projection.md) and [nearest-point winding](nearest-winding.md). The following are paper results.

* Every open sector of width **exactly 45°** contains genuine boundary points arbitrarily near zero. This strengthens the result for strictly wider sectors. If a gap of the limiting directions has width 45°, those visits can accumulate against the edges. Section 3 quantifies the required penetration.
* Rotate each circle of radius $r$ by $-\phi(\log r)$, with a smooth phase satisfying $\phi'(u)\to0$ as $u\to-\infty$. In **every** such chart the limiting directions still leave no gap wider than 45°. The total twist can be unbounded. For each fixed excess width there is even a positive uniform tolerance on the absolute pitch in radians per natural log radius.
* There is a separate exclusion when both arms approach the same rotating direction with angular speed at most $\sqrt{2+2\sqrt2}$ radians per natural log radius. It allows reversals, arbitrarily many radial folds and all 360° of limiting directions.
* A single exterior arc suffices if it straightens under an orientation-preserving map whose upper and lower distance factors have ratio at most two.

For example let $u=-\log r$ and take two arms of angles $\sqrt u$ and $\sqrt u+1$ in radians at large $u$. Each has every limiting direction. Replacing $\sqrt u$ by $(7\pi/8)\sin(\sqrt u)$ and the separation by $1/u$ gives a combined limiting arc of length 315°. The rotating test excludes both germs as returns. No claim about a square follows from a local germ alone. Under the starting hypothesis, if every other point passes an earlier exclusion or one here, the original family reaches a square at positive side by [§8 of the two projections](double-projection.md).

## 2. Getting a sweep even at equality

Use degrees for the observer readings. We have
$$
 C-A=i(B-A),\quad Q=B+C-A,\quad s=|B-A|,\quad Q\in\Omega.
$$
Cut away from zero at the original supporting mark. A supporting point itself is excluded by exterior access. On the compact connected pieces trapped as in [§1 of nearest-point winding](nearest-winding.md), the order is $B,C,A$ or $C,A,B$, with middle mark $V=C$ or $V=A$. The signs persist on the original pieces. Each opposite arc closed by its chord has winding zero at the opposite mark, whereas $AB$ closed by $BA$ has winding one at $Q$. In particular the relevant turns are
$$
 \Theta_C(B)-\Theta_C(A)=45,\quad
 \Theta_A(B)-\Theta_A(Q)=315,\quad
 \Theta_A(C)-\Theta_A(Q)=405 .
$$

Suppose the limiting gap is $(0,45)$ in positive coordinates. Its interior subsectors are interior to the domain near zero by the exterior test. At any sufficiently small fixed top side $t$, take trapped pieces from low points tending to zero to $s=t$. Pass to a common order. The middle projections are intervals in the local boundary parameter. Either a subsequence covers every fixed sufficiently near point of one punctured arm eventually, or the projections converge uniformly to zero. This alternative follows by taking any subsequence with a nonvanishing upper bound attained on one side and using the low endpoints.

In the second case the two other projections cover fixed initial segments of opposite arms eventually in the same sense. Indeed their distances from the middle mark at the top are at least $t$, and they straddle it in parameter. Each fixed sufficiently near point on either arm therefore occurs in its assigned role in a positive-side limit with $V=0$. Its side is positive because of the distance to the middle mark. In taking further such limits as the fixed point tends to zero, the sides tend to zero.

In a chart with the gap reduced to $[\epsilon,45-\epsilon]$ the outgoing readings about zero are between $-315-\epsilon$ and $\epsilon$, the incoming ones between $45-\epsilon$ and $360+\epsilon$, and all domain readings between the two extreme bounds. This is the crosscut normalization of [§1](nearest-winding.md). First let the marked points tend to zero, then let $\epsilon$ decrease to zero. At middle $C=0$ the difference 45 forces incoming $B$ to direction 45 and outgoing $A$ to direction zero. At middle $A=0$ the difference 315 forces outgoing $B$ to zero direction, hence incoming $C$ to 90 by the square equation. This uses only closed inequalities for $Q$ in the limits. Thus both arms have single limiting rays, contrary to the earlier gap theorem.

Consequently we can use a swept arm. Choose successively smaller tops $t_j\to0$ and pass to a fixed order and arm. For each top we can choose a nearest witness as far down that arm as necessary, then realize it on a sufficiently late piece. This gives $s_j\to0$ **without** excluding equality $V=Z$ elsewhere on the pieces.

## 3. How far into the 45° gap the curve must go

For the metric argument rotate and if necessary reflect so the chosen arm approaches the lower edge of $(0,45)$. Both the edge assignment and nearest-disk separation in [§2](nearest-winding.md) need only a strictly interior center ray. Take any fixed $0<\beta<20$ degrees. For centers $z=r e^{i\beta}$ obtained there the middle marks satisfy
$$
 V=(p,v),\qquad p/r\to\cos\beta,\quad v=o(p).
$$
Here $p$ is an **unscaled length**. Define $D(Y)=\min(Y_y,Y_x-Y_y)$. For a suitable sequence of configurations on the fixed family,
$$
 p/s\to0,\qquad
 \exists\,T\in\Gamma:\quad s/2\le |T|\le 2s,\qquad D(T)\ge p/8.
$$

To prove this, apply the opposite chord hit and normalize by $s$ as in [§§3–4](nearest-winding.md). Take convergent subsequences. Write $P=\lim p/s$ and use $(a,b),(x,y)$ **in this paragraph only** for the two limiting vectors from $V/s$ to the upper and lower endpoints $U/s,W/s$. The hit has positive height and its displacement from $V/s$ is weakly rightward. Neither endpoint is the hit. Thus $b>0$, $b\ge P+a$, $y\le0$, $x>0$, $a\ge0$ by the same nonnegative dot product argument. In particular $bx-ay>0$. At middle $C$ the angle 45 forces $a=b$, $y=0$, $P=0$. At middle $A$ we have $(x,y)=(b,-a)$, with $a^2+b^2=1$. The limiting prediction is $(P+a+b,b-a)$. It cannot be strictly inside the gap. Its norm strictly exceeds the norms of all three genuine marks, by the squared differences $1+2Pb,1+2Pa,2+2P(a+b)$. Hence a radial ray from the actual prediction inside a fixed closed subsector would miss the chord $AB$ and the short arc $AB$, contradicting its winding. If $P>0$ the prediction is strictly inside. Thus $P=0$ and either $a=b$ or $a=0$.

Now return to actual lengths, writing $U-V=(a,b)$, $W-V=(x,y)$. The strict determinant sign persists. The two endpoint norms divided by $s$ tend to 1 or $\sqrt2$. Suppose neither endpoint gives the claimed penetration $e=p/8$. Since $U_y/s$ and $(W_x-W_y)/s$ have positive limits,
$$
 b-a\ge p-v-e,\qquad v+y\le e.
$$
At middle $C$, rotating clockwise through 45° with the two possible length ratios gives $y=(b-a)/2$ or $y=b-a$. These require $p+v\le3e$ or $p\le2e$, both impossible. At middle $A$, $(x,y)=(b,-a)$ gives
$$
 Q_y\ge p-e,\qquad Q_x-Q_y\ge p+v-2e.
$$
Follow $Q+\lambda(2,1)$ for $\lambda\ge0$. The norm increases and already exceeds both chord endpoint norms. The winding therefore requires a hit $T$ on the short arc $AB$. Both offsets defining $D$ increase by $\lambda$. The arc shrinks to zero. If $\lambda/s$ did not tend to zero, a subsequence of hits would have a direction strictly inside the gap, since $Q/s$ tends to a point in its closed cone. Hence $|T|/s\to\sqrt2$, and $D(T)\ge e$ for late witnesses. This proves the assertion. In particular an actually empty open 45° sector is impossible, even if both edge rays contain marks. The estimate is compatible with $D(T)=o(s)$.

## 4. Slowly rotating gaps

Here phases are in radians. Write $H_\tau(z)=z\exp(-i\tau\phi(\log|z|))$ for $0\le\tau\le1$, fixing zero, and $H=H_1$. Extend $\phi$ outside the local chart. These are orientation-preserving homeomorphisms. We use them to describe paths and directions. The original metric determines the nearest point, triangle, chords and prediction throughout.

**Distortion of the lifted readings.** For $cs\le|T-Y|\le Cs$ with fixed $0<c<C$, $m=\max(|Y|,s)\to0$, uniformly in $\tau$,
$$
 \exp(i\tau\phi(\log m))\frac{H_\tau(T)-H_\tau(Y)}{T-Y}=1+o(1).
$$
If $|Y|\le 2Cs$, apply $|e^{iu}-1|\le|u|$ and the derivative bound separately to both points, using boundedness of $x|\log x|$ on a bounded interval including its extension at zero. If $|Y|>2Cs$, use $|\log(|T|/|Y|)|\le2Cs/|Y|$. The error is bounded by a constant depending only on $c,C$ times the supremum of $|\phi'|$ below $\log((C+1)m)$. Similarly on every fixed bounded disk
$$
 H(\rho z)/\rho=e^{-i\phi(\log\rho)}z+o(1)
$$
uniformly as $\rho\downarrow0$, even for $z$ near zero.

The near-one ratios have continuous small arguments starting at zero. Apply the isotopy to a disk path between the two observed points missing $Y$. Its lifted argument change varies continuously, so its change equals the difference of those two small endpoint corrections. The common rotation cancels and there is no undetected integer turn. All three readings in §2 therefore hold in the image up to $o(1)$. No comparison at $X$ close to an endpoint is required.

Assume a limiting gap of $H\Gamma$ has width $L>45$ degrees. If it is exterior, use the two sequences of straight exterior barriers in the image from [exterior access, §1](side-access.md), and the exterior ray at zero. They exclude apex marks there by the transformed $405+o(1)$ reading, since the small image paths admit only a turn of magnitude less than 360. More explicitly, first take the chart and top side small enough to make the error less than 20 degrees and the paths shorter in diameter than the common barrier reach. Then trap the apex projection between two such barriers near zero as in [§3](side-access.md). At the fixed top it cannot converge to zero by the same cut at zero. This contradicts connectedness from the low points.

Otherwise shrink the interior gap slightly while keeping width strictly above 45. The image crosscut bounds of [nearest-point winding, §1](nearest-winding.md) exclude both middle roles at zero, since their errors can be made smaller than the width margin. Use successively smaller trapped charts and tops. Choose the swept arm and a center as in §3 in the image, using $\beta<20$ degrees with $2\beta<L$. Pull the center back by $H^{-1}$ and take a nearest point in the **original** chosen arm. Use an image test mark of radius $r\cos\beta$ with direction approaching the selected endpoint. In units of $r$, after the common rotation, its distance to the center tends to $\sin\beta$. The open nearest disk misses the pulled-back auxiliary return at angle $\delta$ with $2\beta<\delta<\min(L,180)$, since every possible intersection has radius comparable to $r$ and the limiting distance has a strict margin. The exit circle is remote. Auxiliary separation therefore gives whole-curve nearestness. Uniqueness of the limiting nearest point outside the gap gives $H(V)/r\to(\cos\beta,0)$ in the selected frame.

Use the pulled-back outward ray from the center as a slit. The short arc avoids it. If the straight opposite chord avoided it too, those two paths would be homotopic with endpoints fixed in the complement of the slit, since $H$ identifies that complement with a slit plane. The nearest-radius argument of [§3](nearest-winding.md) in original coordinates forces a hit. Its radius is at least $r$, so
$$
 \sqrt2s\ge r-|V|=(1-\cos\beta+o(1))r .
$$
Normalize by $s$ and rotate by $-\phi(\log s)$. The image of the straight chord converges to the limiting straight chord by the uniform estimate. The whole argument works if $r/s\to0$ because the hit stays a positive distance from the normalized middle mark. Thus the limiting inequalities in §3 apply with $b>P+a$. They exclude middle $C$. At middle $A$ the limiting prediction is strictly inside the image gap since its angle belongs to $(0,45]$. Pull back the radial ray from $H(Q)$. It misses the original short arc $AB$ and by the strict radius comparison in §3 it misses the original chord as well. This contradicts the winding one at $Q$.

**Uniform version.** For any fixed excess $\eta>0$ there is a $\kappa(\eta)>0$ excluding gaps of width at least $45+\eta$ when $|\phi'|\le\kappa(\eta)$ sufficiently far down the chart. Otherwise take examples with bounds $1/j$. In each choose charts and tops small enough for the crosscut and trapping steps, and so the closed portion of the full gap omitting $1/j$ degrees at either edge is free at all radii used. Take a subsequence with converging gap widths and common arm and order. The center and auxiliary angles can be fixed, for instance 10 and 30 degrees. Choose a test mark within $1/j$ degrees of the selected endpoint and sufficiently near zero for the sweep and separation. All the preceding estimates now have errors tending to zero along the examples. The limiting width still exceeds 45, giving the same contradiction. This provides no numerical value of $\kappa$.

A smooth phase can even be obtained from a unit direction $a(u)$ satisfying $\sup_{|h|\le1}|a(u+h)-a(u)|\to0$. Interpolate successive arguments sampled at integer $u$ by the short angular increment times a smooth step flat at both ends. The derivatives tend to zero and the new rotations differ by $o(1)$, leaving the limiting direction set unchanged.

## 5. A faster common direction

Assume every actual boundary point $Y$ near zero satisfies
$$
 Y/|Y|=e(|Y|)+o(1),\quad e(r)=\exp(i\phi(\log r)),\qquad
 |\phi(u)-\phi(v)|\le K|u-v|,\quad K=\sqrt{2+2\sqrt2}.
$$
The two arms may reverse, fold and turn indefinitely. This bound is about 87.3° per doubling of radius. Put $L=\sqrt{1+K^2}=1+\sqrt2$. In the straightened plane $H(Y)=Y/e(|Y|)$ both arms approach the positive ray.

**What a noncollapsed limit permits.** Put $M=\max(|A|,|B|,|C|)$. Take any sequence with $M\to0$ and $s/M$ bounded below by a positive constant. Divide by $M$ and rotate by $1/e(M)$. Pass to limits of the corners and, by compactness on bounded log intervals and a diagonal subsequence, of $\phi(\log M+u)-\phi(\log M)$. The limiting phase $\psi$ has the same Lipschitz bound. Write
$$
 E(r)=r\exp(i\psi(\log r)),\quad E(0)=0.
$$
The scaled central curves converge uniformly on bounded radius intervals, including zero by preservation of radius. Every genuine limiting mark lies on $E$. The rescaled straightening maps, in these rotated input coordinates and with output divided by $M$, likewise converge uniformly on bounded disks. Every fixed positive radius on $E$ is approached by genuine marks, by continuity on either arm.

For $0<r<u$,
$$
 |E(u)-E(r)|^2\le (u-r)^2+K^2ru\log^2(u/r)< L^2(u-r)^2,
$$
since $2\sinh(t/2)>t$ for $t=\log(u/r)>0$. The strict bound also holds at zero. Use the same letters for limiting corners and side. The genuine radii are distinct. If $A$ were radially extreme, the other extreme would be at distance $s$ from it. The two successive distances in radial order would sum to $(1+\sqrt2)s$, strictly less than $L$ times the radial span, which is at most $Ls$ after multiplication. Thus $A$ is radially middle. Also $C$ cannot be zero. That would give $B=(1+i)A$ and an angle change of at least $\pi/4$ with radius ratio $\sqrt2$, but $K\log\sqrt2<\pi/4$. For example $K<2.2$, $\log 2<0.7$ and $\pi>3.1$ suffice.

The fourth corner $Q$ cannot lie on $E$. Otherwise order all four by radius. If the extremes are opposite, the successive distances sum to $(2+\sqrt2)s=L\sqrt2s$, and the radial span is at most $\sqrt2s$. If they are adjacent, the sum is at least $3s$ and the span at most $s$. Both violate the strict bound. These estimates include the endpoint value of $K$.

**Sweeping and nearestness.** Along a collapsed sequence $s/M\to0$ all four radii divided by $M$ tend to one. Together with the preceding alternatives, this gives a uniform positive lower bound on $|A|/M$ and $|C|/M$ in a small chart, including at positive-side limits. Thus we may sweep either $V$ or $A$ on an initial arm using the trapped pieces in §2. We can take successively smaller charts and tops so $M\to0$.

Outside a fixed narrow cone around the straightened positive ray the side near zero is either interior or exterior. On the swept arm take the center
$$
 z=r e(r)(1\pm i/10)
$$
with the sign away from the other arm in the auxiliary closure of [nearest-point winding, §2](nearest-winding.md), using the negative real return in the straightened chart. Indeed the two image arguments have opposite signs and magnitude between $0.08$ and $0.12$ radians, by the error bound $K\log\sqrt{1.01}<0.012$ from $\pm\arctan(1/10)$. The circular arc through the negative ray joining them crosses the return once and misses the chosen arm.

A test mark of radius $r$ bounds the nearest distance by $(0.1+o(1))r$. In this disk the radius lies between $0.89r$ and $1.12r$ and the argument relative to $e(r)$ has magnitude below $0.22$ radians for late choices. The straightening adds less than $0.27$ radians, so the disk misses the auxiliary return. Separation gives nearestness on the whole boundary. Realize the nearest marks by the sweep. We have $r$ comparable to $M$ by the lower bounds for $A,C$.

**The collapsed alternative.** If $s=o(M)$ every point on any chord of the corners has straightened angle $o(1)$ by the Lipschitz bound. The path $\gamma(t)=t e(t)(1\pm i/10)$ from $t=r$ to a fixed small $t_0$ stays clear of those chords and the boundary by its angular margin.

* If the wide side is interior, use the middle mark. The short arc and its opposite chord form a loop of winding zero at $z$, by moving the observer out along $\gamma$ to its fixed endpoint beyond the shrinking loop. Replacement therefore preserves the nonzero whole-curve winding at $z$. The radius from the nearest mark to $z$ misses the replacement loop by [the nearest-disk argument](nearest-winding.md), contradicting zero complementary winding.
* If the wide side is exterior, use the apex $A$. Close a small disk path from $Q$ to $C$ by $CQ$. Its winding at $A$ is one, since the path turns 405 degrees and the chord returns through 45 degrees clockwise. Put $u=C-A$, $w=Q-A$, $c=z-A$. Then $u\cdot w=|u|^2=s^2$ and $2u\cdot c\le s^2$ by nearestness. Every point of the translated chord $[u,w]$ has dot product $s^2$ with $u$, whereas every point of $[0,c]$ has dot product at most $s^2/2$. The nearest disk is exterior, so the radius misses the disk path as well, including at $A$ by choice of the path. Move the observer to $z$ and then along $\gamma$. At the fixed endpoint the shrinking loop has winding zero, a contradiction.

**The noncollapsed alternative.** Pass to the limits above. If the wide side is exterior, all sufficiently small domain points in the straightened chart have angles tending to zero, since every fixed narrower cone has the same exterior complement near zero. Thus $Q$ would lie on $E$, impossible. In the interior case use the middle mark. The limiting center $z$ is off $E$ by its angular margin and has positive radius. We show that the radial portion of $E$ joining $A,B$, closed by its straight chord, must have nonzero winding at $Q$ or $C$.

* At middle $A$, the positive short arc $AB$ closed by its chord has winding one at the actual prediction. The limit $Q$ is off $E$ and off the limiting chord.
* At middle $C$, the positive short arc $BA$ through $C$, closed by its chord, has nonzero winding at the actual center. Indeed the complementary loop has winding zero there, by moving from $C$ along the nearest radius. The strict acute angle excludes a hit of the chord even at the center. In the dot product proof of [§3](nearest-winding.md), a hit would force both convex coefficients to be $1/2$, where strict positivity of the cross term gives a contradiction. The same proof excludes the limiting chord from $[C,z]$.

In either case, straighten the actual short arc at its own scale. The whole arc lies in a narrowing cone about the positive ray, since its unscaled diameter tends to zero, even if its diameter divided by $M$ diverges. The transformed observer has nonzero limiting radius and lies outside that cone. Replace the arc within the convex cone by the segment joining its endpoints, allowing zero in the cone. Pull back and retain the original straight chord. In the limit the replacement gives exactly the radial portion of $E$ between the two endpoint radii. Uniform convergence of the inverse maps on this bounded segment and clearance from the limiting observer preserve winding. At middle $C$ move the limiting observer from $z$ to $C$. The open nearest disk misses all of $E$ by approximation at each fixed radius, and $C$ itself is outside the radial portion because it is radially extreme. We already excluded the chord. This proves the assertion.

Finally write $P=Q$ or $C$ for the resulting observer. The ray from $P$ opposite the internal bisector of $PA,PB$ misses the chord and must meet the radial portion at some $T$. Its direction has negative dot product with both endpoint vectors, so $|A-T|>|A-P|$ and $|B-T|>|B-P|$. But
$$
 (1+\sqrt2)s=|A-P|+|B-P|<|A-T|+|T-B|
 <L\big||A|-|B|\big|\le Ls .
$$
This contradiction finishes the exclusion on the original family.

## 6. Straightening a single exterior arc

Another exclusion works **without any free sector**, including in the rotated plane. Suppose an orientation-preserving homeomorphism $H$ near zero sends an exterior access arc to a straight radial segment. Suppose on the chart
$$
 l|x-y|\le |H(x)-H(y)|\le L|x-y|,\qquad 0<l,\qquad L\le2l .
$$
Such a point cannot be a shrinking return. For a local homeomorphism the side of the transformed curve is understood locally. Equivalently, restrict to a closed round subdisk and extend across its exterior by the Jordan–Schoenflies theorem, preserving orientation. All estimates use the smaller chart.

Write $Y'=H(Y)$. Use radians here. Take any sufficiently small configuration with the whole circle of radius $s$ about $C$ in the chart. Each positive quarter-circle on it has image argument increment about $C'$ of magnitude at most
$$
 \frac{L\pi s/2}{ls}\le\pi .
$$
Indeed the length of a path at distance at least $d$ bounds $d$ times its absolute change of argument, by arclength parametrization. Its endpoint images cannot lie on the same ray, since their separation is at least $l\sqrt2s$, while the radial spread is at most $(L-l)s$. As the starting direction varies the increment is continuous and never zero. Four consecutive increments sum to $2\pi$, so every one is positive.

Take the quarter-circle **from $A$ to $Q$ about $C$**. The two radii in the original plane are perpendicular and positively ordered. Thus
$$
 \det(Q'-A',C'-A')=\det(A'-C',Q'-C')\ge0.
$$
The image of the segment $QC$, traversed from $Q'$ to $C'$, has length at most $Ls$ and stays at distance at least $ls$ from $A'$. Its turn at $A'$ has magnitude at most $2<\pi$, hence is nonnegative by the determinant. The original small disk path from $Q$ to $C$ followed by the segment back to $Q$ winds once at $A$ by the 405° reading. Its image still winds once. The image disk path therefore turns by **at least** $2\pi$. A straight exterior slit at $A'$ of fixed reach forbids even equality. Apply the two sequences of exterior barriers in [§1 of exterior access](side-access.md) in the image, using the slit at zero as well, and trap the original apex projection as in §4. This forces a contradiction.

In particular an exterior curve $r\exp(i\phi(\log r))$ with $\phi$ Lipschitz of constant $K\le1/\sqrt2$ suffices, even with unlimited total turn. Untwist by §4. In orthonormal radial and tangential frames the differential away from zero is a shear with entry of absolute value at most $K$. Both it and its inverse have operator norm at most $(\sqrt{4+K^2}+K)/2\le\sqrt2$. For Lipschitz phases, first smooth on the log line preserving the bound, apply the estimate on segments with a split at zero if necessary, and pass to the pointwise limit for the map and inverse. An extension constant beyond the outer radius gives these estimates on the whole plane. Thus one can take $L=\sqrt2$ and $l=1/\sqrt2$.

## 7. Signed degree in Lean

[TurningSectors.lean](../SquarePeg/TurningSectors.lean) uses the existing [integer potential](../SquarePeg/JumpPotential.lean) and [clopen index](../SquarePeg/JumpWeight.lean). For a continuous scalar test $f$ on $B\times[0,1]$ and a continuous integer jump $j$ on its zeros, suppose $j$ vanishes at top zeros. The metric base $B$ may be disconnected or a circle. Extend $j$ to a real weight $w$ by Tietze. The phase equal to one on the nonpositive side and $\exp(-2\pi i w)$ on the positive side has a real lift on the top by pasting zero to $-2\pi w$. Divide out the top phase, apply the [normalized height](../SquarePeg/NearestWinding.lean) and add back the top lift. This gives an integer potential on the two closed sides with jump $j$. No global lifting hypothesis on the cylinder is imposed.

* Each interval index is defined independently as the signed clopen crossing weight on the pulled-back scalar test. It equals the initial minus final potential. On a path of constant zero multiplicity $m$ it is $m$ times the change of the positive-side indicator. This fixes the sign and includes tangencies.
* If the two endpoint faces have no charged zeros, fiber degree is a continuous integer function of the base, including for a clopen selection of the zeros. Apply this in [§5 of the two projections](double-projection.md) with $f=W_X-180$ over the allowed carrier base, on the arc $BC$. Its endpoint signs come from 90 and 270. The indicator of the selected clopen part keeps the signed multiplicity of $X$.
* For two height readings on the zeros of a continuous probe residual on a flattened cylinder, assume continuous projections, phases one there and diagonal height zero on top hits. Lean constructs the continuous integer jump $D(D-S')$. The independently defined signed degrees on any finite chain of paths forming a closed row sum to zero. This includes curved rows, with zero-weight connecting intervals allowed. The sum reduces to signed endpoint terms when the multiplicity is constant at the zeros of each piece. A deformation of an isolating row preserves its index if no charged zero crosses either end.

The last result applies to a cylinder with the specified projections. It does not automatically turn the separate physical side cutoffs into such a row. One still needs the geometric comparison with a common gap collar, including extension by zero across excluded probe subsets, the joint marked product formula, the orientation match between projections, the folded cluster comparisons and the Jordan-curve input. Lean separately checks the finite penetration and radius inequalities, the dot-product distance comparison, and the contradictions from the two and three successive radial distance bounds in §5. Sections 1–6, including the selection of nearest marks and the passage to limits, are paper arguments. General singular ends and construction of a starting family on an arbitrary Jordan curve remain open.

## Review record

The lead developed the rotating-sector argument, checked the estimates and integrated the signed degree construction. Gauss and Erdős independently examined equality and the lost sweep. Erdős supplied the penetration bound. Gauss checked the lift under rotation and the nearest-center comparison, and improved the exterior distortion bound using quarter-circles. Euclid investigated extra readings at the marked diagonal. Their transport through the initial folded clusters is left for verification. Ramanujan derived the radial inequality and the exterior four-point bound. The lead extended that bound to both sides. Erdős and Ramanujan checked the extension. A loop outside a circle could still wind about a point inside it, so the final proof uses the bisector ray suggested by Ramanujan and the radial inequality. Gauss and Erdős reviewed the sector and exterior arguments. A proposal based on just one nearly straight annulus was set aside because later radial reentries can be nearer than a swept mark. Several geometric and degree roles were combined in this session. A separate full team review of all the geometric input has not run.
