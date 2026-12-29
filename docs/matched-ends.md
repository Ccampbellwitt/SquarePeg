# Matching opposite signs near one collapsing point

This is a paper argument for a positively oriented Jordan parametrization $\gamma$ of period one. Assume that no nondegenerate inscribed square exists. Use the signed distance $\rho$, positive inside. Write the genuine marks and remaining prediction as
$$
 X-Y=i(Z-Y),\qquad W=X+Z-Y.
$$
The cyclic order $\sigma$ is $+1$ if $X,Y,Z$ occur in positive order on the curve, and $-1$ otherwise. The sign of a triple is the sign of $\rho(W)$. Let $r$ be the parameter length from $Y$ to $X$ through $Z$ in direction $\sigma$, so $1-r$ is the gap from $X$ to $Y$ in that direction.

**Local pairing theorem.** There are a single point $p$ on the curve, one order $\sigma$, and one integer triple $(n_X,n_Y,n_Z)$ defined below with the following property. In every open parameter arc about $p$, all sufficiently small positive $r$ admit a pair of genuine triples, one of each sign, with the same $r$, order and integer triple. All six marks belong to that arc. Alternatively, all sufficiently small positive physical side lengths $L$ admit such a pair of that same side length. In either version, on each compact subinterval of the specified range there is a compact connected family of pairs covering the subinterval, with positive minima of both side lengths and of both fourth-corner clearances.

The two versions impose one matching condition at a time. The proof does not identify the ordered bases. It does not require two prescribed global crossings to have the same endpoint.

## 1. The three argument changes

Set $g(v)=\gamma(\sigma v)$ and choose lifts $x<y<z<x+1$ of the marks in this parameter. Define $D_X$ to be the change of argument of $g-X$ from $y$ to $z$. Define $D_Y$ from $z$ to $x+1$ about $Y$, and $D_Z$ from $x+1$ to $y+1$ about $Z$. These are real, continuous, periodic quantities. At a genuine triple write
$$
 D_X=\pi/4+2\pi n_X,\qquad D_Y=\pi/2+2\pi n_Y,\qquad
 D_Z=\pi/4+2\pi n_Z .
$$
There is an exact identity
$$
 D_X+D_Y+D_Z=\sigma\pi,\qquad
 n_X+n_Y+n_Z=(\sigma-1)/2 .
$$

Indeed let $\theta(u,v)$ be a continuous real argument of $g(v)-g(u)$ for $u<v<u+1$ on the real strip. Exchanging endpoints gives $\theta(v,u+1)-\theta(u,v)=m\pi$ for one odd integer $m$. Exchanging twice shows that $m$ is the winding of a loop of chords with fixed parameter gap. Contract the second endpoint to an interior point using a disk homeomorphism with boundary data $g$. Throughout the deformation the two endpoints stay distinct, so this winding is $\sigma$. Now add $\theta(x,z)-\theta(x,y)$, $\theta(y,x+1)-\theta(y,z)$ and $\theta(z,y+1)-\theta(z,x+1)$ to get the identity.

## 2. A fixed label of odd degree

Use the middle parameter $t$ and the gap $0<a<r$ to write
$$
 Y=g(t-a),\qquad Z=g(t),\qquad X=g(t+r-a),\qquad
 F=\frac{Y-Z}{X-Z},\qquad c=\frac{1+i}{2}.
$$
Then $F=c$ is the triple equation. The three argument changes lift the arguments of $1/(1-F)$, $(F-1)/F$ and $F$, respectively. As $a$ tends to zero, $|F|$ tends to zero, and as $a$ tends to $r$, $|F|$ tends to infinity. These limits are uniform for $t$ on the circle and $r$ in compact subintervals of $(0,1)$.

By the [ordered leg degree argument](arms-at-small-scales.md#selecting-a-point-from-a-global-crossing) the inside roots have odd degree modulo two in at least one order. The input there is the odd winding of [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340). To compare coordinates, write $X=\gamma(s)$, $Y=\gamma(s+h)$ and $Z=\gamma(s+u)$. For order $+1$ use $h=1-r$, $u=1-r+a$. For order $-1$ use $h=r$, $u=r-a$. In either case $s=\sigma(t+r-a)$ modulo one, and the earlier normalized map is
$$
 \frac{Z-Y+i(X-Y)}{X-Y}=\frac{(-1-i)(F-c)}{1-F}.
$$
The coordinate changes and nonzero factor preserve mod-two degree.

On a compact band of $r$ all roots are compactly contained away from $a=0,r$. The sign and the integer vector are locally constant on this compact root set, so only finitely many vectors occur. Fix one with odd inside degree at $r=1/2$. Its inside degree stays odd for all $0<r<1$ by homotopy invariance. Here and below, degree on a relatively clopen part of a compact zero set means degree in an isolating open neighborhood. Such a neighborhood exists by compact separation. Excision on short parameter intervals gives invariance even if the isolating neighborhoods vary.

## 3. A dense set of cuts for the middle parameter

Choose $\ell$ from $0,\sigma$ so that $\ell\ne n_Z$. Use parameters of tangencies to open disks disjoint from the curve, in the exterior for $\ell=0$ and interior for $\ell=\sigma$. Such parameters are dense. Take centers in the chosen domain tending to any boundary point and a nearest boundary point to each center.

At any one of these cuts $t$, let the disk have center $b$ and radius $R=|b-Z|$. For sufficiently small $r$ the whole short arc from $Y$ to $X$ through $Z$ lies in the open ball of radius $R$ about $Z$, uniformly in $a$. The two vectors $V=X-Z,Y-Z$ satisfy
$$
 2V\cdot(b-Z)\le |V|^2,\qquad 0<|V|<R.
$$
Their arguments therefore have representatives in the same open sector of width $4\pi/3$ opposite $b-Z$. Close the long arc from $X$ to $Y$ by interpolating those two angles and radii from $Y$ back to $X$ inside the sector and the ball about $Z$. This loop misses the segment $[Z,b]$. Its winding about $b$ is $\ell$, since the interpolated part can be homotoped to the short arc in the ball missing $b$. Its winding about $Z$ is the same. In particular
$$
 |D_Z-2\pi\ell|<4\pi/3 .
$$
Thus $D_Z$ is strictly on one fixed side of $d=\pi/4+2\pi n_Z$ at all chosen cuts for sufficiently small $r$ at each cut. The side is independent of the cut. For any finite list there is a common cutoff.

## 4. Local cancellation for each full integer vector

Take a cell between consecutive cuts in a fixed finite list. For every sufficiently small $r$ the total degree in this cell for the chosen vector, before separating the two signs, is zero.

To see this, move the target $c$ around the circle of radius $1/\sqrt2$ by changing its lifted angle continuously from $d$ away from the common boundary side in §3. Transport the other two lifted target angles continuously using the functions $1/(1-F)$ and $(F-1)/F$ of the moving target. They never vanish or have poles on this circle. At each time select just the roots for which the three changes of argument agree with all three transported values. This is a relatively clopen selection on the moving root set because discrepancies are integral multiples of $2\pi$. It misses the two cut faces by the choice of direction. Truncate $a$ away from $0,r$ by the uniform modulus limits in §2. Thus no selected root escapes. On the resulting compact rectangle $D_Z$ is bounded. After finitely many turns the selected target has no roots. Invariance gives the asserted zero degree. This deformation uses all roots regardless of the position of $W$ along the deformation.

At the original target, square exclusion separates the two signs. Their degrees in this cell agree modulo two. Each stabilizes for all sufficiently small $r$ because roots of the chosen vector cannot cross the cuts. Stable degrees add on any finite refinement by further cuts of the same kind.

## 5. One point for both signs

Choose successively refined finite lists of those cuts with mesh tending to zero. At the first level the inside degrees sum to one modulo two by §2. Choose an odd cell and at every refinement an odd subcell by additivity. Its outside degree is also odd by §4. The nested closed cells meet at one parameter, whose image is $p$.

In any prescribed open parameter neighborhood of $p$, choose a closed cell from this sequence in the neighborhood. Shrink the cutoff on $r$ further so that $t-a$ and $t+r-a$ remain in that neighborhood whenever $t$ belongs to the cell. For every such $r$ both signs have odd degree there. The product of their two independent equations, using a common $r$, has odd degree by the product formula. This gives simultaneous roots.

## 6. Equal physical side length and connected families

Keep that cell and fix a sufficiently small upper cutoff $r_+$ strictly inside the range just obtained. Use $L=|X-Y|$. At $r=r_+$ it has a positive minimum $m$ over all the parameters because the gap is fixed and nonzero. As $r$ tends to zero it tends to zero uniformly. Take any $0<\lambda_1\le\lambda_2<m$. Choose $0<r_-<r_+$ with $L<\lambda_1$ everywhere at $r_-$. For each sign allow $r$ to vary in this band and append a third real equation
$$
 L-\lambda=0,\qquad \lambda_1\le\lambda\le\lambda_2
$$
to the two real equations $F=c$. The resulting degree on the specified sign and vector is odd. Indeed deform the last equation linearly to $r-(r_-+r_+)/2=0$. The last expression retains strict opposite signs at the two radial faces. The first two equations and label restrictions stay fixed. At the end, restriction to the middle slice gives its degree by the product rule, equivalently by freezing the first two equations at the middle slice with the last equation fixed. Taking the product for the two signs now gives odd degree with the same $\lambda$ for both.

For either product problem the selected roots over a compact interval of the common variable are compact. If no connected component met both end faces, compact separation would split this zero set into relatively clopen parts separating the faces. The degree of the part containing the first face would be odd there and zero at the other face, contrary to invariance. Here compact separation follows since components of a compact metric space are intersections of their clopen neighborhoods. This proves connected continuation. Compactness and square exclusion give the claimed positive minima.

For each fixed cell and either common variable one can also take an increasing union of compact connected families covering a half-open interval down to zero. Exhaust that interval by nested compact intervals. Trim each larger connected crossing successively to the smaller intervals by compact separation and take diagonal Hausdorff limits, as in [protected transfers §7](protected-transfers.md#7-at-most-two-missed-points-and-a-square-theorem). This construction is local to the chosen cell. It does not identify the two limits of a single such family as the cell shrinks.

**Remaining issue.** The pairs can be made arbitrarily close to $p$ with precisely equal positive side lengths and with all three integer indices equal. No bound here controls their separation divided by that common side length. Equal side lengths also leave the base positions and directions free. A shared ordered base with complementary contact roles would force a square. Two triples in the same role at an identical ordered base would predict the identical missing point and cannot have opposite strict signs.

## 7. Four distinct genuine contacts at every small prescribed size

**Parallelogram conclusion.** In every neighborhood of the same $p$, for each sufficiently small prescribed $L>0$ there are four genuine boundary marks forming a parallelogram
$$
 W=X+Z-Y,\quad |XY|=L,\quad |YZ|=M,\quad
 |YW|=\sqrt2 L,\quad |XZ|=\sqrt2 M .
$$
Here $|AB|$ denotes Euclidean distance. All six distances are at least $(\sqrt2-1)L$. One can realize both $M<L$ and $M>L$. For either strict inequality a compact connected family of genuine parallelograms covers any compact band of those prescribed sizes. Cyclic relabelling of the parallelogram may be needed for the two inequalities, so these names need not preserve the original triple label or the order on the curve. Collinear placements are allowed. We do not infer that the two families meet.

**The shape constraint.** In the chosen odd cell use the deformation of §4. Take $\alpha=d+\delta v$ where $v\ge0$ and $\delta=\pm1$ points away from the common boundary side. Use the transported angles and
$$
 F=2^{-1/2} e^{i\alpha},\qquad W=X+Z-Y .
$$
The first three marks are genuine throughout the deformation at a root. Write $D=|X-Z|$. Directly
$$
 L=|1-F|D,\qquad M=|F|D,\qquad |Y-W|=|1-2F|D .
$$
Since $|1-2F|^2=2|1-F|^2$ on this circle, the two diagonal identities hold. The triangle inequality gives
$$
 (\sqrt2-1)L\le M\le(\sqrt2+1)L .
$$
This proves the bound on all six distances for every placement in the deformation. Equality $M=L$ holds exactly for $F=(1\pm i)/2$. Both give square placements, so $W$ is off the curve there by hypothesis. A four-contact root in this deformation cannot be a rectangle or a rhombus. At real $F$ the parallelogram can be collinear with distinct vertices.

Take the original cell and $r_+$ small enough to ensure that all four points, whenever genuine, have parameters in the desired neighborhood. Indeed every genuine mark $X,Y,Z$ is near $p$, and $|W-p|\le |X-p|+|Z-p|+|Y-p|$. Use continuity of the inverse embedding for any genuine $W$.

**A connected passage between the signs at fixed first side.** Fix $\lambda>0$ small and impose $L=\lambda$ as in §6. Take the compact band $r_-\le r\le r_+$ used there. For all moving targets the uniform modulus limits permit truncation away from $a=0,r$. The cut faces are still excluded by §3. Stop at a finite $v=T$ with no selected roots, using boundedness of $D_Z$ on the truncated domain. The selected roots including $v$ are compact. At $v=0$ the inside and outside parts have odd degree separately by §6. If no component met both parts on this same face, compact separation would give a relatively clopen part containing all inside roots there and no outside roots there. Its slice degree would start odd and end zero. This is impossible. Thus a compact connected set of genuine triples at fixed $L$ joins the two signs on the initial face. The continuous reading $\rho(W)$ vanishes somewhere on that set, giving four genuine contacts.

**Continuation of four-contact placements.** We can instead fix any of
$$
 S=L,\qquad S=\min(L,M),\qquad S=\max(L,M)
$$
throughout the deformation. For $0<\lambda_1\le\lambda\le\lambda_2$ choose $\lambda_2<(\sqrt2-1)m$ with $m$ from §6 and take $r_-$ so small that $(\sqrt2+1)L<\lambda_1$ on that face. The shape bounds ensure that $S-\lambda$ has the required strict signs on the radial faces at all moving roots. The initial slice degrees on $S=\lambda$ are the same as for $L=\lambda$ since $M=L$ at that target. One may homotope the scalar constraint between these choices there. The same finite $T$ works throughout the band.

Now use $v$ as an additional variable and append the scalar equation $\rho(W)=0$ to the moving-target equations and $S=\lambda$. The resulting mod-two degree in the transported selection is odd. Here are details. First homotope the last equation to $\rho(W)-Cv=0$ for large positive $C$. At $v=0$ no initial root has $\rho(W)=0$ and at $v=T$ there are no selected roots. All other boundary exclusions are unchanged. For some $0<\eta<T$, on the selected roots of the preceding equations over $0\le v\le\eta$ the reading stays away from zero, by compactness over the entire band and square exclusion on the initial face. There the positive part has odd slice degree by invariance from $v=0$. Choose $C\eta>1+\sup|\rho(W)|$ on the compact domain. All zeros of the enlarged problem are then in $0<v<\eta$ on the positive part. Excise to that part and replace $\rho(W)$ there by $1$ by straight interpolation. This preserves the strict signs at $0,\eta$ and has no other boundary zeros. The last equation now fixes $v=1/C$, giving exactly the odd slice degree by the product rule.

Apply compact continuation in $\lambda$ as in §6. The resulting connected family of genuine four-contact placements has fixed strict sign of $M-L$ since equality would be a square. Its lifted angles lie in one open interval between successive square targets. For $S=\min(L,M)$ put the shorter side first and for $S=\max(L,M)$ put the longer side first. A single cyclic relabelling if necessary works throughout each family. A cyclic shift by one step exchanges $L,M$ and the two diagonals, preserving the identities. This proves both assertions. The angle interval can include a real target, and no step proves that all or even some of these four-contact placements have nonzero area.

## 8. A complementary contact strictly between the two bases

Return to the equal-$r$ pairing in §5 with its original labels. There is a third, complementary contact between the two ordered bases. More precisely, for every sufficiently small $r>0$ we can take three distinct bases on the actual curve, written
$$
 Y_j=g(u_j),\qquad X_j=g(u_j+r),\qquad
 Z_j^*=Y_j-i(X_j-Y_j),\qquad W_j^*=X_j+Z_j^*-Y_j,
 \qquad j\in\{+,0,-\} .
$$
For $j=+,-$ the third mark $Z_j^*$ is genuine and the sign of $W_j^*$ equals $j$. The middle base has $W_0^*$ genuine and $Z_0^*$ off the curve. In one real lift $u_0$ lies strictly between $u_+$ and $u_-$. Both base marks therefore have this same strict interlacing. The three placements may be chosen on a compact connected family over any compact band of these small $r$, with the order and the sign of the remaining middle prediction fixed on the family.

To prove this, take a sufficiently small odd cell and shrink the cutoff on $r$ so that the lifts $u=t-a$, $u+r$ lie in one short interval of length less than $1/2$ in the $g$ parameter. Keep the same interval for the convex interpolation below. By making the interval small about the lift of $p$, all predictions are arbitrarily near $p$ by continuity and the displayed formulas. Every genuine mark then belongs to the desired parameter neighborhood by continuity of the inverse embedding.

For a pair in the product problem of §5, $u_+\ne u_-$ since identical bases would give identical predictions. Append a variable $0\le b\le1$ with
$$
 u_0=(1-b)u_++b u_-,\qquad \rho(W_0^*)=0.
$$
On the selected product roots this last reading is strictly positive at $b=0$ and strictly negative at $b=1$. Homotoping it to $1-2b$ gives odd product degree. Compact continuation gives the asserted family, and $0<b<1$ there. Each of the three squares has four distinct vertices since the two genuine base marks have gap $0<r<1$ and the other two are their square predictions. The middle reading $\rho(Z_0^*)$ cannot vanish by square exclusion. Compactness gives positive minima of the three sides, of the three nonzero absolute readings and of both separations $|u_0-u_\pm|$ on the chosen band. Distinctness of marks across different placements is not asserted.

The remaining problem is whether this strict interlacing can persist as the gap shrinks. Coincidence between the middle and an outer ordered base at a positive gap would put both predictions of that base on the curve. The common limiting point at gap zero does not supply such a coincidence.

## 9. Four noncollinear contacts with an exact right triangle at the prescribed length

There is a further use of the same positive-length passage. Keep the moving third point $Z$, but test the **original square prediction**
$$
 V=X-i(X-Y)
$$
in place of $W$. This need not be the fourth vertex of the deformed parallelogram. On the initial face the two predictions agree. Thus the very same compact connected passage in §7 at fixed $L>0$ has both signs of $\rho(V)$, and hence a zero. The continuation argument of §7 applies word for word with $\rho(V)$ in the last scalar equation and $S=L$. It produces a compact connected family of these zeros spanning each compact band of sufficiently small prescribed lengths. At zero the four genuine boundary marks are $X,Y,Z,V$. They lie in the desired neighborhood after shrinking the cell and upper gap bound as before.

To see exactly what this gives, translate by $-Y$ and divide complex coordinates by $X-Y$. In these coordinates
$$
 Y=0,\quad X=1,\quad V=1-i,\quad Z=z,\qquad |z+1|=\sqrt2.
$$
Indeed $|X-Z|^2=2|Y-Z|^2$ becomes $|1-z|^2=2|z|^2$. Three actual contacts are the vertices of a fixed right-isosceles triangle. The fourth lies on the circle through the missing square vertex $-i$. The estimates
$$
 |z|\ge\sqrt2-1,\qquad |z-1|\ge2-\sqrt2,\qquad
 |z-(1-i)|\ge\sqrt5-\sqrt2
$$
follow by reverse triangle inequalities about the circle center $-1$. All six distances in the plane of the original curve are therefore at least $(\sqrt2-1)L$. This set of four points cannot be collinear. Its triangle $X,Y,V$ alone has area $L^2/2$. In contrast, §7 has a midpoint identity that §9 does not assert.

The missing square contact in these coordinates is exactly $z=-i$. Under square exclusion the connected family at positive size must omit this one point of the circle. Equivalently, the angle of $(z+1)/(1-i)$ admits a continuous choice in $(0,2\pi)$ on the whole family. At any fixed compact positive band the distance to the missing value is bounded below. This follows by compactness and says nothing uniform as the band shrinks to zero.

**Limits of this reduction.** On one deformed passage the zeros of $\rho(V)$ and of $\rho(W)$ need not occur at the same parameter. Even their simultaneous vanishing would require a further argument to give $V=W$. A sign change of the argument of $z$ in an arbitrary chart also does not imply $z=-i$. One sufficient target would be to force the circle coordinate to cover the cut value at a fixed positive size. Another is to connect both strict side inequalities of §7 inside one connected family of four-contact parallelograms satisfying its diagonal law.

[The Lean calculations](../SquarePeg/PairedSigns.lean) verify the common-base implication, diagonal law, side bounds, equality targets, intermediate-value implications and normalized contact inequalities. They assume the stated geometric or connectedness hypotheses. The degree, continuation and matching proofs are on paper.

**Why the extra circle point by itself is weak.** For any distinct $X,Y$ on a Jordan curve, each arc from $Y$ to $X$ already contains a point satisfying the circle equation, since $|X-Z|^2-2|Y-Z|^2$ has opposite signs at the endpoints. The additional content here is the fixed-length passage with opposite signs, the transported labels and continuation in a chosen neighborhood. We cannot use the intermediate value argument alone to determine where on that circle the contact occurs.
