# Connecting both shrinking branches and forcing a square on folded arcs

December 29, 2026 · Square Peg research

**Status.** A new continuation connects both shrinking branches at fixed positive base length through centered rhombi, keeping the diagonals perpendicular. A separate width test proves a genuine square with a positive size bound for two separated arcs that can fold arbitrarily. The unrestricted square peg conjecture remains open.

## 1. What the two branches now have in common

Use the [fixed-base notation and degree input](normal-sweep.md), §§1–5. Take an embedded positive period-one curve. Use ordered marks $X,Y,Z,W$ with the forward gap $W\to X$ greater than half a period. Fix $|W-X|=L>0$. Assume for these continuations that there is no inscribed square and that $L$ is less than the minimum half-period chord. In the direct similarity sending $X,W$ to $0,1$, write the two other marks as $y,z$ and $w=z-y=a+ib$. Put $A=1-y$, $B=-z$. The physical midpoint displacement in the base frame is $L(a-1,b)/2$.

On $B=iA$ the predictions are
$$
 y_0=\frac{1-i-(1+i)w}{2},\qquad z_0=\frac{(1-i)(1+w)}2.
$$
A square in this branch is exactly $w=1$. The previous inward test gave either a real contact with $-1<w<1$, $w\ne0$, or an upper and a lower contact on every circle $|w|=\rho$, $0<\rho<1$. A negative ratio reverses the side. It cannot be connected to $w=1$ inside the real line without passing through a collision.

**New result in the second case.** Fix any $0<\rho<1$. One compact connected set of actual contacts at the same $L$ contains all the following.

- An upper and a lower contact at $|YZ|=\rho L$ with equal perpendicular diagonals.
- A real contact with $w>1$ with equal perpendicular diagonals.
- Two centered rhombi of side $L$, one with $|XZ|<|YW|$, the other with $|XZ|>|YW|$.

Throughout the set the diagonals are perpendicular and the six distances have a positive minimum. There are also connected subsets in the parallel-side locus $b=0$ running from $w=\rho$ through $w=1$ to $w>1$ with each of the two weak diagonal inequalities. A single connected union can cover every $0<\rho<1$ with uniform separation on compact stages. The restriction $|YZ|=\rho L$ applies to the specified witnesses, not to every contact between them.

This puts both midpoint equalities at actual placements of size $L$. At those placements the two diagonal lengths can still differ. Section 5 gives a way to keep the diagonal lengths equal as well for a geometric class of arcs.

## 2. Proof of the perpendicular continuation

For the upper branch let $0\le t\le1$ and impose $B=itA$. Maintaining $z-y=w$ determines
$$
 y=\frac{-w-it}{1-it},\qquad z=\frac{-it(1+w)}{1-it},
 \qquad 1-y=\frac{1+w}{1-it}.
$$
Here $t$ is the diagonal length ratio. At $t=1$ these are the exact predictions of §1. At $t=0$ one would have $Z=X$, impossible since no adjacent pair can then agree on our paths. For the lower branch use $\tilde y=1-\bar z,\ \tilde z=1-\bar y$. This is a change of targets in the same label variables. Its side ratio is $\bar w$, its diagonal ratio is $1/t$ for $t>0$, and it agrees with the upper target at $t=1$ when $w$ is real.

Take $R>\max(1,\operatorname{diam}(\Gamma)/L)$. The target path in the $w$ plane runs from $-1$ to $-\rho$, around the upper semicircle to $\rho$, then along the real line to $R$. Take its product with $0\le t\le1$. The possible adjacent collisions are excluded by
$$
 (1+t^2)|y|^2=a^2+(b+t)^2,\qquad
 (1+t^2)|1-z|^2=(1-tb)^2+t^2a^2.
$$
Here $0\le b<1$ and $w\ne0$. Order excludes any opposite collision. In particular the swap at $w=-1$ is impossible, and the $R$ end is beyond the diameter. The reflected family has the same separation properties. On any closed ratio band inside $(0,1)$ these are compact tests. The base-length equation and the gap cut are as in the fixed-base proof. We use the same four position errors and the single length error, with two extra target parameters. There are no label-boundary roots.

**The boundary calculation.** On $t=1$ the semicircle carries odd degree by the inward test. The negative and small positive real parts are free by hypothesis. The outward ray $1<w\le R$ has odd degree by the previous fixed-base result. All corners of the parameter rectangle are free. For every relatively clopen part of the compact root set the two boundary degrees agree modulo two. Indeed isolate that part by a neighborhood missing the remaining roots on its closure. A relative transverse approximation counts endpoints of a compact one-manifold. This works for continuous embeddings because only the map of errors needs approximation inside the isolating neighborhood.

The same boundary calculation cut at $w=\rho$ and $w=1$ equates these two degrees with the degrees on each of those cuts as $t$ varies. No corner roots arise on these cuts, since $t=1$ there would be a real inward contact or a square. At $w=1$ the identity $z-y=1$ centers the diagonals. The lengths of both legs are one since
$$
 |y|^2=(w^2+t^2)/(1+t^2),\qquad |1-z|^2=(1+t^2w^2)/(1+t^2)
$$
on the real slice. The two centered shapes have opposite strict diagonal comparisons because $0<t<1$ there, before reflection.

Glue the two compact root sets at their common outward $t=1,w>1$ slice. The gluing respects all four labels and the complete predictions. Charge any clopen part by the degree of its outward portion. Its restrictions to the two rectangles have the same charge. Every odd part meets all four specified tests in §1. Subdivide successively by all clopen sets, keeping an odd piece each time. Compact metric spaces have at most countably many clopens, and the intersection lies in a single component. It meets all the closed target sets by compactness. Inside each odd piece the real rectangle $\rho\le w\le R$ separately supplies a connected subset from $w=\rho$ to the outward part. Otherwise a clopen separation inside that rectangle contradicts the boundary count. Take subsequential Hausdorff limits to retain these connected subsets in the selected component.

The same argument on just the real rectangle proves the two parallel-side crossings **assuming only the absence of positive inward real contacts**. The entire real segment of a crossing has vanishing normal error. In particular one can keep that midpoint coordinate zero while the other changes sign and perpendicularity is exact. Equality of diagonal lengths is the equation left over.

### A common component for all positive ratios

Here are details because merely finding a component separately for each radius would not suffice. In the actual ordered label space let $K_n$ be the compact image of both rectangles for all $\rho\in[1/n,1-1/n]$, $n\ge2$. These sets are nested. The fixed compact outward test $E$ is common to them. A clopen subset of $K_n$ pulls back to a clopen part of each relevant rectangle. Its charge is the degree on the corresponding part of $E$, independent of $\rho$ and the chosen sign.


Define $S_n$ by deleting from $K_n$ all clopen sets whose every clopen subset has charge zero. It is a nonempty compact union of components. Any clopen set disjoint from $S_n$ has zero charge on all its clopen subsets by a finite cover and disjoint refinement. A component in $S_n$ must meet every required closed target at every radius in its band. Otherwise clopen separation gives a neighborhood of the component missing that target, contrary to the degree comparison on every subpiece. The real crossings follow by taking limits in shrinking clopen neighborhoods using odd subpieces.

Every component in $S_{n+1}$ meets $S_n$. Otherwise separate it from $S_n$ by a clopen neighborhood in $K_{n+1}$. Every clopen subpiece restricts on $K_n$ to a clopen part disjoint from $S_n$, hence has zero charge on $E$, a contradiction. Choosing components backwards through any finite number of stages now gives nested components. Thus the closed sets $S_j\cap K_2$ have the finite intersection property. Choose a common point. Its components in each $K_n$ increase with $n$, so their union is connected, covers both signs at every positive ratio below one, and never contains a collision. The union has no uniform lower bound for $|YZ|$ as $\rho$ tends to zero.

## 3. A genuine inward contact if the long gap may move

There is also a way to reach both signs **with both diagonal equations exact** at one prescribed base length $L$, provided the identity of the long gap may change. Start with the real outward test $w>1$ over physical base lengths $\ell\in[\epsilon,L]$. It has a compact connected family covering this interval by the fixed-base degree. At $\ell=L$ the opposite side exceeds $L$. At $\ell=\epsilon$ it is uniformly shorter than $L$ for small enough $\epsilon$. Indeed the forward arc from $X$ through $Y,Z$ to $W$ has parameter length below $1/2$, so its diameter tends uniformly to zero with the chord by inverse continuity and uniform continuity. On this connected family some opposite side has length exactly $L$.

Relabel that tuple by the half-turn $(X,Y,Z,W)\mapsto(Z,W,X,Y)$. This preserves the cyclic order and diagonal equations. The new side ratio is $1/w\in(0,1)$ and the new base has length exactly $L$. Its long gap is now $Y\to Z$. A connection from this witness to the original outward sign inside the real equal-perpendicular locus has not been proved. In particular, if all four parameters stay in a sufficiently short arc, the identity of the unique long gap cannot change continuously.

## 4. Lifts and a common location for the two signs

The next strengthening concerns the exact-diagonal ends of the continuation. It does not assert that the whole connecting set stays in a small interval.

For a positive embedding let $\chi(P,Q)$ denote a continuous chord argument on ordered parameter lifts $p<q<p+1$. It satisfies
$$
 \chi(Q,P+1)=\chi(P,Q)+\pi,\quad
 \chi(P+1,Q+1)=\chi(P,Q)+2\pi .
$$
These identities follow by simultaneous lifting during the isotopy to an ellipse used in [the degree calculation](normal-sweep.md). The differences are constant integer shifts and agree with the positive circle. Here adding one denotes a period of the parameter.

Take the five arguments of $XY,XZ,YZ,YW,ZW$, each measured relative to $XW$ by subtracting its lifted argument. At a square require the actual real differences to be exactly
$$
 (-\pi/2,-\pi/4,0,\pi/4,\pi/2).
$$
This cut on the square roots is clopen and invariant under cyclic rotation by the exchange identity. The final standard ellipse square has these values, for instance by continuing its four positive axis-aligned square marks from a circle. Therefore the half-gap square count in the quotient still gives odd degree on this cut. Continue the five target angles along the rectangle ray and transfer to the length test as before. All five ratios are nonzero at roots. The cut is a restriction on the root set and can be imposed by excision, without adding five extra equations.

For the inward test one can pass directly from the rectangle ray to the path $1\to\rho\to-\rho\to-1$. On the upper path use
$$
 (y,z)=(y_0(w)-iT,z_0(w)),\qquad T\ge0 .
$$
On the lower path use $(y_0(w),z_0(w)-iT)$. In the upper case $z-y=w+iT$ is nonzero, $y\ne0$, $z\ne1$, and the terminal value $w=-1$ gives $z=0$ and hence no ordered root. The lower case is its reflection. The far $T$ face is free by bounded size. At $w=1$ vary the two downward shifts continuously between shifting both equally and just one. The initial square and the far ends stay free. On these parameter domains the target angles continue from the square. For precision, $z_0=0$ on the upper terminal face, but $z_0$ has no other zeros there or in the open path, and the face has a free collar by compactness. The same applies to $1-y_0$ in the lower deformation. Thus one may truncate before that face. The boundary formula transfers odd degree on the selected lift to each path.

Under absence of real inward contacts the two open semicircles separately carry odd degree on these very lifts. In the unit disk the four ratios $y_0,z_0,1-y_0,1-z_0$ stay in open half-planes obtained by rotating the right half-plane through $\pm\pi/4$, hence their principal arguments continue. The remaining argument, that of $w$, lies strictly in $(0,\pi)$ on the upper branch and $(-\pi,0)$ on the lower branch. In particular neither selected shrinking chord makes unbounded extra turns relative to the base.

### Why the two branches can be localized together

On the upper semicircle observe $T_0=Y$. On the lower semicircle observe $T_0=Z$. The real change of argument on the long arc $W\to X$ about this observer equals
$$
 \pi+\chi(X,T_0)-\chi(T_0,W)
$$
by the exchange identity. In the selected lifts this is the ordinary positive angle at the observer. For upper $w=a+ib$, $|w|=\rho$, the cotangent of that angle is
$$
 \frac{\rho^2+a+b}{1+a+b}
 =1-\frac{1-\rho^2}{1+a+b}\in[-\rho,1).
$$
Indeed $1+a+b\ge1-\rho$. The lower case uses $-b$. Thus both angles lie between $45^\circ$ and $135^\circ$, strictly at each end. At the upper deformation $y=x-id$ with $x\ge0$ and $d\ge1-x$ so its sight angle stays at most $135^\circ$. Use reflection for the lower deformation.

A finite set of tangencies to interior open disks can therefore be used as forbidden observer parameters at all sufficiently small $L$. Here are the details. The entire complementary short arc has diameter $\eta(L)\to0$ uniformly. At such a tangency of disk radius $R$, all short-arc rays from the observer lie in a sector opposite the center of aperture at most $\pi+2\arcsin(\eta(L)/(2R))$, by squared distance to the center. Replace the short arc by a path in that sector inside its small ball, missing the observer. This replacement misses the segment from the observer to the center. The long arc misses the same segment. For $\eta(L)<R$ the new loop has winding one at the center, by deformation inside the small ball, and hence winding one at the observer. Its long-arc change is at least $\pi-2\arcsin(\eta(L)/(2R))$, greater than $3\pi/4$ for sufficiently small $L$. This contradicts the lift bound. The argument is uniform for a finite set of disks.

To synchronize the two choices, first use $Y$ as observer for **both** deformations at $\rho\le1/10$. In the lower deformation $y=y_0$ is fixed as the auxiliary depth changes. On its small semicircle the sight angle differs from $\pi/2$ by at most $2\arcsin(1/10)$, since each observer-to-endpoint vector differs from that for $w=0$ by at most a tenth of its reference length. On the real stems the bound is $3\pi/4$. The same bound holds in comparing the two initial rays at $w=1$. Thus in each interval between successive cuts the two degrees agree with the same localized rectangle degree. Some interval carries odd degree for both.

At fixed small $L$ let $\rho$ tend to zero. Both middle marks converge along subsequences to the same mark of each limiting tuple since their distance is $\rho L$, and the limit observer angle is $\pi/2$. Such a limit cannot be on a cut. Consequently for sufficiently small $\rho$ both labels of every selected root lie in the same cut interval. We can now switch the lower observer to $Z$ and continue the localized degrees to every $0<\rho<1$ by the preceding bounds. Compact bands in $(L,\rho)$ give connected pairs of witnesses by product degree and clopen selection. Their base placements may differ.

If absence of real inward contacts persisted at **all** sufficiently small $L$, take nested finite sets of these disk cuts with mesh tending to zero. Such tangencies are dense by taking interior centers near each boundary point and nearest boundary points. At each stage the localized degrees are constant for sufficiently small positive $L$ by continuation on closed bands. Refine the preceding odd interval and select an odd child by additivity. The selected closures shrink to a common parameter. In any neighborhood of that parameter both signs therefore occur for every sufficiently small $L$ and every $0<\rho<1$, with all four marks there by uniform short-arc shrinkage. This is a common location in the limit. It supplies neither a common tuple at a fixed scale nor a bound on the cell width divided by $L$.

## 5. A square theorem for two arcs that can fold

Here is a sufficient geometric condition for the simultaneous zero. It needs no differentiability, monotonicity of either arc, or global square-exclusion hypothesis. The base length in this part is selected by the proof within a positive closed interval.

Take two disjoint subarcs of the Jordan curve. In a common orthonormal frame the upper arc runs from horizontal coordinate $B_0$ to $A_0$, and later the lower arc runs from $A_0$ to $B_0$. Interior points may double back. For every upper point $P$ and lower point $Q$ suppose
$$
 0<m\le P_y-Q_y\le M.
$$
Choose $A_0+M<u<v<B_0$. At a station $s$ use two horizontal windows
$$
 I_R(s)=[s-(M-m),s],\qquad I_L(s)=[s-M,s-m].
$$
A width in a window means the vertical difference of an upper and a lower point whose two horizontal coordinates belong to that window. Their horizontal coordinates need not be equal.

**Width reversal theorem.** Suppose every left width at $u$ is at most every right width at $u$, and every left width at $v$ is at least every right width at $v$, or the reverse pair of comparisons. Then the curve inscribes a square in the given cyclic order, with side in $[m,M]$.

For example take $A_0=0$, $B_0=12$, $m=2$, $M=3$, $u=5$, $v=11$. The lower arc can fluctuate in $[-0.05,0.05]$ and the upper in $[2.1,2.9]$. Require the upper arc to stay in $[2.1,2.2]$ above horizontal intervals $[2,3]$ and $[10,11]$, and in $[2.8,2.9]$ above $[4,5]$ and $[8,9]$. These are inequalities on all visits. They permit repeated horizontal folds. The theorem gives a side between two and three.

### Proof

Choose $X,Y$ in that order on the upper arc and $Z,W$ in that order on the lower. Allow equality of consecutive labels temporarily. For $a>0$ impose
$$
 W-Y=i(Z-X),\qquad Z-Y=a(W-X),\qquad \max(X_x,W_x)=s .
$$
These are five real equations on the two ordered label triangles and $a$. The diagonal equation keeps equal lengths and perpendicularity exactly. The second equation keeps the normal midpoint error identically zero.

Write $x,y,z,w$ for the *horizontal coordinates only* in this proof, and put
$$
 q=X_y-W_y,\quad q'=Y_y-Z_y,\quad R=X_y-Z_y,\quad S=Y_y-W_y.
$$
All four numbers are in $[m,M]$. The equations give $q'=aq$ and
$$
 w-y=R,\quad x-z=S,\quad
 x-y=\frac{aR+S}{1+a},\qquad w-z=\frac{R+aS}{1+a}.
$$
Thus all four horizontal separations from the left marks to the right marks belong to $[m,M]$. The two remaining pairs are separated vertically by at least $m$. In particular no two vertices can meet. It follows directly that $x,w\in I_R(s)$, $y,z\in I_L(s)$. The station margins exclude the required parameter endpoints. Also $m/M\le a\le M/m$, so choose a slightly larger compact positive interval for the ratio test.

For each $s$ the mod-two degree of these equations is odd. Deform heights to two constants differing by $h\in[m,M]$ by linear interpolation. Every cross-arc vertical difference stays in the band, so the boundary exclusions persist. With heights fixed, deform the horizontal coordinate functions to the affine traversals of their intervals, keeping endpoints. All the bounds still apply, even if intermediate arcs cease to be injective. The two same-arc label collisions remain impossible by horizontal separation. At constant heights $a=1$ and $x=w=s$, $y=z=s-h$ are forced. To see ordinary transversality replace the maximum by $x$ on the flat stage, since $x=w$ at every root of the other equations. The vertical ratio equation fixes $a$ with nonzero derivative $h$ up to sign, the diagonal equations fix $w-y=x-z=h$, and the horizontal ratio then gives $2(x-w)=0$. Together with $x=s$ this is a nonsingular linear system after eliminating $a$. The root is in the required order.

Clopen degree continuation gives one compact connected family covering $[u,v]$. At its end stations $q'-q$ has opposite weak signs. Somewhere on that same family $q'=q$, hence $a=1$. Both midpoint coordinates now vanish, the diagonal equation still holds, and the polygon is a square. In fact with $p=w-x$ at that placement, $R=q+p$ and $S=q-p$. Therefore $m\le q-|p|$ and $q+|p|\le M$, which put the side $\sqrt{p^2+q^2}$ in $[m,M]$.

Only the width comparisons **on the actual end solutions** are used. The separate windows are a sufficient way of checking them without already knowing those solutions.

## 6. Why the same limiting triangle is insufficient

The following explicit example is local in the opposite-side ratio. It tests a possible shortcut and does **not** satisfy the half-period chord assumption of §1. It has squares at other sizes.

Put $\delta=10^{-4}$, $A=1/2+\delta$, $R=1/2-\delta$. Traverse the polygon
$$
 (-A,\delta),\ (-R,-\delta),\ (-0.04,-0.52),\
 (0,-0.5),\ (0.04,-0.52),\ (R,-\delta),\ (A,\delta)
$$
and close it by the horizontal top. This is a positive simple polygon. To see a square at a smaller scale, write $f$ for the symmetric lower graph. The continuous function $f(r)+2r-\delta$ is negative at $r=0$ and positive at $r=A$. Its zero gives a vertical-sided square with horizontal coordinates $\pm r$ and top height $\delta$. Give the lower traversal parameter mass $0.4$ uniformly in horizontal coordinate, the first and last $10^{-6}$ of horizontal distance on the top mass $0.2$ each, and the remaining top mass $0.2$ uniformly.

For each $|L-1|\le10^{-6}$ and $0<\rho\le10^{-5}$ the two shrinking signs occur and converge to the **same labeled limiting triangle for that $L$**. In fact the apex is the same for the whole band. Take $\mu=\pm1$ and put
$$
 q=(2+i\mu)/\sqrt5,\quad d=-\frac{\rho L}{2\operatorname{Im}q},
 \quad c=\sqrt{L^2-d^2},\quad s=(c-1-d)/2,\quad t=(c-1+d)/2.
$$
Use $X=(-1/2-s,s)$, $W=(1/2+t,t)$ on the two short outer edges. Indeed $|s|,|t|<10^{-5}$. With $K=W-X=c+id$, let
$$
 P=(X+W-iK)/2=d-i/2,\qquad
 Y=P-(1+i)\rho Lq/2,\quad Z=Y+\rho Lq.
$$
Since $\operatorname{Im}((Y+i/2)/q)=-d\operatorname{Im}q-\rho L/2=0$, both lie on the line of the indicated central edge. Their horizontal coordinates have the sign of $d$ because $|d|=\sqrt5\rho L/2>\rho L/\sqrt2$, and both are within $0.04$ of zero. They occur in forward order. The short arc has parameter span below $1/2$. The ratio $\rho Lq/K$ has modulus $\rho$ and imaginary sign $\mu$. The positions satisfy both diagonal equations. Letting $\rho$ tend to zero gives $P\to-i/2$. At a fixed $L$ both bases tend to the same pair.

**The example has no real inward contact in the selected order on that band.** Here are bounds including the possible endpoints on the top. Its vertical range is $0.5201$, so a square of side at least $L$ is impossible since every square has vertical span at least its side. For any base of length $L$ let $c=|\Delta x|$, $d=\Delta y$, $s_0=2A-c$. The height bound gives $s_0<0.151$. On the polygon $0\le\delta-y\le2(A-|x|)$, so $|d|\le2s_0$. Thus
$$
 (0.999999)^2\le(1.0002-s_0)^2+4s_0^2 .
$$
The convex right side is smaller than the left at $0.0003$ and $0.151$. Hence $s_0<0.0003$, $|d|<0.0006$ and $|c-1|<1.4\cdot10^{-6}$ from $c^2=L^2-d^2$. In particular both base endpoints are near opposite extremes and their heights are between $-0.0005$ and $\delta$.

For real $-1<a<1$ the midpoint of the middle marks is $(X+W-i(1+a)K)/2$, with horizontal coordinate of absolute value below $0.001$. Negative $a$ would require a reversed horizontal displacement. On the forward arc between the two extremes such a reversal can only use two marks in the same extreme slab $|x|>0.4997$, by monotonicity of the lower and upper traversals individually. This contradicts the midpoint bound. For positive $a$ a base directed left predicts a midpoint above the entire polygon. Thus $K=c+id$. The forward parameter cut forces any base endpoint on the top to be within $10^{-6}$ of its extreme. Otherwise the short arc includes a full top shoulder of mass $0.2$ and more than $0.3$ of the lower traversal.

The average depth of the two middle points is $(1+a)c/2-(X_y+W_y)/2$. Its maximum $0.52$ implies $a<0.041$. The middle points lie on the two central edges, with $|x|<0.022$, since their depths are near or above $0.499$ and the top is excluded. Their chord slope is $d/c$, so they must straddle the central vertex. The average depth on those two edges is then exactly $0.5+ac/4$. Every permissible base endpoint obeys $y\le |x|-0.5+10^{-6}$. This makes the predicted average depth at least $0.5+ac/2-10^{-6}$, a contradiction for $a\ge10^{-5}$. If both base points are on the two short outer edges the $10^{-6}$ error disappears, giving the contradiction for every $a>0$.

For clarity, in the residual case $0<a<10^{-5}$ with at least one endpoint off those edges, write $\alpha=X_x+0.5$, $\beta=W_x-0.5$. Then $|\alpha-\beta|<1.4\cdot10^{-6}$. At least one of them is on the inner slope at or beyond the short outer edge, or within $10^{-6}$ of an extreme on the top. Since $|\alpha|,|\beta|\le\delta+1.4\cdot10^{-6}$, both are within $3\cdot10^{-6}$ of the same signed value $\pm\delta$. The left and right endpoint heights are within $4\cdot10^{-6}$ of opposite values $\mp\delta,\pm\delta$, respectively, using the inner slope below $1.2$ in magnitude. Consequently $d$ has the sign of $\alpha$, with $|d|\ge0.000192$. The horizontal midpoint $(\alpha+\beta+(1+a)d)/2$ has absolute value greater than $0.00019$. The middle marks are less than $10^{-5}$ apart and cannot straddle zero. This finishes the exclusion.

The half-period chord at horizontal coordinate zero from the lower to the upper traversal has length $0.5001$. Thus the example is outside the fixed-base degree range at $L$ near one. Its two families do not prove that the required continuation across every radius is possible.

## 7. Verification and next obstruction

SquarePeg/InwardPassage.lean checks the deformation identities, adjacent-collision exclusions, sight products, window bounds, the square implication from connectedness and width comparisons, and the physical side bounds. The degree constructions, the localization and the polygon proof are on paper.

The useful remaining distinction is between a connected family of centered rhombi of both diagonal imbalances and a connected family merely **containing** the two rhombi. Section 2 establishes the latter. In §5 a different family forces a joint zero with all four vertices separated, but we have not derived the required width reversal from arbitrary Jordan geometry. The next target is to exclude sustained one-sided width order near the localized families, taking account of returns to the same horizontal window.

**Review record.** The lead developed the perpendicular deformation and integrated the proofs and Lean module. Independent work covered lifted degree and continuation, geometric localization and folded arcs, and counterexamples. The degree reviewer checked the two rectangles and their common outward slice. A separate reviewer verified and sharpened the physical width bounds. The lead checked the proposed polygon calculations. This was a four-part review, with no separate full ten-role session.
