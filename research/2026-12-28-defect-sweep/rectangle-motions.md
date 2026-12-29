# Two motions through genuine rectangles and isosceles trapezoids

Paper argument, December 28, 2026. The jump and coordinates are those of the [moving-vertex note](../../docs/moving-vertex.md). The proof uses plane degree and compact component separation. It does not assume uniqueness of a support, monotone arcs or transverse contacts. The counterexample with all squares off the chosen product precludes an unconditional proof using only roots of the original corner test on that product.

## A common family with changing shape

Assume a jump for $B_0=0$, a closed gap arc $J$ on the right and complementary arc $K$. Let $K_-$ and $K_+$ be paths in $K$ from $B_0$ to a global low and high point respectively. These extrema can be found in $K$ by the pocket argument in the horizontal record proof. Parametrize the paths separately, using a joined parameter $v\in[-1,1]$ with $B(0)=B_0$. A geometric point is allowed to have more than one parameter. Assume there is no square from a distinct pair $B\in K_-\cup K_+$ and $U\in J$ with $s=U_x-B_x\ge0$, $d=B_y-U_y\ge0$. In particular the conclusions hold under global square exclusion.

Write $w=U-B=s-id$. For $0\le t\le1$ and $r\ge0$ put
$$
 a=(1-t)r,\qquad b=tr,\qquad
 P=B-bw+(1+a)iw,\qquad Q=U+bw+(1+a)iw.
$$
Seek $P,Q\in\Gamma$ and write $g=\min(s,d)$. The four points in geometric order $B,U,Q,P$ form an isosceles trapezoid, allowing a rectangle, with bases $|w|,(1+2b)|w|$ at distance $(1+a)|w|$. The two diagonals have equal length, and their dot product in the directions $P-U,Q-B$ is
$$
 [(1+a)^2-(1+b)^2]|w|^2 .
$$
Their midpoint difference in this order is $-bw$.

Fix $0<\tau<1$. There is $\lambda_0>0$ such that for each $0<\lambda\le\lambda_0$ one **compact connected family** of actual four-contact configurations in $g\ge\lambda$, $\tau\le t\le1$ has the following property. For any continuous request $t=t(v,U,r)$ valued in $[\tau,1]$ it contains a compact connected subfamily satisfying that request, meeting $v=0$ and reaching both exits $v<0$ and $v>0$ at $g=\lambda$. In fact, one may prescribe different exit levels on the two arms in $[\lambda,\lambda_0]$, keeping $g$ at least the corresponding level on each arm. All members have $r>0$. Every vertex distance is at least $|w|\ge\sqrt2\lambda$ and their cyclic order on the curve is constant on the common family.

The assertion extends to $\tau=0$ unless there already exists a rectangle with $B=B_0$, $U=(x,0)\in J$, $P=(0,h)$ and $Q=(x,h)$ all genuine and $h>x>0$. This exception is testable directly. It is absent if there is no other minimum-$x$ support above $B_0$. In the extended conclusion the same family contains bridges of true rectangles at $t=0$, of equal perpendicular diagonal pairs at $t=1/2$ and of trapezoids with height equal to the short base at $t=1$. Even without the extension there is always an actual taller rectangle at $B_0$, as proved below.

## Degree at the anchor

At $v=0$ write $F_t=(\rho(P),\rho(Q))$ on the two parameters $U,r$. Let $m=\min_{U\in J} U_x>0$ and $M=\operatorname{diam}\Gamma$. At any root $(1+a)|w|\le M$ and $(1+2b)|w|\le M$, so $r$ is bounded uniformly for $|w|\ge m$. The same estimates apply to both predictions in the closed domain, which has diameter $M$ by taking extrema along a line. Take a sufficiently large terminal $r=R$.

For $t>0$ the winding of $F_t$ around the parameter rectangle at zero equals the initial jump up to sign. At $r=0$ it is the given test. At an endpoint of $J$ the horizontal difference $Q_x-P_x=(1+2b)D$ exceeds the strip width for $r>0$. At $r=R$ both points cannot lie in the closed domain. Thus all boundary contributions across any strict first-quadrant ray are on $r=0$. The argument works unchanged if $t$ varies continuously with the parameters and stays bounded away from zero.

All initial roots have $s\ge m$. Also $r>0$ since the initial phase is defined. At a root
$$
                     (1+a)d\ge bs
$$
by $P_x\ge0$. Hence $d>0$ for $t>0$. For $t=0$, equality $d=0$ gives precisely the exceptional rectangle above. If the exception is absent, $d>0$ and no endpoint of $J$ is possible even for $t=0$, since $Q_x=D+(1+a)d$ would exceed $D$. These checks give compactness of the initial root set over $[\tau,1]$ and a strictly positive minimum of $g$ there. Choose $\lambda_0$ strictly below that minimum. Homotopy from positive constant $t$ gives the same degree for all requests, including the zero endpoint when allowed. Alternatively, anchored roots for $t\downarrow0$ have a subsequential limit by the bounds using $m$. This produces the taller rectangle even if the exception occurs, since $r=0$ would give a square at $B_0$.

## Both exits and the same component for all requests

In $g\ge\lambda>0$ we have $|w|\ge\sqrt2\lambda$. Increase $R$ if needed for the bounds above to exclude $r=R$ on this entire region. At a root $r=0$ would give an actual square, excluded by hypothesis. No root at an endpoint of $J$ is possible, since $Q_x=D+(1+a)d+bs>D$. At the low anchor $d>0$ is impossible. At the high anchor $P_y=B_y+(1+a)s+bd$ is too high. No corner truncation is needed at a positive level.

Let $X$ be the compact joint root space including the $t$ parameter. For each relatively clopen part $V\subseteq X$ assign its localized degree on the initial row at $t=1/2$ if $\tau\le1/2$, or any fixed $t\in[\tau,1]$ otherwise. The assigned integer is the same on replacing that constant by any continuous request. Indeed the straight homotopy of requests has compact initial root set, away from the spatial boundary and $g\le\lambda_0$. The inverse images of $V$ and its complement on the roots remain compact and disjoint. Localize near one fiber by open neighborhoods in the $(U,r)$ plane. Compactness keeps its roots inside and the other roots outside for nearby homotopy parameters. Excision and homotopy invariance give local constancy and therefore constancy.

Suppose $V$ has nonzero assigned integer. Fix a request and levels $\lambda_-,\lambda_+\in[\lambda,\lambda_0]$. In the inverse image of $V$ retain only the roots with $g\ge\lambda_-$ on the negative parameter arm and $g\ge\lambda_+$ on the positive arm. This gives a compact set, since all initial roots have $g>\lambda_0$. If no component reaches both exits, partition this compact set into two clopen parts each missing an exit. This uses equality of components and quasicomponents in a compact metric space and finite subcovers of the two compact exit sets. For a part missing the negative exit, its localized initial degree is zero. Transport it along the negative arm. The same localization works since the part stays strictly above its cutoff and away from the spatial boundary. Other roots below the cutoff cannot approach its compact graph. At the low anchor there are no such roots. For a part missing the positive exit the argument uses the high anchor. Adding gives zero at the initial row, a contradiction. Consequently one component reaches both exits and passes through that row.

Finally enumerate the clopen subsets of $X$, which are countable by compactness and second countability. Refine successively, retaining a nested clopen part with nonzero assigned integer at each step by additivity. Their intersection is a component. For each fixed request and pair of levels take a Hausdorff convergent subsequence of the compact connected witnesses in these parts. The limit is still connected, meets both closed exits and lies in the selected component. This makes the component independent of the request and levels. The formula for the trapezoid gives all distance bounds. Distinctness of the four genuine vertices preserves their cyclic order by the homeomorphic Jordan parametrization.

## Zero levels when both moving arcs miss the gap

If $K_-\cup K_+$ is disjoint from $J$ then their distance is positive. The proof works at $\lambda=0$ as well, using that distance for the bound on $R$. At any endpoint of $J$ or terminal anchor a root in $g\ge0$ would have to satisfy $g=0$ by the strict tests above. Such a root is already counted as an exit. A clopen piece missing that exit still stays strictly above its cutoff on that arm.

In particular, absent the exceptional anchored rectangle, a single connected bridge of true rectangles at $t=0$ runs between two axis-aligned exits. At either exit with $s=0$ the two genuine horizontal returns from $B$ and $U$ to the right have equal length $(1+r)d>d$. At an exit with $d=0$ the two genuine upward returns have equal length $(1+r)s>s$. The excess is uniform on this bridge by compactness and $r>0$. These are simultaneous genuine returns, not predictions in the open domain.

If the two exits have different types on the $t=1/2$ bridge, some member satisfies $s=d>0$. With $a=b=r/2$, direct substitution yields
$$
          P=U+2(1+a)is,\qquad Q=B+2(1+a)s .
$$
Thus there is a genuine vertical and horizontal pair of equal diagonals, with their two midpoints displaced in perpendicular directions from their intersection by the same positive distance $as$. The same conclusion holds at positive levels when one exit has $s\le d$ and the other $s\ge d$.

## What the proof does not show

The upper and lower exits need not have different types. The aspect changes from above the mean-base height to below it, but the zero of that difference gives $a=b$, with no reason here for $b=0$. The positive level and compactness in fact give $r$ a positive minimum under the square-exclusion assumption. This argument does not contradict that minimum.

## Selecting the fixed support so that the rectangle exception disappears

This step uses the **global odd winding input** in addition to square exclusion. It is not a statement about an arbitrary preassigned gap. In the support sweep one can choose an odd jump whose fixed left support $B_0$ is the highest contact on that support in the final coordinates. In particular the result for the entire interval $0\le t\le1$ applies at some obstructive gap without a genericity condition.

Use the pivot lift $L$ of the circle map $U_{\rm ref}(n)$ from the compact support fibers section of the repository's December 16 support winding note. Its inputs are the ordered-pair side phase $F/|F|$ on the whole distinct-pair cylinder, odd winding on the half-turn loop, and the directed chord homotopy. In particular on the pivot space, in which $B$ minimizes and $U$ maximizes $n\cdot Z$,
$$
 L(n,B,U)=\beta(n,B,U)+\operatorname{Arg}_{(0,2\pi)}F(B,U),
 \qquad e^{iL(n,B,U)}=U_{\rm ref}(n).
$$
Here $\beta$ is continuous even on the larger allowed set $n\cdot(U-B)\ge0$, $B\ne U$, with $e^{i\beta}=U_{\rm ref}(n)|F|/F$. The reference map has odd degree. In particular, for a fixed normal and fixed support mark, a difference of $L$ between the extreme positions of the other mark records the relative winding up to sign. To check this, along the arc avoiding the fixed mark add $\beta$ to a continuous angle lift of $F$. The sum is a continuous lift of a constant and hence is constant.

In coordinates $x=n\cdot Z$, $y=(in)\cdot Z$, write $B^+,B^-$ for the highest and lowest left contacts, and $U^+,U^-$ for the highest and lowest right contacts. The two pivot pairs
$$
             p_-=(B^+,U^-),\qquad p_+=(B^-,U^+)
$$
are the respective limits of **any** pivot choices at normals approaching $n$ from smaller and larger angles. For example, for the normal proportional to $n+\epsilon in$ with $\epsilon>0$, a maximizer $Z$ has $x(Z)+\epsilon y(Z)\ge x(U^+)+\epsilon y(U^+)$ and $x(Z)\le x(U^+)$. Thus $y(Z)\ge y(U^+)$. Every limiting maximizer is on the right face and must be $U^+$. The other limits follow by the same inequalities with signs reversed. This uses compactness even when support gaps accumulate.

If $\exp(iL(n,p_-)/2)$ and $\exp(iL(n,p_+)/2)$ agreed for every normal, the first expression would define a continuous function on the circle by the two one-sided limits. Its square is the odd-degree reference map, impossible. Choose a normal with disagreement and insert the intermediate pivot $(B^+,U^+)$. One of the two single-mark changes still has disagreement. In that change the fixed mark is the **highest** on its own support. On the moving support the values of $\exp(iL/2)$ form two closed color classes. Choose closest differently colored points in the linear order of that support. Their intervening open segment misses $\Gamma$, since any further support point would produce a closer pair. Use the arc avoiding the fixed mark as $J$. The open arc misses the moving support by convex hull order, and the arc misses the opposite support by the strict projection lemma in the same support note. Equivalently, for the first assertion any further contact outside the open segment on that arc would give two disjoint subarcs with alternating endpoints on the boundary of the convex hull, forbidden by planar separation.

For a moving right contact translate the fixed mark to zero. For a moving left contact swap the base labels and reflect $x\mapsto-x$ before translation. Reflection reverses the rotation and swapping interchanges the corner residuals, so the new test is the old one with its coordinates exchanged. The endpoint phases avoid the closed first quadrant. One can use the same diagonal cut through that quadrant before and after the exchange, so the odd relative winding is retained up to sign. The vertical coordinate has not been reversed and the new fixed left support is still its highest contact. This proves the selection claim. The proof only selects odd winding in the chosen orientation. It need not preserve a prescribed parity for the reverse test at the same gap.
