# C4c — outward completions and a clearance gain on every winding passage

Paper-level restricted degree and planar topology. This strengthens [the raywise clearance argument, §4](2026-12-12-concentration.md) on the same original curve. There is no bound on radial returns, no inner arm assumption, and no continuous selection of solutions. The gain does not rule out arbitrarily small clearance on shrinking scales.

## Statement

Translate the center to zero. Let a genuine passage of a square-free Jordan curve $\Gamma$ have squared radii in $[u,u+w]$, with $u>0$, $0<w\le u/8$, and lifted angular oscillation $H>4\pi$. Assume $\Gamma$ has a point of squared radius strictly above $u+2w$. This is automatic in [the small-scale concentration setting](2026-12-12-concentration.md), since the maximum squared radius is at least $\operatorname{diam}(\Gamma)^2/4$. Let $\delta$ be the distance from $\Gamma$ to the set of fourth completions of squares with three vertices on $\Gamma$ and side at least $\sqrt u/2$. This set is compact by the cutoff and compactness of $\Gamma$, and the argument below shows it is nonempty. Thus $\delta>0$ by square-freeness.

Put
$$
 N=1+\left\lfloor\frac{H-5\pi/2}{2\pi}\right\rfloor .
$$
Then
$$
 (2N-1)\delta\ \le\ \sqrt{u+2w}-\sqrt u\ \le\ \frac{w}{\sqrt u},
 \qquad
 \delta\ \le\ \frac{9\pi w}{2H\sqrt u}.
$$
The same upper bounds apply with any smaller positive side cutoff. In particular the bounded-return survivor of [§3](2026-12-12-concentration.md) with $H$ of order at least $1/b$ gains a further factor $O(b)$ over the previous raywise clearance estimate. The proof of the displayed bound itself uses only the single passage and the outer point.

## Two reconstructions with opposite outward signs

Restrict the passage between angular extrema and orient it from the minimum $a$ to the maximum $a+H$. Use four independent copies, with parameters $\lambda_i\in[0,1]$, squared radii $s_i$ and lifted angles $\theta_i$ for $i=0,1,2,3$ in prospective counterclockwise square order. Write
$$
 Z=s_1+s_3-s_2-s_0.
$$
We use the reconstruction of [PR203, §3](2026-12-11-winding-turnaround-consolidation.md) twice. For missing index $j=0$ or $1$, work cyclically modulo four and put
$$
 m=s_{j+1},\quad p=s_{j+2},\quad n=s_{j+3},\quad
 \rho^2=m+n-p,\quad X=(m-n)/(2\rho),\quad Y=\sqrt{p-X^2},
$$
using the positive root for $\rho$. Construct in cyclic order
$$
 D=(0,-\rho),\qquad
 A=((X+Y+\rho)/2,(Y-\rho-X)/2),\qquad
 B=(X,Y),\qquad
 C=((X-Y-\rho)/2,(Y-\rho+X)/2).
$$
These are the vertices starting at label $j$. Indeed $A,C$ are the midpoint of $D,B$ plus or minus a clockwise quarter turn of $(B-D)/2$. Their squared radii sum to $\rho^2+p$ and differ by $2\rho X$, hence are $m,n$. We have $\rho^2\in[u-w,u+2w]$ and $|X|\le w/(2\rho)<\min(\rho,\sqrt p)$. Thus $A$ is strictly right, $B$ strictly upper and $C$ strictly left. The side is at least $\rho/\sqrt2>\sqrt u/2$. The predicted squared radius at the missing vertex minus its actual squared radius is $Z$ for $j=0$ and $-Z$ for $j=1$.

Relative to $D$, use angle offsets $0$ and the respective real arguments of $A,B,C$ relative to the downward ray in $(0,\pi),(\pi/2,3\pi/2),(\pi,2\pi)$. These choices depend continuously on all four parameters. Subtract $k\pi/2$ from the offset for cyclic position $k=0,1,2,3$ to get a correction $e^{(j)}_{j+k}$ of absolute value strictly less than $\pi/2$, with $e^{(j)}_j=0$. In particular the following real targets reproduce this square after a rotation, with index $j$ on direction $t+j\pi/2$:
$$
 T^{(j)}_i=t+i\pi/2+e^{(j)}_i\qquad (0\le i\le3).
$$
The ordinary label $i$ here is in $\{0,1,2,3\}$, even across the cyclic wrap.

**Compatibility on $Z=0$.** Both reconstructions then have exactly the same four squared radii in label order. They agree up to a rotation about zero. To see this, represent the vertices as $c+v,c+Jv,c-v,c-Jv$, where $J$ is the positive quarter turn. In either reconstruction the center is strictly closer to zero than the half-diagonal length, since the opposite vertices $D,B$ have dot product $-\rho Y<0$. Now $|c|^2+|v|^2$, $c\cdot v$ and $c\cdot Jv$ are determined by the four squared radii, and the last two determine $|c|^2|v|^2$ by summing their squares. The larger root is $|v|^2$. After aligning the two vectors $v$, the centers therefore agree as well. The differences $e^{(1)}_i-e^{(0)}_i$ all represent this same rotation modulo $2\pi$ and lie strictly in $(-\pi,\pi)$, so they are identical as real numbers. Consequently even linear interpolation of the **lifted** targets on $Z=0$ still gives the angles of an exact square with the actual radii.

## An outward sweep with no branch selection

For $t\in I=[a+\pi/2,a+H-2\pi]$ and $h\in[0,1]$ use the four residuals
$$
 F_i=\theta_i-(1-h)T^{(0)}_i-hT^{(1)}_i.
$$
Every target lies strictly inside $(a,a+H)$ by the correction bounds. Thus each parameter face has the strict outward sign and the total degree is $+1$. No zero can have $Z=0$, by compatibility and square-freeness. The two degrees restricted to $Z>0$ and $Z<0$ in the open parameter cube therefore sum to one and are constant in $(t,h)$ by homotopy invariance. Choose one nonzero degree. Use $j=0,h=0$ for the positive sign of $Z$, or $j=1,h=1$ for the negative sign. This chooses a sign of the radial discrepancy, independently of the sign of the corresponding integer degree.

At this fixed $h$ the selected zero set over $I$ is compact. A connected component meets both end slices. Indeed otherwise the compact separation lemma of Whyburn partitions the selected zero set into disjoint compact sets containing the respective end slices of selected zeros. Isolate the first part by an open neighborhood in the product disjoint in closure from all other zeros and all spatial faces. The degree on its slices is locally constant by excision and compactness (as in [the common-root proof](2026-12-12-common-root.md)), yet nonzero at the first end and zero at the second. This is the finite-dimensional degree continuation argument also used in [PR205, §3](2026-12-11-connector-continuation-audit.md).

On this component the other three vertices are genuine, and the fourth completion is on the same ray as the actual contact at index $j$, **strictly farther out**. Map the component continuously to lifted polar coordinates $(t+j\pi/2,\rho)$ of this fourth vertex. The resulting compact connected set $K$ projects onto the full angle interval $I+j\pi/2$. Its radii are at most $\sqrt{u+2w}$ and strictly exceed the minimum radius of the original passage, because they exceed the radius of a point on that very passage. Its planar projection avoids $\Gamma$ by at least $\delta$. This last outward property is why a hollow passage suffices.

## Separating repeated visits to a ray

Choose $N$ angles spaced by $2\pi$ beginning at the left endpoint of the lifted interval and one point of $K$ at each. Any pair of their planar projections must be separated by $\Gamma$ on the common ray, meaning that the segment between them meets $\Gamma$. In particular the projections are distinct.

For a proof, let $P$ be a minimum-radius point on the passage, and $Q$ the assumed outer point of $\Gamma$. In lifted polar coordinates take the open set of points of radius strictly between $|P|$ and $|Q|$ whose planar projections avoid $\Gamma$. It contains $K$. Since $K$ is connected, it lies in one connected component of this open planar set, which is path connected. Join the chosen pair there and project the path. If the radial segment missed $\Gamma$, closing by that segment would give a loop disjoint from $\Gamma$ with nonzero winding about zero, given by the nonzero lifted angle difference divided by $2\pi$. Its winding about $P$ is the same, by the segment from zero to $P$ below all loop radii. Its winding about $Q$ is zero, since $Q$ is above all loop radii. This contradicts constancy of the winding index on the connected set $\Gamma$. The closing segment here is used only to compare indices, never as a square contact.

Sort the projected points by increasing radius. Each consecutive gap is at least $2\delta$ by the separating contact. The first radius is at least $\sqrt u+\delta$ by its actual same-ray contact. This proves the packing bound. Finally $H<2\pi N+5\pi/2\le(9\pi/2)(2N-1)$ for $N\ge1$, proving the stated simpler estimate.

The argument fixes a radial sign and obtains separation without controlling the Jordan interior/exterior sign in advance. It gives no positive lower bound on $\delta$ uniform in $u$ as $u$ tends to zero. The principal C4 implication is still open.
