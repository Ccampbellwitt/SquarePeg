# Two limiting poles and a radial fourth mark

**Status.** The contraction obstruction is proved in
[TwoPoles.lean](../SquarePeg/TwoPoles.lean). The application to
two all-orders [medial branches](medial-branch.md) uses the
[acute degree comparison](acute-excursion.md) on paper.
[RadialPair.lean](../SquarePeg/RadialPair.lean) verifies the
homotopy inequalities and the extraction of four distinct marks
from three scalar minimum equations. The degree calculation
producing those equations remains on paper.

## 1. What the two orientations give

Take a Jordan curve $\Gamma$, interior $\Omega$ and closed disk
$K=\overline\Omega$. Assume square exclusion in **all** orders.
Apply the all-orders branch construction once to the positive
curve and once to its mirror, again positively oriented. Write
$X,Y$ for the resulting limiting poles, in the original plane.
The two branches may be different, and neither of their intervals
is used for the other's degree.

For **at least one** of the two orientations the following holds
at every sufficiently late ordinary center on its branch. At one
of the two nearest pins $B$, there are a unit direction $n$ and
$0<r<s$ such that, writing
$$
 P_t=B+tn,\qquad D_t=B+(1-i)tn,\qquad C_t=B-itn,
$$
both $t=r,s$ have $P_t,D_t\notin\Omega$, $C_t\in K$, and
each of the three slots $P,D,C$ lies on $\Gamma$ at one or both
radii. Here coordinates are in the successful orientation.
Consequently an actual right isosceles triangle has another actual
mark on the exact ray of the missing vertex, from the same $B$.
The construction does not prescribe the slot, the larger or smaller
radius for that slot, or a shrinking neighborhood containing the marks.

## 2. A square if both comparisons are blocked

Put $k=(1+i)/2$, $h=(1-i)/2$ and write $k_X z=X+k(z-X)$,
and similarly for the other multipliers. Suppose
$$
 h_X\Omega\subseteq\Omega,\qquad k_Y\Omega\subseteq\Omega,\qquad
 \Omega\cap k_X\Omega=\varnothing .
 \tag{1}
$$
Then $\Gamma$ contains the square with vertices $X,Y,Y+\delta,X+\delta$
where $\delta=i(X-Y)$. This works for the frontier of any nonempty
open set of compact closure with $X,Y$ in its frontier.

Indeed $X=Y$ would contradict the last two conditions. The two
compositions $h_X k_Y$ and $k_Y h_X$ are the homotheties
$z\mapsto(z+X+\delta)/2$ and $z\mapsto(z+Y+\delta)/2$.
Their fixed points belong to $K$ since a closest point of $K$
to each fixed point can have its distance halved within $K$.
But $k_X(z+\delta)=k_Y z$, so $\Omega+\delta$ misses $\Omega$
by (1), and $K+\delta$ still misses the open set $\Omega$.
Both fixed points are therefore on the frontier. The proof
identifies the two vertices of the same square at once.

## 3. A compact selection on one pin

Return to the Jordan disk. It satisfies $\operatorname{int}K=\Omega$.
Since the two similarities are open, containment of an image of
$\Omega$ in $K$ implies containment in $\Omega$. Thus by §2 we
can choose one orientation and translate its pole to zero so that
either $h\Omega$ meets the exterior of $K$ or $k\Omega$ meets
$\Omega$. Indeed the other escape, $k_Y\Omega$ meeting the exterior,
becomes the first after reflection.

We need a path $\beta$ from $kT$ to $T$, for a fixed $T\in\Omega$,
with argument change $-\pi/4$ about zero, entirely in
$$
 \Omega\ \cup\ k\Omega\ \cup\ (\mathbb C\setminus iK).
 \tag{2}
$$
First, $\Omega$ meets $\mathbb C\setminus iK$. Otherwise $-i$
maps $\Omega$ into itself. On the simply connected interior take
a real argument lift $\chi$ about zero. The continuous difference
$\chi(-iz)-\chi(z)$ is nonzero and has constant sign. Its sum
on a four-cycle is zero, a contradiction. Next $-ik=h$, so in
the first escape case $k\Omega$ meets $\mathbb C\setminus iK$ as well.
In the other case it already meets $\Omega$. Thus (2) is open and
path connected and contains a large circle about zero. Insert
loops around that circle using an access path and its reversal
to correct the argument by any required whole turns.

For a late center $O$ let $I$ be its shrinking interval with nearest
pins $B_0,B_1$. Choose a path $\alpha$ inside $\Omega$ from $O$ to
$T$. For $B\in I$, concatenate
$$
 k_B\alpha,\quad [k_B T,kT],\quad \beta,\quad \alpha^{-1}
$$
to get $p_B$ from $k_B O$ to $O$. The middle two pieces stay in
the moving union with $k_B,i_B$ by compact clearance at zero.
Their change of argument about $B$ remains $-\pi/4$ by continuity
and the fixed ratio of their end vectors. The two outer changes
cancel. The path therefore avoids the compact sign set
$$
 S_B=\{P:P,D_B(P)\notin\Omega,\ C_B(P)\in K\},\quad
 D_B(P)=B+(1-i)(P-B),\quad C_B(P)=B-i(P-B)
$$
and has the same argument change as the straight segment $m_B$
from $k_B O$ to $O$. Compactness uses $S_B\subseteq i_B K$.

At either pin the segment is interior by nearestness. On $S_B$
the loop $p_B$ followed by reversed $m_B$ has a locally constant
index, zero near $B$. Call the odd-index subset $L_B$. It is compact
and misses $B$. The two weighted mod-two degrees for
$P,D_B(P)\in\Gamma$ with $C_B(P)$ interior sum to one, counting
only $L_B$ at each pin.

For clarity, use the interior-color straight test of
[the whole interval](acute-excursion.md#1-a-count-on-the-whole-pinned-interval).
Interpolate between $m_B$ and $p_B$ using log radii and lifted
angles about $B$ with agreeing ends. All intermediate points
miss $B$. At a simultaneous contact $P,D_B(P)\in\Gamma$, the
color of $C_B(P)$ cannot change through zero by square exclusion.
Hence on the boundary of the interpolation box the total degree
of these two rows selected by interior color is zero. The straight
face contributes one, the comparison face and fixed end faces
contribute zero. On the pin faces composition with the map to the
$P$ plane weights the selected planar roots by its boundary
index, as in the [two-color calculation](acute-excursion.md#3-keeping-the-two-colors-separate).
Here the comparison only has to avoid the selected sign set.
No exterior-color conclusion is used.

## 4. Two placements at that pin

Fix a pin with odd selected degree and write $L=L_B$. Using signed
distance $\rho$ positive inside, define
$$
 f(P)=(-\rho(P),-\rho(D_B(P)),\rho(C_B(P))).
$$
Only signs and zero sets matter here. The set $L$ is clopen in
$\{f\ge0\}=S_B$ with coordinatewise inequalities. Choose a continuous
cutoff equal to one near $L$, supported in a bounded neighborhood
missing $S_B\setminus L$. Blend $f$ with $(-1,-1,-1)$ using that
cutoff as the coefficient of $f$, obtaining $G$. Then
$\{G\ge0\}=L$ and $G$ has no triple zero. In particular a point off
$S_B$ retains a negative row through the blend.

For every $\lambda$ in the closed positive simplex
$\lambda_j\ge0,\ \sum\lambda_j=1$, the three rows
$G(P)-v\lambda$ have odd degree for $v>0$. At $(0,0,1)$
eliminate $v$, giving precisely the planar interior-color degree
above. Along the simplex $P$ must stay in $L$, $v$ is bounded
by the sum of the three readings there, and $v=0$ is excluded.
Homotopy gives the assertion.

Set $Q_t=B+(1-t)(P-B)$ for $0\le t\le1$. Use a disk in
the $P$ plane containing $L$ in its interior. The three rows
$$
 \min(G_j(P),G_j(Q_t)),\quad j=1,2,3
$$
have odd degree in $(P,t)$. Indeed interpolate each row linearly
to $G_j(P)-Mt$ with $M$ positive and larger than every $G_j$ on
$L$. A zero stays in $L$ in the first coordinate as each interpolated
row is at most $G_j(P)$. At $t=0$ both systems equal $G(P)$.
At $t=1$ we have $Q_1=B\notin L$, so some row is strictly
negative at both ends of the homotopy for any $P\in L$. The final
system has odd degree by the equal simplex target and $v=3Mt$.

At a hit, $P,Q_t\in L$ and $0<t<1$. Both have $G=f$.
With $n=(P-B)/|P-B|$, set $s=|P-B|$ and $r=(1-t)s$.
Each slot is actual at one of these two radii, so at least two
are actual at one radius. All three at one radius would give a
square. The three distinct directions $n,(1-i)n/\sqrt2,-in$
make the three chosen points and $B$ distinct. This proves §1.
The comparison does not show that the two radii agree in a
positive-scale limit.

## 5. Exact check and limits

The [rational regression](../tests/test_acute_excursion.py) takes the
second pin of the [fixed polygon](acute-excursion.md#7-a-finite-test-of-the-limitation)
with its specified loop weight. Enumerating the selected
intersections of the two boundaries other than slot $j$ gives
counts $1,1,3$ for $j=P,D,C$. Intersect the positive ray of each
such double contact with the remaining polygon. The tested finite
ray segment goes beyond every vertex and the code rules out
overlapping segments. Exactly one selected correction occurs.
Its missing slot is $D$ and its radius divided by the triangle
radius is
$$
 \frac{82163543}{74406891}>1 .
$$
The entire segment between placements stays selected. This follows
from the absence of intervening boundary crossings, clearance of
the loop and the midpoint signs. The example excludes inferring a
shorter correction, a prescribed missing slot or a square from
these single-pin data alone. It makes no square exclusion claim
about the whole curve.

The lead derived the two-pole contradiction. Gauss and Ramanujan
checked it independently, including coincident poles. Ramanujan
developed the compact sign selection, endpoint minimum argument
and rational example. The lead checked the homotopy on all faces
and added the regression. Euclid's separate two-pin degree and
Connector's review are recorded in [the pin sphere analysis](pin-sphere.md).
This global comparison does not use any angular drift assertion
at the limiting point. No matching of radii or unrestricted C4
proof is claimed.
