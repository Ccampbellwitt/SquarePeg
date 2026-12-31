# Three distances at the two nearest pins

**Conditional paper argument.** We work on one Jordan curve.
The starting input is the [straight face degree](acute-excursion.md#1-a-count-on-the-whole-pinned-interval)
on the all-orders [medial branch](medial-branch.md). We assume
there is no inscribed square in any order. Almost every fixed ratio
of three distances occurs with odd local degree at a nearest pin.
Failure at the equal-distance ratio would require a continuum
of disks externally tangent to three copies of the same curve,
with two copies sharing an exposed point at every center.

## 1. Distance ratios and earlier centers

Use the [local sign notation](local-acute-tests.md). Translate
the limiting point $Z$ to zero. Let $\Omega$ be the interior,
$K=\overline\Omega$, $\Gamma=\partial K$ and $\rho$ signed
distance to $\Gamma$, positive in $\Omega$. Write
$$
 k=(1+i)/2,\quad k_B X=B+k(X-B),\quad i_B X=B+i(X-B),
 \quad D=B+(1-i)(A-B),\quad C=B-i(A-B).
$$
Thus $A=k_B D=i_B C$. Use physical distances in the $A$ plane
to the three copies $K,k_B K,i_B K$. With the exterior sign positive,
they are
$$
 f_B(A)=(-\rho(A),-\rho(D)/\sqrt2,-\rho(C)).
$$
The full vector never vanishes at $B\in\Gamma$, $A\ne B$,
by square exclusion. Prescribe a ray
$$
 f_B(A)=r\lambda,\qquad r>0,\qquad
 \lambda=(a,b,c),\quad a,b\ge0,\quad a+b+|c|=1.
$$
Coordinates $(a-b,c)$ give a closed diamond. We use both
halves, including the axis targets $(0,0,\pm1)$.

Fix an earlier start $T$ on the medial branch. At a late ordinary
center $O$ let $H(s)$ run from $T$ to $O$ along this very branch.
As $O\to0$ the paths converge uniformly to the arc $T\to0$ after
linear reparametrization. The bracket $I\subset\Gamma$ of $O$
shrinks to zero. Its ends $B_0,B_1$ are the two nearest pins.
Write
$$
 m=\max(|O|,\max_{B\in I}|B|),\qquad 3m<\epsilon<|T|/5.
$$
In the $A$ plane take a closed round disk $E$ about zero of
radius $\epsilon$. More generally take a closed polygonal Jordan
disk contained in this round disk with $|A|\le3m$ in its interior.
Use the two-sphere $F=\partial(I\times E)$, with $I$ parametrized
by a closed interval. It has a disk at either pin and the
cylinder $I\times\partial E$ between them.

For every ray the following five rows have odd mod-two degree on
$F\times[0,1]^2\times(0,\infty)$,
$$
 A-m_B^{H(s)}(t)=0,\qquad f_B(A)-r\lambda=0,\qquad
 m_B^H(t)=B+k(1-it)(H-B).
 \tag{1}
$$
The seams are internal. In particular some actual pole in $I$
works. Either it is a pin or $A\in\partial E$.

**Boundary checks.** At a hit $A\ne B$ since $H$ is interior.
At $t=0$ the point $D=H$ is interior and at $t=1$ so is $A=H$.
At $s=0$ we have $|A-B|\ge|T-B|/\sqrt2>\epsilon+m$.
At $s=1$ the full segment lies in $|A|\le3m$ and at a pin
it lies strictly in $\Omega$ by the nearest distance of $O$.
These are uniform exclusions. The norm of $f$ bounds $r$,
and $r=0$ would give a square at a noncollapsed hit.

**Computation.** Start at $(0,0,1)$. Eliminate $r$, retaining
the condition $\rho(C)<0$ on the four remaining rows. This is a
clopen selection on their compact zero set, including in the solid
$I\times E\times[0,1]^2$, by square exclusion. Its boundary degree
is zero in total. The faces $t=0,1$ and $s=0$ are clear. On $s=1$
elimination of $A$ gives exactly the odd exterior straight test on
$I\times[0,1]$. Thus the part over $F$ contributes one. Homotopy in
the diamond proves (1). This uses ordinary relative Brouwer degree
modulo two, including for the boundary of a ball via a collar.
There is no transversality assumption on the curve.

The target in (1) may even be a continuous function of the
variables with values in the diamond. Interpolate its two diamond
coordinates to constants. For constant targets a single compact
connected part of the total hit set projects onto the whole diamond.
Otherwise each component has a clopen neighborhood missing a fiber
by compact quasicomponent separation. Refine a finite subcover
disjointly. Each piece has degree zero, since its count is locally
constant in the target and the diamond is connected. This contradicts
additivity. Such a family can change pins through the cylinder.

## 2. Reducing to the physical plane

For the three distance rows on $F$ retain the following locally
constant bit on the entire double exterior $f_1,f_2\ge0$,
$$
 w(B,A)=\deg_2\big((s,t)\mapsto m_B^{H(s)}(t)-A,\ [0,1]^2,\ 0\big).
$$
The same four edge checks apply there. The bit vanishes near
$A=B$ since the compact sweep misses the pole. The selected part
$w=1$ of the three-row problem is therefore compact and separated
from $r=0$. Its degree equals (1) for constant targets.

To see this, first allow $r=0$ and use a common large upper cap.
Near the compact set of base zeros the sweep still has clear edges
and the two bits have disjoint open neighborhoods. The full test
is clear at both caps, also at collapsed base roots. Approximate
the three base rows in a smooth sphere chart atlas by regular data
with no base roots on the caps, using that the caps have dimension
two. This preserves the full degree and the isolated odd-bit
degree. Over each of the finitely many base roots the contribution
is precisely its sweep bit by the local product formula. The
same reasoning works on any isolated piece with projection into
an open pin disk. In particular one may discard even bits **before**
trying to separate the cylinder from the pin disks. A seam zero
of even bit does not warrant cutting the original full system there.

As in the [chord comparison](local-acute-tests.md), $w$ also counts
intersections of $H$ with $[A,D]$ modulo two. Indeed solve $A=m_B^H(t)$
for $H$, then interpolate the complex multiplier of $A-B$ linearly
from $(1-i)/(1-it)$ to $1-i(1-t)$. Its real part is at least one
and its norm at most $\sqrt2$. At a pin the chord cannot pass
through $O$ at any intermediate stage by the
[pin clearance](../SquarePeg/ChordSweep.lean). At a cylinder point
the lower norm bound already suffices. At $s=0$ the upper bound
suffices. The $t$ ends are fixed. Thus every selected point has
some earlier interior $H$ on the open chord, with
$$
 \ell=|A-B|=|A-D|\ \ge\ 2\rho(H)+r(a+\sqrt2 b).
 \tag{2}
$$
This follows by adding the two signed distance inequalities. At
a strict radius record measured from $T$, $\rho(H)>\rho(O)$.

## 3. Failure of local pinning forces a continuum at the limiting pole

Say a fixed $\lambda$ is **pinned in $N$** at $O$ if one nearest
pin has an isolated compact part of the odd-bit three-row problem
of odd mod-two degree in the open $A$ plane times $r>0$, with
$A,B,C,D$ in $N$. Only use points where the sweep bit is defined
by edge clearance. The bit and the degree here are separate
conditions. The subset need only be clopen among the roots in an
open chart. There is no requirement of individual root isolation.

Suppose pinning fails for one neighborhood $N$ along a sequence
$O\to0$. Choose $R<|T|/5$ small enough that $|A|\le R$ and all
late brackets have all four marks in $N$. At $B=0$ take the
compact set consisting of zero together with
$$
 0<|A|\le R,\qquad f_0(A)=r\lambda,\quad r>0,\quad w(0,A)=1,
 \tag{3}
$$
where the sweep uses the closed arc $T\to0$. The checks in §§1–2
apply at every positive radius, with terminal sweep reduced to
the point zero. Thus the bit is locally constant near each
such ray hit. The bit on nearby late cylinders agrees there by
uniform convergence. Square exclusion precludes a limit with
$r=0$ off zero.

**The component of zero reaches $|A|=R$.** For a continuous
$g:\mathbb C\to\mathbb R$ equal to zero at zero and to one on
$|A|\ge R$, take a polygonal Jordan curve around zero in
$1/3<g<2/3$ inside the disk. For example, approximate $g$
uniformly on a containing square by linear interpolation on a fine
triangulation and use a level near $1/2$ missing all vertices.
At least one of its finitely many closed polygons encloses zero
by separation. For every sufficiently late failure the interior
contains the $3m$ disk. There must be an odd-bit hit on the
corresponding cylinder, seams included. Otherwise the two open
pin disks together contribute degree one, giving the forbidden
pinning. Compactness gives a point of (3) on the polygon.

If the component missed the circle, compact quasicomponent
separation would give a clopen part containing zero disjoint from
the circle. A continuous function zero on this part and one on
the remainder and on $|A|\ge R$ would contradict the preceding
paragraph. This proves the assertion. In particular (3) holds
on every sufficiently small circle and the same continuum reaches
all those radii. No choice of a monotone radial return was used.

Two consequences follow.

* The exceptional directions, those failing in at least one
  neighborhood, lie in a countable union of compact sets of
  spherical area zero. Indeed normalize $f_0$ by its $L^1$ norm.
  On each circle of radius $1/n$ this map is Lipschitz by square
  exclusion. An exceptional direction belongs to the image of
  every sufficiently late such circle. The same argument gives
  uniform pinning on a compact target set avoiding the image of
  one sufficiently small fixed circle. For a connected such set
  one pin has odd disk degree throughout, and a compact connected
  part over that pin covers the set, by the clopen argument in §1.
* On each one of the three cuts $a=0$, $b=0$, $c=0$ at most two
  directions can fail. Their continua lie on $\Gamma,k\Gamma,i\Gamma$
  respectively. A nontrivial continuum from zero in a Jordan curve
  contains one whole one-sided germ. A given germ supports only one
  direction by uniqueness off zero. In the two vertical directions
  [local excision](local-acute-tests.md) already gives both signs.
  Its comparison bit agrees with the sweep bit locally, since the
  difference loop is the middle comparison followed by the reversed
  start segment, missing zero with zero index there in the limit.

## 4. Equal distances

For $\lambda=(1,1,1)/3$ put $u=r/3$. The open disk with center $A$
and radius $u$ misses all three closed disks $K,k_B K,i_B K$ and
is tangent to each. In the selected test
$$
 \ell\ge 2\rho(H)+(1+\sqrt2)u>2u
$$
by (2). In particular $B$ is never a tangency point.

On any nontrivial connected set of such centers at a **fixed** $B$
every center has a nearest point $P$ shared by two boundaries.
Indeed, by [countability of triple nearest centers](../SquarePeg/MedialContact.lean)
applied to the union of the three boundaries, outside a countable
set at most two physical nearest points occur. These centers are
dense on a nontrivial connected set, as the distance to any point
in the set takes a whole initial interval of values. The shared
contact property is closed by compactness. The conclusion also
applies when the continuum includes the pole with zero radius.

At a selected positive center,
$$
 \ell/2 < |P-B| < 3\ell/2 .
$$
The shared point cannot be on all three copies by square exclusion.
It is strictly exterior to the remaining one since the tangent
disk avoids it. Thus two of $P,D_B(P),C_B(P)$ are genuine and the
other strictly exterior. This gives a true triangle with $B$,
but the missing position may change. In particular failure of
pinning at this target requires such contacts at the exact limiting
pole in every sufficiently small band of center radii.

**A limitation even with odd winding.** In the
[exact polygon test](../tests/test_acute_excursion.py) use the pole
zero, polygon and earlier access
$$
\begin{split}
 &(0,0),(10,0),(10,-4),(200,-4),(200,-5),(10,-5),(10,-10),\\
 &(5,-6),(-7,-6),(-8,-18),(0,-20),(-10,-25),(-14,2),\\
 &H:(190,-9/2)\longrightarrow(3,-9/2)\longrightarrow(0,0).
\end{split}
$$
For every $A=(15,y)$, $2\le y\le11/5$, the nearest points to
the three copies are uniquely $(10,0),(10,0),(20,0)$ respectively,
with common squared distance $25+y^2$. For each competitor the
difference of squared distances is affine in $y$, so the two
endpoint tests by orthogonal projection onto all segments suffice.
The boundary of the sweep, formed by $kH$, the reversed access,
and the straight start segment, has odd index along the entire
interval. There is no square at this pole, checked by intersecting
the three polygons. Thus moving centers need not move the shared
point. This is a local example on a single band. It does not supply
the branch hypotheses or exclude squares elsewhere.

## 5. A restriction on the shared normal

There is more information at the equal target. On a sequence of
failures pass to a subsequence with $B_j/|B_j|\to e_j$ for $j=0,1$.
Neither pin can be zero by the no-inward-disk conclusion of the
branch argument. The continuum in §3 can be chosen so that at every
nonzero center **some** shared point satisfies
$$
 \big(n\cdot(1-i)e_0\big)\big(n\cdot(1-i)e_1\big)\le0,
 \qquad n=(A-P)/u.
 \tag{4}
$$
Dots denote real Euclidean products. Keep only centers having this
property and the odd bit, adjoining zero. This still defines a
compact set by the same limiting argument. We prove intersection
with every cut in §3 after a sufficiently small generic translation
of its polygon inside the allowed open band.

**Regular cuts.** Put $K_1=K$, $K_2=kK$, $K_3=iK$ and use their
exterior distances $d_j$ near an odd equal-distance center. For a
generic polygon translation, every such center on the polygon
lies on one open edge and has exactly two different nearest
points $P,Q$ to the union. Three or more occur only countably
often. A single point would lie on all three boundaries off the
pole. Among the indices supported at $P$ and those at $Q$, neither
set can contain the other as their union has size three. Thus
some index $l$ has unique nearest point $P$ and another $h$ has
unique nearest point $Q$. The remaining $j$ may use both.

Near this center the increments of $d_l-d_h$ differ from their
linear approximation with gradient $n_P-n_Q\ne0$ by arbitrarily
little times the length of the increment, with
$n_X=(A-X)/u$. Compare distances to nearest points at each end
of the increment. These nearest points all tend to the corresponding
unique contact, and the ordinary distance gradients converge
uniformly on the short segments. Thus the bisector is locally
a Lipschitz graph by strict monotonicity in the gradient direction.

Use countably many such charts. Each graph has area zero,
so vertices miss the candidates for almost every translation.
At each center in question the graph is differentiable there by
the increment estimate. For an edge direction where the along-edge
derivative vanishes, the normal coordinate to the edge has derivative
zero on the graph there. The one-dimensional area formula for
Lipschitz functions makes the set of such offsets null. This justifies
the genericity assertion and gives a nonzero along-edge derivative
for $d_l-d_h$. Each candidate is then isolated on the polygon.
Compactness of the odd equal-distance test on the polygon gives
finitely many.

**Cylinder degree.** Near any one such center the moving distances
are exactly the translates
$$
 d_i^B(X)=d_i(X-c_i(1-i)B),\qquad (c_1,c_2,c_3)=(0,1/2,1).
$$
Here $i$ as a subscript indexes the copies. All three points remain
in the strict exterior. In a short edge interval $d_l^B=d_h^B$
has a unique solution $X(B)=A+O(|B|)$, continuous by strict
monotonicity, the increment bound and opposite end signs. On this
solution put $g(B)=d_j^B(X(B))-d_l^B(X(B))$.

Split $K_j$ into small compact patches around its active points
and the part away from them. The latter has strict clearance.
Subtract the $l$ distance for the patch at $P$, the $h$ distance
for that at $Q$. The first-order $X(B)-A$ terms cancel. It follows
that $g(B)$ is, up to $o(|B|)$, the minimum of the applicable
terms in the following list,
$$
 -(c_j-c_l)n_P\cdot(1-i)B\quad(P\in K_j),\qquad
 -(c_j-c_h)n_Q\cdot(1-i)B\quad(Q\in K_j).
$$
This expansion uses only differentiability at $A$ of each patch
distance with unique nearest point.

If all odd candidates fail (4), each applicable term has the
same nonzero sign at the two limiting pin directions, for that
term separately. So does the minimum. Hence $g$ has the same
strict sign at the two late pins in each candidate interval. All
selected seam hits are excluded. Outside these intervals selected
cylinder hits are excluded by compactness. On each interval one
eliminates $r$ and the edge coordinate by the triangular change
using the equal $l,h$ comparison. The remaining one-variable
degree is zero because the endpoint signs agree, even if the
intermediate path of $B$ folds. The bit stays odd on the interval
near the candidate. The two open pin disks also contribute zero
under failure of pinning. This contradicts §2, proving (4) on
some candidate. The polygon cut proof now gives the asserted
continuum with the normal restriction.

**When $e_0=e_1$.** In every small positive band of center radii
there must then be a straight segment shared by two boundaries,
parallel to $(1-i)e_0$. To see this, restrict the continuum to a
nontrivial subcontinuum inside the band. Here and below one can
take the component of an interior point in a small closed ball
missing another point. It reaches the ball boundary by compact
quasicomponent separation, since otherwise a clopen neighborhood
there would separate the original continuum. A finite closed cover
by the pair of copies and the two choices of normal in (4) has a
member with relative interior. Again take a nontrivial subcontinuum
there. Now $n$ is fixed and $P=A-un$ is continuous. It is injective
since at a repeated $P$ the smaller disk would lie in the larger
one with every other contact strictly inside. There must be another
contact by square exclusion.

Write $u_0>0$ for the minimum radius on this compact set.
Comparing $P$ and $P'$ to each other's disks gives
$$
 |n\cdot(P-P')|\le |P-P'|^2/(2u_0).
$$
Restrict further so the diameter of the shared points is $<u_0$.
The transverse projection is injective with Lipschitz inverse
by the displayed bound and Pythagoras. Its image is a nontrivial
interval. The normal coordinate on that interval has increments
bounded by a constant times the squared transverse increment.
Subdivision makes it constant, proving the segment claim. In the
original curve the two segments have directions differing by
$45^\circ$ or $90^\circ$. The polygon in §4 lacks this fixed
normal requirement.

## 6. Scope and review

Euclid supplied the two-disk degree and directional obstruction.
Connector independently checked the two-patch minimum, found the
polygon refinement and verified removal of even seams before splitting
the degree. Euclid confirmed the seam correction. The lead used
continuous cuts, added the fixed-contact example and formalized
the following parts.

* [PinSphere](../SquarePeg/PinSphere.lean) checks the size and
  nearest-face bounds, the diamond chart, the axis signs and (2)
  given a chord match.
* [PinLimit](../SquarePeg/PinLimit.lean) proves the compact
  cut-to-continuum implication including passage from approximating
  tests separately on each cut.
* [CommonTangent](../SquarePeg/CommonTangent.lean) proves the
  three-copy nearest relation from signed distance data, the
  extension over countably many exceptional centers and the
  shared-contact triangle conclusion, with its scale bounds.

The geometric input, degree computations, polygon and normal arguments
remain on paper. Even exact pinning can go to zero in scale. Shared
contacts in (3) need not supply a common fourth point. C4 and ROOT
remain open.
