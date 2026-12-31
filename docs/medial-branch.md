# A medial branch with odd degree between the nearest contacts

**Status.** Paper argument for an arbitrary Jordan curve under
square exclusion. It uses the [center degree](inflated-radii.md)
and standard planar topology. The Lean files linked below prove
specific metric, order and angular assertions. The passage from
the center degree to the branch and its marked arcs is on paper.
C4 and ROOT remain open.

Let $\Gamma=\gamma(S^1)$ be positively oriented, $\Omega$ its
interior, $\rho(O)=\operatorname{dist}(O,\Gamma)$, $k=\sqrt2$
and $K=1+k$. Fix **one** of the following tests throughout.

* Under exclusion of a plane-elegant square use the eligible test,
  with the radial graph class relative to the center and four marks.
* Under exclusion of every square one can also run the **entire**
  construction with the all-orders test, without the class or
  parameter-order restriction.

The resulting branches can differ. As in
[§4 of the center argument](inflated-radii.md#4-what-remains-at-positive-cost)
the four marks $A,B,C,D$ have distances $a,b,c,d$ on consecutive
rays spaced by $45^\circ$. Put
$$
       X=kb-a-c,\qquad Y=c-a-kd.
$$
Three relative angles and the directed phase of $X+iY$ give
a test of degree one modulo two at every fixed interior center.
We also use the variable positive phase prescribing balance there.
All degrees below use compact isolation, with center paths in
compact subsets of $\Omega$. In particular they do not count
individual roots of a tangential intersection.

**Conclusion.** There is a simple locally rectifiable arc of
centers tending to a single $Z\in\Gamma$. Every center on it has
at least two nearest contacts. Except at countably many centers
there are exactly two. At every such ordinary center sufficiently
far along the arc, the following hold.

1. The short parameter interval $I$ between the contacts contains
   $Z$ in its closure and has odd degree with $B\in I$ at **each**
   phase from $-90^\circ$ through $135^\circ$, and at balance.
2. On every tail there is an open interval of strictly decreasing
   new radius records on which the counterclockwise angle $\omega$
   between the two nearest spokes in the order of $I$ satisfies
   $2\arccos(1/K)<\omega<\pi$ at ordinary centers. There the
   diameter of $\gamma(I)$ exceeds $\sqrt{2+2\sqrt2}\,\rho$.
   The limit $Z$ admits no positive inward tangent disk.
3. For the eligible test, one actual triangle $C,D,A$ with
   prediction $Q$ has a subarc of $\gamma(I)$ between $A$ and $C$
   sweeping more than $267.5^\circ$ about $Q$ under exclusion
   of every square. Under plane-elegant exclusion alone, on the two-sided
   germ at $Z$ no nonzero linear projection is weakly monotone.

We include a fixed physical pin alternative in §5. None of these
claims identifies different phases with a single quadruple.

## 1. A barrier for odd loops

Use a closed Schoenflies disk chart. In a thin open collar all
nearest parameters are within $1/8$ turn of the center's disk
longitude by uniform continuity in both directions. Use this
chart window to take intervals between nearest contacts. A mark
$B$ in this window at phase zero satisfies
$$
   c=a+kd,\qquad b>(a+c)/k=ka+d\ge K\rho.
$$
In fact $b>\rho$ throughout the sector of the conclusion. For
$X\ge0$ use $b\ge(a+c)/k\ge k\rho$, and for $X+Y\ge0$ use
$b\ge ka+d$. The variable positive phase joins these by a
homotopy in the first quadrant. Thus every nearest cut is clear
at all these requests.

For a pair of distinct nearest parameters take the mod-two
degree at phase zero restricted to $B$ strictly between the cuts.
It is additive over subdivisions by clear cuts. It is stable for
small changes of center and cuts, even when the moved cuts are
no longer nearest. Indeed the roots at a fixed center form a
compact set away from both cut faces, and all nearby roots
stay close to this set by compactness. These properties also
hold when coalescing clear cuts are assigned count zero. Changing
phase as above preserves the degree.

Let $H$ consist of centers with an odd pair. It is relatively
closed in the collar. Take limits of pairs, using nearestness
and stability. Coalescence would give zero. In particular on
each compact band the separation in the plane of the two
contacts of an odd pair has a uniform positive lower bound.

Every loop of odd longitudinal winding in the collar meets $H$.
Otherwise at each point on the loop choose one nearest parameter
as a fixed cut on a small neighborhood. It stays clear, and its
degree to **any** nearest parameter at each neighboring point is
zero. For if this failed, a subsequence of offending choices
would converge to another nearest choice at the original center,
contradicting stability. Fix all cuts in overlapping windows close
to the moving longitude. Subdivide the loop into pieces in these
neighborhoods. On each piece pin $B$ to the chosen cut. Pause
the center at each joint and interpolate the cut in the local
parameter window. The path of pins has the same winding as the
longitude by proximity. During each pause the degree between
the two cuts is zero by addition through a nearest choice.

By the [loop test](inflated-radii.md#6-a-mark-that-follows-a-loop)
the combined degree with this pin is odd. Yet away from the
pauses there are no roots. Each pause contributes its interval
degree by eliminating the affine interpolation variable with its
single circle equation. A constant pause contributes zero.
All subdivision endpoints are clear. This contradiction uses
neither a continuous nearest selection nor a generic center loop.

In every closed collar band $H$ therefore contains a compact
connected set meeting both rims. If it did not, separation by
clopen sets of the compact intersection with the band would
partition it into two compact sets missing opposite rims. In
abstract annulus coordinates take a small polygonal neighborhood
of the inner rim and its part, disjoint from the outer rim and
its part, with the inner part in the relative interior. For
example interpolate a separating function on a fine triangulation
and take a level avoiding all vertex values. Its internal
frontier is disjoint from $H$ and has total winding one up to
sign. Some frontier loop has odd winding, which is impossible.

## 2. Extracting a simple end

Here are the metric facts used in the extraction. They apply to
an arbitrary compact set $G$ in the plane. For nearest contacts
$p$ at $U$ and $q$ at $V$, adding the two squared-distance
comparisons gives
$$
                 (V-U)\cdot(q-p)\ge0.
$$
Thus centers with nearest contacts in both closed $\epsilon$-balls
about $p_0,q_0$ satisfy
$$
   |(V-U)\cdot(q_0-p_0)|\le 2\epsilon|V-U|.
$$
When $|p_0-q_0|\ge4\epsilon$, projection perpendicular to the
patch separation is injective there with inverse Lipschitz
constant at most two. A finite cover of $G$ by sufficiently
small patches now puts the centers with two nearest points a
fixed positive distance apart on finitely many Lipschitz graphs.
In bounded regions this gives finite one-dimensional Hausdorff
measure. Also the open interiors of the convex hulls of nearest
sets at distinct centers are disjoint by the first comparison.
Each center with at least three nearest points contributes a
nonempty such open set, since a line meets a circle at most twice.
There are only countably many. Finally each open radius to a
nearest point has just that point nearest, by the strict
triangle comparison. [MedialContact](../SquarePeg/MedialContact.lean)
verifies these comparisons, the finite patch cover, and
countability via open sets defined by strict support.

Fix a rim in the collar and take outer rims tending to the
boundary. The continua from §1 lie in $H$ and have finite length
on compact bands by the preceding estimates. Each thus contains
a simple arc between the rims. We recall the topological detail
used here and again below. A compact connected metric set with
finite one-dimensional Hausdorff measure locally except possibly
at one point is locally connected. Otherwise for some closed ball
about a point of failure there are infinitely many different
components of the intersection reaching the half ball. Indeed
if only finitely many reach it, the component of the center
contains a relative neighborhood there by compactness. Take
the ball small enough to miss the exceptional point unless
centered there, and small enough to miss some of the set. Each
of these components meets the sphere by boundary bumping. Their
disjoint outer half-annulus portions each have measure at least
half the radius, by applying the distance function. This is
impossible. Local connectedness gives arcwise connectedness by
the Peano continuum theorem.

At every ordinary internal point $W$ of such an arc the two
nearest radii form a crosscut of the Jordan disk separating
the two sides of the arc. In fact no other medial point lies
on this crosscut. Locally along the arc the two contacts must
approach the two distinct contacts at $W$, by compact-band
separation and upper semicontinuity. Apply the graph estimate
with arbitrarily small fixed patches. The scalar projection is
strictly monotone on a small arc about $W$ and the secants from
$W$ on opposite sides tend to the two opposite perpendiculars
to the contact chord. These directions are strictly in the two
different sectors of the spokes, including for an antipodal
pair. This proves the crossing locally and hence globally.

Pass to a Hausdorff limit in the closed disk of the arcs, also
taking limits of both endpoints. This connected compact limit
meets $\Gamma$ only at the terminal limit $Z$. Indeed for any
sequence of arc points approaching the boundary choose ordinary
interior points just before them arbitrarily close, possible
by countability. Their crosscuts and their short boundary
intervals have vanishing diameters. The closed short pockets
bounded by these unions also have vanishing diameters, since
each lies in the convex hull of its boundary. Initial endpoints
stay away. All subsequent points including the terminal
endpoints must therefore approach that same boundary limit.
Off $Z$ the limiting set still lies in $H$ by relative
closedness and hence has locally finite length. The preceding
argument gives a simple arc in this set from the initial limit
to $Z$. Take it with $Z$ omitted.

At late ordinary centers the short closed intervals are nested
toward $Z$. Indeed the later centers are in the short pocket by
the same crossing argument. Their open radii cannot meet an
earlier open spoke. A meeting would give the same nearest
endpoint by uniqueness, and then one center would be on the
other's radius. The radii also cannot meet the earlier center
in their interiors. Their endpoints consequently belong to
the earlier closed interval. This proves nesting, and $Z$ lies
in all these closed intervals by passage to the limit. Their
diameters tend to zero. In particular all $B$ marks in the
interval collapse to $Z$. At phase zero all four collapse
because $a+c<kb$ and $kd=c-a$. At $-90^\circ$ the location of
$D$ need not be controlled by $b$.

## 3. A radius excursion and record intervals

For **every** fixed starting time on the arc and **every**
sufficiently late ordinary $W$ there is a center $U$ from the
starting time up to but excluding $W$ such that
$$
              |U-W|+\rho(W)>K\rho(U).                    \tag{1}
$$
If $Z$ itself is a phase-zero $B$ at the starting center, use
that center and take the limit on the left. Otherwise all
phase-zero $B$ marks at the starting center miss the closed
interval of $W$ for $W$ sufficiently late. Keep the two
physical contacts of $W$ fixed as cuts. The phase-zero degree
between them changes from zero to one, so somewhere one cut
is an actual $B$. Use $b>K\rho(U)$ and the triangle inequality.
This works independently of which contact pair the intermediate
centers have. [MedialBranch](../SquarePeg/MedialBranch.lean)
checks the fixed-cut argument given its discrete degree data,
including the strict length deficit in (1).

Parametrize by arclength toward $Z$, allowing total length to
be infinite. The radius is 1-Lipschitz in length. At almost
every time the tangent exists with norm one, the radius has
a derivative and the point is ordinary. Comparison from both
time directions with distance to either fixed contact gives
$$
        \rho'=-u\cdot\alpha'=-v\cdot\alpha',
$$
where $u,v$ point from the arc point $\alpha$ to its two
nearest contacts and have unit norm. The tangent bisects the
angle toward the short pocket by separation. The pocket
occupies the counterclockwise sector from the first to the
second spoke in short parameter order, since the positive
short boundary arc followed by the returning spokes bounds
that pocket positively. Thus
$$
                  \rho'=-\cos(\omega/2)
$$
almost everywhere, also for reflex angles. On each tail a
set of positive length has $\omega>2\arccos(1/K)$, since the
opposite bound almost everywhere would imply length at most
$K(\rho(U)-\rho(W))$ between any ordered centers, violating (1).

A large reflex angle alone gives no lower chord bound. To
find decreasing records write $v_0=-\cos(\omega/2)$ on ordinary
points. At every interior time sufficiently late, the two
contact parameters have one-sided limits through ordinary
points, by nesting in a common chart. Each limiting pair is
distinct by compact-band separation. At ordinary points both
limits are the actual pair. The interval from the right is
contained in that from the left. Any finite list of nearest
contacts at a common center has the same cyclic order on
its circle and on $\Gamma$, by the disjoint open spokes in
the positively oriented Jordan disk. Hence the right aperture
is at most the left, allowing shared endpoints. In particular
$(v_0)_-\ge(v_0)_+$.

The running minimum of the radius from a fixed initial point
is locally Lipschitz and tends to zero. On any late tail it has
a negative derivative at some ordinary differentiability point
$t_0$ of both functions. There the radius is a record and has
the same derivative, since off the record set the minimum is
locally constant. If $-1/K<v_0(t_0)<0$, ordinary continuity
and integration give the desired interval just to the right.
Otherwise choose $-1/K<d<0$ strictly below a later ordinary
value of $v_0$, possible by (1). At the infimum $s$ of later
ordinary times with $v_0>d$ one has $s>t_0$ and
$$
               (v_0)_-(s)\le d\le(v_0)_+(s).
$$
If $s$ itself is ordinary, continuity there rules out a
strict overshoot at $s$. The no-upward-jump inequality makes
both limits equal $d$. The radius decreases up to $s$ from
$t_0$ with derivative at most $d$ almost everywhere. On a
neighborhood of $s$ its ordinary values of $v_0$ lie strictly
between $-1/K$ and zero. This gives an open interval of new
records as claimed. No length relative to $\rho$ is asserted.

At such an ordinary center put the origin there, let $p,q$
be its contacts and choose an actual phase-zero $B$ in the
short interval. We have $K|p+q|<2\rho$, so one of $p,q$ has
projection onto the direction of $B$ less than $\rho/K$.
Its squared distance from $B$ exceeds
$$
        b^2+\rho^2-2b\rho/K>(K^2-1)\rho^2 .
$$
The same estimates give $|p-q|>\rho$. The last inequality
also follows from $2\rho\le|p+q|+|p-q|$ and $K>2$.

Suppose there were an inward open disk of positive radius
tangent at $Z$. Its center is outside every sufficiently
late short pocket. Its open radius to $Z$ must cross the
spoke crosscut if $Z$ lies strictly between the contacts.
This is impossible by nearest uniqueness on the radius and
on the open spokes. Thus $Z$ is a contact at every late
ordinary center. Take a sequence on the record intervals
above. Choose normals pointing from $Z$ to the corresponding
centers. Along a subsequence these converge, whereas radii
go to zero. For two such disks with radii $R\ge2r$ and
normals $m,n$, let $p$ be the other contact of the smaller.
Then
$$
  2R\,m\cdot(p-Z)\le |p-Z|^2=2r\,n\cdot(p-Z)
  \quad\Longrightarrow\quad |p-Z|\le 4r|n-m|.
$$
Take the two normals within $1/4$ of each other to contradict
the chord bound. This needs no monotonicity of normal directions.
The metric and subsequence assertions are verified in
[MedialContact](../SquarePeg/MedialContact.lean) and
[MedialBranch](../SquarePeg/MedialBranch.lean).

## 4. A single arc about a missing corner

For the sweep use the **eligible** branch under exclusion of
every square. This ensures the predicted vertex misses the
whole curve, even at a completion of a different class. At
one late ordinary center keep the phase-zero degree with $B$
in the short interval. In the frame with $O=0$ and $B$ on
the positive real axis,
$$
 A=a(1-i)/k,\quad C=c(1+i)/k,\quad D=id,\quad
 c=a+kd,\qquad Q=\beta=(a+c)/k=ka+d<b.
$$
Then $A,Q,C,D$ is a square, $O$ lies on its circumcircle
and $Q\notin\Gamma$.

There is a true triple $A,C,D$ as displayed for which the
eligible $B$ count in the short interval on the ray beyond
$Q$ is odd. To see this, first use the two relative angle rows
for $C,D$ from $A$, and $Y=0$. Define the moving frame by
$A$ in these rows, so the last row is the scalar angular
intersection of $B$ with the ray, restricted by $b>\beta$.
The triple roots are compact. On their fibers the open end
at $Q$ is clear by square exclusion, infinity by boundedness,
and the two nearest cuts by $\beta\ge K\rho$. The relative
class and parameter order are locally constant on the angle
locus. The selected scalar degree is consequently locally
constant on the triple roots, using the same isolator also
for sufficiently close perturbed base parameters. If every
such count were even, a small transverse perturbation of the
three independent rows in the triple variables followed by
the scalar count near each resulting root would give even
total degree, contradicting §1.

Fix that triple, $t=\arctan(a/c)$ and
$\eta=\arcsin(\rho/\beta)$. Directions from $Q$ toward
$C,D,O,A$ are respectively
$\pi/2+t,3\pi/4+t,\pi,\pi+t$. Consider the open sector
$$
               \pi+\max(t,\eta)<\psi<5\pi/2+t .            \tag{2}
$$
It contains the outward horizontal ray at $2\pi$, misses
the four fixed points $O,A,C,D$ and the closed nearest disk,
and excludes $Q$. Transport the reference class of the $B$
mark from the horizontal ray over this sector. The sector is
simply connected, so transport relative to the fixed points
is independent of path by isotopy extension for moving one
point. Along each component of the parameter preimage of the
sector the comparison with the actual marked curve is constant.
Indeed nearby motions of the actual mark along the Jordan arc
extend in a small Schoenflies chart, preserving the curve.
The parameter restrictions also stay constant, since the
endpoints $A,C$ and both nearest cuts are outside.

On each selected component the angle (2) is single-valued.
Its limits at the two ends are boundary angles by continuity,
compactness and $Q\notin\Gamma$. Only finitely many components
meet the horizontal ray, since the preimage of the ray beyond
$Q$ is compact and covered by the open components before
selection. The scalar degree of the central ray on one
component is zero for equal endpoint signs and $\pm1$ otherwise.
Odd total count implies one component runs from one sector
wall to the other. This is a single subarc in the short interval
and in the positive parameter arc from $A$ to $C$. It sweeps
the entire open sector. Compact subarcs can be trimmed to any
two interior angles by last and first passage.

Here is a rational margin for the loss in (2). Write
$u=a/c\in(0,1)$ and $h=(1+u)\cos\eta$. Since $\rho\le a$,
$$
 (1+u)\sin\eta\le ku,\qquad
 h^2\ge1+2u-u^2\ge(1+u-u^2)^2.
$$
Thus $(k-h)(k+h)\le(1-u)^2$. Also
$$
\begin{aligned}
 &(1+u)(2.41+u-u^2)-23u(1-u)^2\\
 &\qquad=(24(1-u)+226/25)(u-27/100)^2+3u/2500+173/125000>0.
\end{aligned}
$$
Together these give $23u(k-h)<1+u$. Use
$\sin t=u\cos t$ to obtain
$\sin(\eta-t)<1/23<\sin(\pi/72)$. For the second comparison
use $\sin(3x)\le3\sin x$ at $x=\pi/72$ and
$\cos(\pi/12)=(\sqrt3+1)\sqrt2/4$. The angle loss is below
$2.5^\circ$, as verified in [MedialFan](../SquarePeg/MedialFan.lean).

In particular there is a compact subarc in the closed outer
half-plane of the tangent at $Q$ to the circumcircle, meeting
both tangent rays. Its outward normal has direction $t-\pi/4$
and the two tangent directions lie strictly inside (2).
Distances to $O$ on this subarc are at least
$\beta^2/\sqrt{\beta^2+d^2}>\beta/\sqrt2$ by the distance
to that line. Also the orthogonal projections onto the
direction of $OQ$ on this same sector component take the
value $\beta$ at two points on opposite sides in parameter
of a genuine selected $B$ with projection $b>\beta$. The
three directions $3\pi/2,2\pi,5\pi/2$ are strictly inside
(2). In particular if $\mu=\operatorname{dist}(Q,\Gamma)$
then the projection repeats every value from $\beta$ through
$\beta+\mu$ with the upper end omitted. There is no known
uniform lower bound for $\mu/\rho$.

### Obstruction to a monotone germ

This only uses the eligible order and a phase-zero root in
the bracket. Suppose that height is nondecreasing in positive
parameter order on a two-sided neighborhood of $Z$, after a
rotation if necessary. Choose a late ordinary center as
origin with a phase-zero root there. The two nearest points
$P,R$ in short order and all four marks are in that
neighborhood by collapse and inverse continuity. Hence
the height of $B$ is at most $\rho$ in absolute value.
Its horizontal coordinate is at least $-\rho$. Indeed the
chord $PR$ except its ends is in the open nearest disk and
misses the curve. The two endpoint heights must differ,
since a constant-height arc would contain the chord.
The short arc closed by the returning chord bounds a
positive disk inside the Jordan disk. Its interior is to
the right of the ascending chord near the chord. Interior
heights lie strictly between the endpoint heights, so no
path in that interior can cross the chord line elsewhere.
Approximation from the interior includes plateaus at either
extreme.

Let $(g,f)$ be the unit direction of $B$. The two bounds
and $b>k\rho$ give $g>|f|$. The four heights multiplied
by $k$ are
$$
             a(f-g),\quad kbf,\quad c(f+g),\quad kdg.
$$
The last is strictly greater than the first, so a cyclic
nondecreasing reading starting at any of the four marks
must be nondecreasing from $A$ to $D$. Adding the increments
$AB$ and $CD$ gives $Xf-Yg=Xf\ge0$, hence $f\ge0$.
But the increment $CD$ is $-cf-ag<0$. This contradiction
also allows weak monotonicity. The scalar argument is in
[MedialFan](../SquarePeg/MedialFan.lean).

## 5. A fixed cut for an interval of phases

Fix any nonempty closed phase interval within the sector in §1.
Either every sufficiently late ordinary center realizes $B=Z$
at some requested phase, or take an arbitrarily late ordinary
$U$ missing $B=Z$ throughout that interval. For **every**
sufficiently later ordinary $W$, at least one of its two contacts
can be retained as the same physical $B$ on a compact connected
set of roots covering the entire phase interval with centers
on the open arc between $U$ and $W$.

Indeed at $U$ all $B$ marks over the phase interval miss the
closed short interval of $W$ by compactness. At $W$ the
interval degree is odd. Add the equation pinning $B$ to the
parameter $s$ of the short closed interval and work on the
rectangle of center time and $s$, together with the four
boundary parameters. At fixed phase the sum of the four
edge degrees is zero modulo two, by transverse approximation
on a compact isolator, since the perturbed zero one-manifold
has an even number of boundary points. The four corners are
clear. The two ends in center time give zero and one by
eliminating $s$. Thus one of the fixed-contact sides has odd
degree. It persists throughout the phase interval by corner
clearance. Compact clopen continuation gives the asserted
connected family. In detail, if no component covered the
interval, each component would have a clopen neighborhood
missing some phase by compact separation. A finite disjoint
refinement would give total degree zero by continuation.

For example on $[-45^\circ,135^\circ]$, the two extreme
phases give true $D,A,B$ triangles at the same acute $B$,
with the extra $C$ strictly nearer than, respectively farther
than, its prediction on the prescribed ray. At $90^\circ$
there is a true $A,B,C$ triangle with $D$ between the center
and its prediction. **The centers and the second acute marks
can vary.** Outside these special slices the family need not
even consist of true triples. No sign of a predicted point's
signed distance follows from a radial comparison on an
arbitrary Jordan curve.

One further test uses both middle labels. At a late ordinary
center consider $[0^\circ,135^\circ]$. Both $B,C$ miss the
nearest cuts, since $Y\ge0$ gives $c\ge a+kd$. Either the
$C$ interval count is odd too, or there is odd degree with
exactly one middle mark in the interval, with its identity
fixed. In that case exactly one of the two cuts is on the
forward parameter arc $BC$, and one can fix which cut by
splitting again. All these restrictions persist over the
phase interval. At $45^\circ$ we have $b+d=kc$ and
$b\ge ka+d$, so both middle radii are at least $K\rho$
and comparable within $k$. The intervening nearest contact
therefore forces a drop and rise by at least $k\rho$ on
the same boundary arc, whose net angle about the center is
$45^\circ$ in the eligible test. Odd counts of $B$ and $C$
separately would not guarantee one simultaneous root.

**Research and review.** Turn obtained the loop barrier and
two-mark test. Cusp supplied the extraction and fixed pin,
and corrected the large-angle argument to decreasing records.
Euclid derived the radius and projection obstructions, checked
Cusp's construction and accepted the reflex-angle correction.
Connector gave the direct two-cut proof and checked Ramanujan's
arc argument. Degree checked the angle comparisons. Erdős
tested the limitations of radius records and checked the
sector estimate. The lead strengthened (1) to every sufficiently
late prescribed pair, simplified the fixed-contact and projection
proofs and obtained the sharper angular margin. Scale and Gauss
worked on the underlying degree and alternative geometric
routes. None of the size bounds controls arbitrary smaller
returns or proves a noncollapsing fourth contact.
