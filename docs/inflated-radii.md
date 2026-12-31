# A square reconstructed from four radii

**Status.** Paper proof with Lean checks of the reconstruction, the
scale estimates and the conditional connected-family argument. The
topological degree and isotopy arguments below are on paper. C4 and
ROOT remain open.

Orient a Jordan curve $\Gamma$ positively. Write $\Omega$ for the
bounded component, $O\in\Omega$ and $\rho=\mathrm{dist}(O,\Gamma)$.
Call a square *plane-elegant* if the marked curve is ambient isotopic
to its oriented polygonal boundary relative to the four vertices.
There is no requirement to fix $O$ in this last definition.

* If $|P-O|\le(1+\sqrt2)\rho$ for all $P\in\Gamma$, there is a
  plane-elegant square of side at least $\sqrt2\,\rho$. The
  inequality may be an equality.
* Without a ratio assumption, suppose there is no plane-elegant
  square. At **every** interior point a compact family of four
  boundary marks on successive $45^\circ$ rays carries an odd
  phase degree. We can keep the isotopy class of the radial graph
  relative to all four marks **and** $O$. One connected set contains
  a balanced configuration and all four types of true three-corner
  contact. The triangles occur at separate members.

The [turn barrier](../research/2026-12-12-turn-barrier.md) supplies
the reconstruction formula. The [polar sweep](polar-sweep.md) and
[moving probes](moving-probes.md) already give balance and the
unfiltered phase obstruction in related coordinates. Here the new
ingredient is a common increase of all four squared levels. It gives
ordered target angles on the whole domain and allows the stronger
isotopy restriction and the exact threshold.

## 1. Minimal increase

Take squared levels $(r,m,p,n)$ in a common positive compact interval.
On $r+p=m+n$ define
$$
 \delta=4rp-(m-n)^2,\qquad
 z=\max\left(0,\frac{\sqrt{(r-p)^2+(m-n)^2}-(r+p)}2\right).
$$
After increasing all four by $t\ge0$ the discriminant becomes
$(r+p+2t)^2-(r-p)^2-(m-n)^2$. Hence $z$ is the least increase
making it nonnegative. Both $z$ and the discriminant are cyclically
invariant on balance. In the next display use the **increased**
levels $R,M,P,N$ at $t=z$ and set
$$
 a_0=\sqrt R,\quad u=(M-N)/(2a_0),\quad v=\sqrt{P-u^2}.
$$
In order the auxiliary square has vectors from $O$
$$
 (0,-a_0),\quad
 ((u+v+a_0)/2,(v-a_0-u)/2),\quad
 (u,v),\quad ((u-v-a_0)/2,(v-a_0+u)/2).
$$
The squared norms are $R,M,P,N$. The dot product of the first and third
vectors is $-a_0v\le0$, placing $O$ in the closed circumdisk. Conversely
the first direction, the squared radii, positive orientation and this
disk condition determine the square uniquely, including $v=0$.
Indeed the split $M-N$ recovers $u$, and the disk condition fixes
the sign of $v$. This proves cyclic equivariance up to common rotation.

No two rays agree. On the line through any two vertices the closed
circumdisk cuts out precisely their segment, and $O$ is neither vertex.
Each directed consecutive angle therefore varies continuously in
$(0,2\pi)$. Their sum is $2\pi$ by deformation to equal levels on
the convex balanced slice. Denote them by $g_0,\ldots,g_3$.
**Extend to the entire cube** by first taking the Euclidean nearest
projection to the balanced slice in that cube. This continuous
projection commutes with cyclic shift. Put $\beta_0=0$ and
$\beta_i=\sum_{j<i}g_j$. This extension keeps the real lift and
the cyclic rule even off balance.

Two useful bounds follow. For original levels in $[s,s+w]$ with
$w^2\le4s(s+w)$, write $d=|m-n|$. Then
$rp\ge s(r+p-s)\ge s(s+d)$ and $d^2\le4s(s+d)$ by convexity
on $[0,w]$. Hence $z=0$. This is the closed ratio in the statement
when $s=\rho^2$. Also any square with $O$ in its closed circumdisk
and all vertex distances at least $\rho$ has side at least
$\sqrt2\,\rho$. If its circumradius is $H$ and the offset of $O$
from its center is $h\le H$, the nearest vertex distance squared
is at most $H^2+h^2-\sqrt2 Hh\le H^2$. For $h=0$ equality holds.
[InflatedRadii](../SquarePeg/InflatedRadii.lean) also checks this
bound algebraically.

## 2. The marked reference class

Give four labeled boundary marks, in positive cyclic parameter order
and positive cyclic order of distinct rays about $O$, a reference
curve. Use the radial graph through them, interpolating log-radius
linearly on each directed interval. Keep the tuple if $\Gamma$ is
ambient isotopic to that graph fixing the four marks and $O$.
Call such tuples eligible. This convention uses **actual** angles
and radii and applies independently of the auxiliary levels. On each
forward boundary arc the lifted change of argument at $O$ is exactly
the corresponding positive gap, with no extra turn.

Eligibility is relatively clopen wherever both orders hold. In a
small parameter chart move the marks on the Jordan curve by an ambient
motion using a Schoenflies chart and interpolation on the two sides of
the boundary. An interior point can be moved at the same time by a
local disk motion. The reference graphs have their own ambient
motion by angular interpolation and positive radial rescaling on
each ray. The difference of the motions follows a path fixing the
initial marked configuration pointwise, so the relative classes
continue together. This also works during an ambient isotopy of
the original curve. This argument takes place on open parameter
charts and requires no paths in any zero set.

On balanced, zero-cost, matching targets up to a common rotation,
the actual vertices are a square. After **forgetting** $O$ the graph
is isotopic to its straight boundary rel vertices. To check this,
contract the levels to a common level along the balanced segment.
The zero-cost inequality
$\|(r-p,m-n)\|\le r+p$ is convex, so the vertices remain a square.
Graph and polygon follow the same vertex motion. At equal levels a
radial interpolation identifies the two rel vertices, and the two
ambient motions transport this equality of classes. One cannot
require the straight boundary to enclose $O$ here.

## 3. One odd count across the cyclic seam

Use four independent circle parameters $q$, with actual squared
distances $s(q)$, and one interpolation coordinate $t\in[0,1]$.
Impose the four angular targets
$$
       T_i(q,t)=\beta_i(s(q))+t\,g_3(s(q)) \pmod {2\pi}.
$$
Only eligible zeros are counted. The angular zeros are compact and
cannot collide because their gaps are strictly positive on the cube.
Hence eligibility isolates compact parts. For $t=0$ the local
degree of the four angular errors is $+1$. Deform the lifted targets
to $i\pi/2$ by linear interpolation, preserving strict order. With
these fixed targets deform the curve to the positively parametrized
concentric circle, fixing $O$. For instance extend a boundary
identification by Schoenflies, matching $O$ inside and fixing a
large outer circle by the annulus theorem. Use the Alexander isotopy
centered at $O$. A possible positive reparametrization is connected
to the identity by interpolation of increasing lifts. The round
circle has a unique eligible zero of positive sign. Balance is not
imposed in this calculation.

Identify $(q,1)$ with $(Rq,0)$ where $Rq=(q_3,q_0,q_1,q_2)$.
By equivariance of the projected gaps the targets at 1 are the
left shift of those for $Rq$ at 0, with the wrapped angle increased
by $2\pi$. Thus angular errors glue by permutation. Near their
zeros use principal error coordinates, a section of the real
permutation bundle over this mapping torus. Add the fifth test
$L=m+n-r-p$, which reverses sign at the seam and so is a section
of the sign line.

The eligible five-equation zero set has local degree **one modulo
two**. Here are details for continuous data. Take an open isolator
with compact closure inside the angular error charts, containing
all eligible angular zeros and no other zeros even on its closure.
Make a small smooth transverse approximation of the four errors on
it, also transverse on the seam. This gives a compact boundaryless
one-manifold whose total number of seam crossings is odd by the
slice calculation. Approximate the last section transversely on
the one-manifold, avoiding zero at its finitely many seam points.
On each circle of this manifold the parity of its zeros equals
the parity of its seam crossings, by following the sign. This
computes local degree by transverse approximation. Compactness
keeps perturbed zeros away from the isolator boundary, and in any
prescribed neighborhood of the true simultaneous zeros for small
enough perturbations. This proof allows a continuum of exact zeros,
including exact zeros at the seam.

In the closed annulus case use the interval in §1 containing the
actual levels. At any simultaneous zero the angle rule uses the
balanced levels themselves and the cost is zero. Sections 1 and 2
give the stated square and size.

## 4. What remains at positive cost

Assume henceforth that no plane-elegant square exists. At every
eligible simultaneous zero $z>0$, so $v=0$ and $O$ is on the
auxiliary circumcircle, distinct from every vertex. By the
inscribed angle theorem, exactly three gaps are $\pi/4$ and the
remaining gap is $5\pi/4$. Name the vertices $A,B,C,D$ starting
just after that long gap. Write $a,b,c,d$ for their **actual**
positive distances from $O$.

Write $a',b',c',d'$ for the increased distances. In the south
frame of §1, $u=c'>a'>0$ because the opposite ray is two
positive steps of $\pi/4$ away and the fourth ray is three such
steps away. Consequently
$$
  \sqrt2 b'=a'+c',\qquad \sqrt2 d'=c'-a'.
$$
Subtracting the same $z$ from the four squared levels preserves
the differences. We have
$$
 a^2+c^2=b^2+d^2,\quad c>a,\quad
 b^2-d^2>2ac,\quad c^2-a^2>2bd.                 \tag{1}
$$
Indeed the two strict inequalities hold with equality for primed
levels before reducing their positive products. Conversely the
first three conditions in (1) force positive cost. The increased
levels have discriminant zero, and $b^2-d^2>0$ gives $u=c'>a'$.
Thus the long gap is precisely the last one. This also recovers
the fourth inequality.

### Removing the redundant angle

The projected cost is positive in an open neighborhood of these
zeros **even off balance**, so the projected target gaps there
still have these four values. Use the long target gap to reorder
the variables. With initial slot $j=0,1,2,3$ in the canonical order,
the target of $A$ is
$$
           \theta=-j\pi/4+t\,g_{j-1}\pmod {2\pi}
$$
where $g$ now refers to canonical order with indices modulo four.
The four charts in order $0,3,2,1$ cover $[0,5],[5,6],[6,7],[7,8]$
in units of $\pi/4$. The endpoints are identified exactly by the
seam. On this open locus we therefore have product coordinates
consisting of the canonical tuple and one circle $\theta$.
Reorder the angular errors the same way and multiply $L$ by
$(-1)^j$ to get the canonical $L=b^2+d^2-a^2-c^2$. This is a
bundle trivialization there. Homeomorphic changes of coordinates
suffice for local degree modulo two.

Use $\arg((A-O)e^{-i\theta})$ near zero as the last coordinate.
Subtract the first angular error from the other three. The first
coordinate now contributes a single degree-one factor modulo two.
We are left with the three angles relative to $A$ at
$\pi/4,\pi/2,3\pi/4$ and the canonical $L$ near (1). In particular
there is no multiplicity of four at the reduction.

### Replacing balance by a phase

Set $k=\sqrt2$ and, in a frame where $A-O$ points to the right,
write the four points relative to $O$ as
$$
     a,\quad b(1+i)/k,\quad ic,\quad d(-1+i)/k .
$$
On these angle zeros put
$$
   X=kb-a-c,\qquad Y=c-a-kd,\qquad
   V=(kd+\max(0,c-a),\,kb+a+c).
$$
If $X=Y=0$ the marks themselves are a square in the disk condition
of §1 with zero cost. Such a square would be plane-elegant by §2.
The normalized phase $F$ of $X+iY$ is therefore defined on the
entire compact eligible angle locus $M$ and on a neighborhood.

On the first quadrant $X,Y>0$ one has $c>a$ and
$$
       X V_2-Y V_1=2L.
$$
There, equality of the *directed* phases of $(X,Y)$ and $V$ is
equivalent to balance. Balance with $X,Y>0$ gives (1) by
squaring $kb>a+c$, and conversely (1) implies $X,Y>0$ by
squaring in both comparisons. The phase equation thus recovers
**all and only** the selected roots on $M$. In a local chart
at phase agreement its sine is the displayed determinant up to
sign and a positive continuous factor. This preserves the local
mod-two degree. Using the determinant alone on the whole angular
locus would also count the opposite direction.

Since $V$ lies in the positive quadrant, its argument deforms to
any constant or continuous real request. Keep the three angle
equations fixed. All preimages stay in $M$, so the local degree of
the four-variable test remains odd. If $F$ had a continuous real
lift on $M$, extend it by Tietze and correct it near $M$ by the
small principal argument of the quotient. Contract the exact lift
there to a constant missing a fixed target. This contradicts odd
degree. Here and below the degree refers to the four equations
on a neighborhood, even if $M$ has no manifold structure.

These proofs also work with **no parameter-order or isotopy
selection**, under exclusion of every square. Keep all four
independent circles. At the concentric circle the angular test
still has just one root. This gives a second odd count. One
cannot infer that an arbitrary clopen part of the selected
degree survives after dropping the filter. In the coordinates
of [moving probes, §1](moving-probes.md) the old radial pair
is $((X+Y)/k,Y)$ with labels $(Y,Z,W,X)$ there corresponding
to $(B,C,D,A)$ here.

## 5. Several exact tests on one continuum

The argument about lifts is enough to force one compact connected
subset of $M$ spanning the sector $[-90^\circ,135^\circ]$,
with the phase restricted to this sector. For example apply
[connected localization](../SquarePeg/PhaseLocalization.lean)
to the quotient of the residual phase by the requested phase,
shifted by a half-turn, with empty fixed set. Project the
connected set of matches to $M$. The requests
$(1-|t|,\min(t,1))$ for $-1\le t\le2$ cover exactly this sector.
On it $X\ge0$ or $X+Y\ge0$, so $b\ge k\rho$ since
$$
    X+Y=k(b-d-ka),\qquad Y-X=k(kc-b-d).
$$
For $0^\circ$ through $135^\circ$ one has $Y\ge0$,
so $c\ge(1+k)\rho$ as well. For $0^\circ$ through $90^\circ$
one has $b>(1+k)\rho$.

For the two diagonals the predicted coordinates, signed on
their respective rays, are
$$
   b^*=(a+c)/k,\quad d^*=(c-a)/k,\quad
   a^*=(b-d)/k,\quad c^*=(b+d)/k .
$$
Thus the same continuum meets the following tests.

| Phase | Three true contacts | Right vertex | Remaining comparison |
|---|---|---|---|
| $-90^\circ$ | $ABC$ | $B$ | $d>d^*$ |
| $-45^\circ$ | $DAB$ | $A$ | $c<c^*$ |
| $0^\circ$ | $CDA$ | $D$ | $b>b^*$ |
| $45^\circ$ | $BCD$ | $C$ | $a<a^*$ |
| $90^\circ$ | $ABC$ | $B$ | $d<d^*$ |
| $135^\circ$ | $DAB$ | $A$ | $c>c^*$ |

At $-90^\circ$ one might have $d^*\le0$. At $45^\circ$
the relation is $b+d=kc$, which does not imply $b=c$.
The determinant $XV_2-YV_1$ changes sign from positive at
$0^\circ$ to negative at $90^\circ$. Its only zeros on the
sector are positive-ray agreements, giving (1) on the same
continuum. Both middle radii there exceed $(1+k)\rho$ and
are within a factor $k$ of one another. This does not make
the intermediate configurations genuine triangles.

For continuously varying centers in a compact connected metric
parameter space, the same joint count gives one compact
connected family covering every parameter and every phase in
any prescribed compact interval. Indeed clopen pieces of the
total solution set have locally constant fiber degree by
compact isolation and ordinary local homotopy invariance.
If each component missed some fiber, clopen neighborhoods
missing fibers and a finite disjoint refinement would give
total degree zero. One may require balance instead by using
the direction $V$. Uniform separation holds on each such
compact set of centers.

## 6. A mark that follows a loop

Take an arbitrary continuous closed loop of pairs $(O(q),p(q))$
in $\Omega\times S^1$ where the parameter of the requested mark
$p$ winds oddly. Append the equation $B=\gamma(p(q))$, using
one circle equation on the boundary parameter, to the four
tests with center $O(q)$. The combined five-dimensional degree
is odd. Contract the center loop in $\Omega$ with $p$ fixed.
At a constant center the first four equations are independent
of $q$, and for each transverse approximation of them the last
equation contributes precisely the winding of $p$ modulo two.
The compact isolator persists during the homotopy. This is
the loop test of [moving probes, §4](moving-probes.md) with
the new selection. It also works with $C$ or any fixed fraction
of the forward parameter interval $BC$, which extends continuously
near the eligible tests since the marks are distinct.

Choose an orientation-preserving Schoenflies parametrization
$\phi$ of the closed Jordan disk with boundary map $\gamma$.
Set $O(q)=\phi(hq)$ and $p(q)=q$, $0<h<1$. On a compact interval
of $h$ we may keep the fraction in $[0,1]$ and select one connected
family covering the product of those intervals, by the clopen
argument of §5. For the balanced request and either endpoint
fraction, all four contacts collapse uniformly as $h\to1$.
Indeed the pinned middle distance is at most
$\max_q|\phi(hq)-\phi(q)|$, and (1) controls the other three
by a constant times it. No such bound is asserted for intermediate
fractions. For the $B$ pin alone, $X,Y\ge0$ also force all radii
to be $O(b)$, since $a+c\le kb$ and $kd\le c-a$.

## 7. Why radial signs alone do not finish the proof

At $90^\circ$, $Q$ predicted at $d^*$ and the actual mark $D$
satisfy $D\in(O,Q)$. Even full eligibility at these marks
does not determine the side of $Q$. In integer coordinates take
$O=(0,0)$ and use the polygon in this order, closing at $A$.

~~~text
 A=(4,0), (16,0), (16,20), (-12,20), (-12,0), (-3,0), (-3,6),
 (-8,6), (-8,16), (12,16), (12,4), B=(8,8), C=(0,12), D=(-2,2), (0,-4).
~~~

The polygon is simple and all four open spokes lie in its interior.
Cutting along the spokes gives four disks. Their boundary
identifications with the corresponding radial-graph sectors
extend over the disks by Schoenflies. Extend over an outer annulus
by the identity on its outer circle. The resulting plane
homeomorphism fixes the entire tree of spokes pointwise.
It is isotopic to the identity rel this tree. Indeed cut the
sphere along the finite star, obtaining a closed disk with
infinity as an interior marked point. The induced disk map
fixes its boundary pointwise and fixes infinity, so apply the
Alexander isotopy centered there and reglue. Both $O$ and
$Q=(-4,4)$ have winding one. The arc $CA$ crosses $OQ$ at $D$,
and the arc $AB$ crosses it once more at $(-3,3)$.
[Exact tests](../tests/test_center_rays.py) check the polygon
and the increase and seam conventions. This example concerns
a local inference and makes no square-exclusion claim.

[CenterRays](../SquarePeg/CenterRays.lean) checks the two
diagonals, (1), restoration at minimal cost and the phase
algebra. [CenterPhase](../SquarePeg/CenterPhase.lean) checks
the connected sector and its simultaneous conclusions under
the explicit no-square and no-lift hypotheses. The paper
argument giving these hypotheses uses degree, the topology
of marked curves and the distinction between selected and
unselected counts. The remaining issue is to force the other
endpoint of a diagonal, or the correct side change along a
connected family **of genuine triples** away from collapse.

**Research and checks.** Degree and Connector developed the
reference and the common increase. The lead used the projected
cyclic gaps and the two diagonal errors to transfer the count.
Erdős checked the seam, eligibility and local degree independently.
Turn and Degree checked the enlarged sector, including the
correction at $45^\circ$. Ramanujan supplied the polygon. Cusp
and Euclid separately investigated how a pin can approach the
boundary. Their estimates are not needed above. Scale compared
the angular barriers on a slit, and Gauss pursued a separate
configuration-space approach. The ten roles ran in batches.
