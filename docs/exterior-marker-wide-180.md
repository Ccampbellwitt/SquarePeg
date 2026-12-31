# Protected beyond-Q marker for the exact 180-degree profile

**Conditional paper geometry and exact local interval inputs.**
The unrestricted conjecture remains open. For the odd exterior class
of either exact 180-degree pitch, a mark beyond the predicted square
corner is a true wide observer and cannot escape to another physical
point when its base triangle shrinks.

Use $C=A+i(B-A)$, $Q=B+C-A$, $s=|B-A|>0$, and positive
Jordan boundary orientation. The relevant reverse-order classes have
$n=(0,1,0)$: the interior carrier has $q=(0,1,0)$, the exterior
probe $q=(-1,1,0)$. Assume square exclusion.

The subsequent [model-free winding ladder](ray-ladder.md) selects a
wide degree-carrying subclass without any spiral-profile assumption.
This note preserves the stronger exact-profile claim about **every**
beyond-Q hit and the associated finite-chart size comparisons.

## 1. A beyond-Q mark of nonzero degree

On the positive arc from C to B missing A, lift

$$V(R)=\arg((R-Q)/(Q-A))/(2\pi)$$

from its residue $3/8$ at C. Its increment is $1/4+q_A=-3/4$,
so its terminal value is $-3/8$ at B. The scalar equation $V=0$
has signed fiber degree $-1$. Every root is of the form

$$Y=Q+t(Q-A)=A+\mu(Q-A),\qquad t>0,\quad \mu=1+t>1.$$

In particular Y lies beyond Q, not on AQ. Equivalently the
signed crossings of the outward ray from Q have sum $q_A$;
the return chord BC misses this ray.

One may use the common scalar
$H=\operatorname{Im}((R-A)/(Q-A))$ on $\lambda>1$ instead.
The signed sum of its fiber crossings is $-1$, including all
integer levels of V (each nonzero level has net count zero).
On the outward ray the argument and H have the same local
orientation. The same H on $0<\lambda<1$ for the reverse
interior class has signed fiber degree $-1$ in actual positive
boundary orientation: its geometric B-to-C direction is reverse.

The fiber degrees multiply the corresponding nonzero base
degrees on compact positive-size isolators. Neither marker
transversality nor uniqueness is needed. Fiber ends are clear
by distinctness, opposite-arc order, and (for $\lambda=1$)
square exclusion. On a compact positive-size band the ray
parameter is bounded by the curve diameter divided by $|Q-A|$.

## 2. Exact root profiles, either pitch

With signed radius u the incoming arm is negative and outgoing
positive:

$$g(u)=|u|\exp(i(\pi 1_{u<0}-\mathrm{pitch}\,K\log|u|)),
\qquad K=2\pi/\log 2.$$

The complete interval triangle enumeration and its tail
exclusions are inherited from test_spiral_degrees. The signed
physical-side index uses increasing geometric (a,b,c) and
rows $(\Re F,\Im F,s-d)$ with $F=C-A-i(B-A)$.
Replacing the third row by $s^2-d^2$ preserves orientation.
At nonzero u,

$$g'(u)=\mathrm{arm}\,(1-i\,\mathrm{pitch}\,K)e^{i\theta(u)}.$$

Put $f_a=(i-1)A'$, $f_b=-iB'$, $f_c=C'$. The determinant
with the squared-size row, divided by two, is

$$
-\langle B-A,A'\rangle\det(f_b,f_c)
-\langle B-A,B'\rangle\det(f_a,f_c).
$$

Direct outward interval signs give the following over all
gap ends in the fixed n vector:

| pitch | inside q=(0,1,0) roots | physical charge | outside q=(-1,1,0) roots | physical charge |
|---|---:|---:|---:|---:|
| -1 | 13 (11 middle B, 2 middle A) | -1 | 9 (all middle B) | +1 |
| +1 | 1 (middle B) | -1 | 3 (all middle B) | +1 |

Other interior and exterior q classes in this n vector
have net charge zero in these models. The negative-pitch
j=0 middle-interval index convention has the opposite sign
to the physical Jacobian, whereas the j=1 outside-interval
signs agree. The selected j=0 two-root class has charge zero.
All positive-pitch retained roots have j=1. Thus the common
four-contact residual with actual increasing marker parameter
last and H last has signed charges +1 inside and -1 beyond Q.
These are exact-model local charges, not universal signed
counts for arbitrary Jordan curves.

## 3. The true observer at every beyond-Q mark

At a beyond-Q mark Y, the geometric residue of the angle
from B-Y to C-Y is $-\alpha$, where $0<\alpha<\pi/2$.
We prove for every such marked root of the selected profile

$$0<\Theta_Y(C)-\Theta_Y(B)<7\pi/2.$$

The true lift difference is congruent to $-\alpha$, so
necessarily it is $2\pi-\alpha>3\pi/2$. In particular the
positive opposite arc B-to-C closed by its return chord has
winding one about Y.

Here is the argument-lift calibration. In the exact local
interior strip, the untwisted phase is between 0 and $\pi$.
Let Y have radius R and polar lift $\theta_Y$. For a target
P of larger radius use its polar lift as reference, adding
$\arg(1-Y/P)$ in $(-\pi/2,\pi/2)$. For a target of smaller
radius use $\theta_Y+\pi$ if Y is outgoing, or
$\theta_Y-\pi$ if Y is incoming, adding
$\arg(1-P/Y)$ in the same interval.

These lifts agree across radius R: the angular difference
$\beta$ from Y at equal radius belongs to $(0,\pi)$ for an
outgoing observer and $(-\pi,0)$ for an incoming observer,
and the identity for $e^{i\beta}-1$ gives the same limit
from the two sides. The observer is removed. The formulas
therefore define a single continuous lift on the local
punctured strip, and interior connecting paths in that strip
calibrate it to the global closed-Jordan-domain argument lift
up to one constant. The two endpoint corrections differ by
strictly less than $\pi$.

**Negative pitch.** At all nine exterior roots C is incoming
at unit radius and the exact intervals give

$$|Q|^2>\max(|B|^2,2/5),\qquad Q\cdot(Q-A)>0.$$

The radius increases along the ray beyond Q. Thus
$|Y|>|Q|>|B|$. Since Y is on the small local C-to-B arc,
it is incoming (if B is outgoing, an outgoing Y on that arc
would have radius smaller than B) and $R<1$. The reference
values for C and B are respectively $\pi$ and
$\theta_Y-\pi=K\log R$. Their difference belongs to
$(\pi,5\pi/2)$ because $R^2>2/5>2^{-3/2}$.
Adding the correction difference proves the desired bound.

**Positive pitch.** At all three exterior roots B is outgoing
at radius one. The beyond ray either has increasing radius
from Q with $|Q|>1/4$, or its full line has distance more
than 1/4 from the origin (the interval test compares
$16\det(Q,Q-A)^2$ with $|Q-A|^2$). Consequently the radius
parameter $t=-2\log_2 r$ of every local beyond mark lies
in [0,4].

Subdivide that compact interval on both arms, evaluating
$Y=\mathrm{arm}\,2^{-t/2}e^{i\pi t}$. Discard a cell
if its signed radius cannot belong to the arc C-to-B, if
$\det(Y-Q,Q-A)$ excludes zero, or if
$(Y-Q)\cdot(Q-A)\le 0$ throughout. Accept only outgoing cells
of radius strictly between .82 and .84; subdivide the rest.
The outward checks terminate and enclose every local beyond
mark in this radius range. They establish neither uniqueness
nor transversality. Existence and signed count follow from 1.

Hence Y is outgoing with $R\in(.82,.84)$, and B has reference
zero. C is either incoming at radius above .84, with
reference $\pi-K\log|C|$, or outgoing below .82, with
reference $\theta_Y+\pi=\pi-K\log R$. Either reference
difference belongs to $(\pi,5\pi/2)$. The same strict
correction bound proves winding one.

## 4. Transfer and forced collapse

For sufficiently close parametrized finite-chart
approximations, use the fixed positive physical-side
root isolators of the finite-all-gap argument. Compact
separation makes every approximate base root in these
isolators limit to an exact root. Every beyond mark lies on
the same short local C-to-B arc; at a fixed positive side
its parameters stay compact and its limits are exact-model
ray hits. A limit cannot be B, C, A, or Q because those
exact root neighborhoods have strict positive geometric
separation from the corresponding forbidden hits.

The wider true-observer label transfers by auxiliary Jordan
loops, not by convergence of three vertices alone. Choose
a fixed clipping-circle radius r outside every normalized
base and marker point but inside the isolated local-chart
radius. Clip the approximating local arc at its first
radius-r hits outward from the core on each arm. The exact
arm radii are strictly monotone, so uniform parametrized
convergence implies convergence of both clipping parameters.
The clipped arc stays strictly inside the circle except at
its endpoints. Join the endpoints by the circle arc making
the auxiliary Jordan loop positive in the same direction
as the original local arc; this choice is stable by winding
at an interior test point. The auxiliary loops and their
parameters converge uniformly to the exact auxiliary loop.

For each approximant the auxiliary and original Jordan
domains have the same true argument increment at Y between
B and C: the compact subarc from C through Y to B is shared,
strictly inside the clipping circle, and extends slightly
farther at both ends as a shared arc. All other parts of
the two boundaries are separated from this compact subarc.
The two interiors lie on the same side by positive
orientation. A collar of the original boundary, obtained
from a Schoenflies homeomorphism, thus provides a path from
B to C lying just interior along that shared subarc, in both
domains, and missing Y. Both true argument lifts have
the same increment on this path. No uniform collar width
is required.

Now compute the winding at Y using the complementary
B-to-C arc of the auxiliary loop closed by CB. This curve
misses Y, and converges uniformly to its exact counterpart
with Y also converging. The winding integer is therefore
stable. This proves the claimed finite-chart degree-label
transfer under the same chart isolation needed to fix the
short C-to-B arc. As usual isolate the entire compact marked
zero set and its clopen labels, not separate simple roots.

The winding label remains constant along an actual positive-size
continuation, since Y cannot collide with the vertices or
the return chord while $\mu>1$, and square exclusion
prevents $\mu=1$. The true turn therefore stays greater
than 270 degrees.

**Distinct-point collapse exclusion (no chart assumptions).**
Suppose along a sequence $s\to0$ the three true vertices
(and Q) tend to Z, but $Y\to Y_0\ne Z$. Fix a homeomorphism
of the closed unit disk onto the closed Jordan domain.
The inverse images of B and C tend to the same boundary
point. The straight segment joining these inverse images
lies uniformly in a shrinking ball around that point.
Its image thus tends uniformly to Z, is interior except
at its endpoints, and misses Y for all sufficiently late
members of the sequence. All vectors from Y to this path
tend uniformly to the nonzero vector $Z-Y_0$. They admit
one small-sector argument branch with endpoint difference
tending to zero. This equals the true argument difference:
a closed Jordan disk minus a boundary observer has one
continuous lift up to a constant. Contradiction to the
turn greater than 270 degrees.

Hence every shrinking sequence of the marked family collapses
Y with its base. No bound on $\mu$, or $|Y-B|/s$, is asserted.
In particular Y avoids supporting marks (which constrain the
true lift to a half-plane), and a fixed exterior tangent
disk at Y excludes sufficiently small side: the same tiny
interior-path argument now near Y gives a single sector
branch of width near $\pi$, smaller than $3\pi/2$.

## 5. Size-ordered intersections: a sufficient conditional statement

For interior X on AQ, $|X-B|=|X-C|<s_I$ and
$|A-X|<\sqrt2s_I$. For exterior Y beyond Q the corresponding
inequalities are strict in the other direction. Thus equality
of any marker/acute pair or A/marker pair between I and E
forces $s_I>s_E$. The same implication holds when an I acute
side is matched to an E marker/acute pair or vice versa, or
when an A/marker pair is matched to the other diagonal BC.

For the negative-pitch majority-B start, use M=X or Y and
the local signed-radius ordered pairs CM,MB,MA,CB,BA. The
extra exact intervals establish two opposite attachment
orders.

- I CM starts earlier than E MB: every majority I mark
  is incoming with radius above .7 under the normalization
  C=-1. For incoming B this follows from its radius and
  arc order; the late outgoing-B root has $|A|>.7$ and
  $A\cdot(Q-A)>0$, so the segment mark has radius above B
  and is incoming. The I CM unit position is below -10/3.
  Every incoming E B satisfies $|B|<.6|Q|<.6|Y|$, making
  E MB unit position greater than -5/2; outgoing B gives
  a position between -1 and 0.
- E CM starts earlier than I BA: the negative-pitch
  subdivision additionally excludes Y radii at most .8,
  by testing incoming cells with $t\in[.64,1.33]$ using
  the same interval cross/dot exclusions. Thus E CM unit
  position is below -5, whereas every majority I BA is
  above -5.

**Conditional:** if both actual continuations return in
B mode with distinct remote feet w,v outside the starting
cell, and the projections can be attached to the initial
boundary in these strict orders without hitting the
opposite family, the order comparisons imply one strict
alternation (CM vs MB, or BA vs CM). If a remote closure
cannot be made disjoint from the opposite union, arbitrarily
small closure intersections force the opposite side to
zero as well, since the relevant pair lengths control
side from below. Otherwise attach late closures by
compactness, first fixing a closure avoiding the entire
opposite union and then closing the other late enough to
avoid the fixed compact set. Alternation forces an actual
projected intersection and hence $s_I>s_E$. This is a
size-ordered intersection or common-limit alternative.
Initial attachment robustness must be justified in the
specific cap/chart application, e.g. by compact separation
of exact scaling rays over a positive comparison band and
deletion of below-starting-side configurations inside the
initial cell. It does not follow from the two slopes alone.

One cannot infer an intersection in the synchronized product
from alternation of the full projections. Abstractly consider
two half-strip polygonal arcs from (0,0) via (1,1/2) to (2,0)
and from (1,0) via (2,1/2) to (3,0). They alternate and have
sole crossing (3/2,1/4). Give each initial side 1 and terminal
side 1/2, side 4 at the cut x=6/5, and sides respectively
4 and 2 at the crossing; use positive continuous piecewise
linear size profiles staying at least 1 before the cut.
A common size capped at 3 permits the synchronized
continuum construction, but not a projected equality in
that product. The capped crossing values are 3 and 2.
This is an abstract topology countermodel, not a realization
by Jordan triangle families.

The integer marker and tiny-path collapse argument are paper
geometry. Exact outward BigInt tests of both pitches were
run successfully. The companion Python transcription was subsequently executed
successfully with the exact dependency versions. The unrestricted
conjecture is open.
