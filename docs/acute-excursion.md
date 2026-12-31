# Two acute tests and an intervening right angle

**Status.** Paper implication of the all-orders
[odd nearest interval](medial-branch.md) under exclusion of
every inscribed square. Lean verifies the formulas, the
nearest inequalities and the passage from weighted scalar
index to true contacts with a common vertex. The odd planar
degree, the moving comparison and the identification of the
weights with that index are on paper.

Use positive orientation, interior $\Omega$, signed distance
$\sigma$ positive inside, and $k=(1+i)/2$. For a boundary point
$B$ write $k_B(X)=B+k(X-B)$ and $i_B(X)=B+i(X-B)$. Work with
the three readings at a variable plane point $A$,
$$
 U=\sigma(A),\qquad
 V=\sigma(D),\quad D=B+(1-i)(A-B),\qquad
 W=\sigma(C),\quad C=B-i(A-B).
$$
They are the tests for $A$ against $\Gamma,k_B\Gamma,i_B\Gamma$
respectively. The physical square is $A,B,C,D$ in positive
geometric order. A contact of $U,V$ gives a true triangle
with acute pair $B,D$. Its color is the sign of $W$.
The only common zero of the three readings is $A=B$ by
square exclusion.

Let $Z$ be the terminal point of the all-orders branch.
At every sufficiently late ordinary center $O$ with short
interval $J$ and nearest pins $B_0,B_1$ the following holds.

* If $\Omega\cap k_Z\Omega$ is nonempty, **one and the same
  pin** $B$ has true acute contacts of both colors, joined
  along $\Gamma$ by a whole open interval with $V<0$.
  At an intermediate point $W=0$ gives a right-at-$B$
  triangle with $D$ strictly exterior. There is also an
  excursion on $i_B\Gamma$ between two different contact
  types. The overlap at $Z$ can be remote and can have
  arbitrary angular turn relative to the nearest switches.
* If the two open sets are disjoint, the two pin faces in
  the comparison below have opposite odd colors, one at
  each pin. This includes possible boundary tangencies and
  coincident arcs. It does not assert uniqueness of their
  unweighted colors.

## 1. A count on the whole pinned interval

The $B$ interval degree at each of $-45^\circ,135^\circ$
is odd. Here $X=\sqrt2 b-a-c$, $Y=c-a-\sqrt2 d$ in the
[ray notation](inflated-radii.md#4-what-remains-at-positive-cost).
The two phases give $X+Y=0$ with opposite strict signs of $X$.
This is the equation $b=\sqrt2 a+d$. Set $t=d/b$, so $0<t<1$.
In the frame with $O=0$ and $B=b$ real positive,
$$
   D=itb,\qquad A=(1-t)(1-i)b/2,\qquad C=(1+t)(1+i)b/2.
$$
The actual additional mark on the $C$ ray is strictly between
$O$ and the prediction for $-45^\circ$, and strictly beyond
it for $135^\circ$. Delete this mark over its **entire**
parameter circle. The mod-two count on the segment is one
exactly for $W<0$, and on the continuing ray exactly for
$W>0$, by Jordan separation. A compact tangency or shared
segment is handled by scalar degree with clear endpoints.
This deletion requires the unfiltered count from the start.

Equivalently, set
$$
        m_B(t)=k_B\big(B+(1-it)(O-B)\big).
$$
On $J\times[0,1]$ the two rows $U,V$ at $A=m_B(t)$ have odd
degree on each color. To justify the eliminations for continuous
data, near the prescribed directed phase replace the phase
error by $X+Y$ with its strict $X$ sign retained. Its angular
factor at the target is nonzero. The remaining three equations
other than the extra $C$ angle do not involve that mark.
Introduce $t$ with $d=tb$. Radial and angular coordinates for
$A,D$ now give the two plane incidences
$D=O+it(B-O)$ and $A=m_B(t)$. All radial factors are
positive. Replacing the latter incidence by
$A=k_B(D)$ gives an equivalent triangular system. Eliminate
the two boundary parameters in positive Schoenflies collars,
obtaining the two side readings. Explicitly, in a chart at an
incidence, take the difference of the two chart coordinates
in place of the plane difference. The change has local degree
one modulo two in the first point. Solve the boundary
parameter by its tangential coordinate. The collar coordinate
has the sign of signed distance up to convention and can be
interpolated to it. These computations hold on compact
isolators by excision, or by perturbing the independent
rows first and adding the scalar degrees on their fibers.

At $t=0$ one has $D=O$, and at $t=1$ one has $A=O$. At either
nearest pin $B$ the **whole** straight segment $m_B$ lies
in $\Omega$ since
$$
   |m_B(t)-O|=(1-t)|B-O|/\sqrt2,\qquad
   |D-O|=t|B-O|.
$$
In particular the four edges are free of simultaneous hits.
The formulas and nearest bounds are checked in
[AcutePin](../SquarePeg/AcutePin.lean).

## 2. Two comparisons with the same ends

In both cases we construct a continuous comparison path $p_B$
from $k_B(O)$ to $O$ as $B$ runs over $J$. It avoids simultaneous
$U=V=0$ and has the same argument change about $B$ as $m_B$,
namely $-\pi/4$. We can therefore interpolate to $m_B$ through
paths with those fixed endpoints missing $B$. Choose angle
lifts on the parameter rectangle agreeing at the initial edge,
and interpolate angles and log radii. Equality of angle changes
at both ends matters.

The following turn correction will be used at $Z$. The compact
set $Q_Z=\Gamma\cap k_Z\Gamma$ is a proper closed subset of
$\Gamma$, by the factor $1/\sqrt2$ in diameter. Its complement
is path connected, as is clear in a Schoenflies chart by using
a missing open arc to join the inside to the outside. From any
fixed point off $Q_Z$ connect to a large circle enclosing both
copies, missing $Q_Z$ along the connector. An excursion along
the connector, around the circle any integer number of times
and back along the reverse connector avoids $Q_Z$. The same
excursion misses $\Gamma\cap k_B\Gamma$ for all $B$ sufficiently
near $Z$ by compactness. This includes avoidance of $B$.
The excursion can cross either boundary separately.

**Overlap.** Fix $J_*\in\Omega\cap k_Z\Omega$. This point belongs
to $\Omega\cap k_B\Omega$ over the whole late bracket. Take the
broken path from $k_B(O)$ to $J_*$ in $k_B\Omega$ and then
to $O$ in $\Omega$, continuously using disk charts. Its
argument change differs from the desired one by $2\pi n$
with $n$ constant on the interval. Insert the preceding
excursion at $J_*$ with $-n$ turns. The charts, switch and
connector may be chosen before taking a sufficiently late
center. Only the integer multiplicity can depend on $O$.

**Disjoint interiors.** Fix $T\in\Omega$. Then $T$ is strictly
outside $k_Z\overline\Omega$ and $k_Z(T)$ strictly outside
$\overline\Omega$, since both open disks are dense in their
closures. Take a path from $k_Z(T)$ to $T$ avoiding $Q_Z$ and
correct its argument change to $-\pi/4$ as above. At $Z$ it
misses the entire closed quadrant $U,V\ge0$, since the
intersection of the closed disks is $Q_Z$. This persists
for $B$ near $Z$, including a short initial segment from
$k_B(T)$ to $k_Z(T)$. This middle path has argument change
$-\pi/4$ about $B$ by continuity and the known directions
of its endpoints. Prepend the $k_B$-image of an interior
path from $O$ to $T$ and append its untransformed reverse.
Their argument changes cancel. This gives $p_B$ without
any angular regularity of the limiting arms.

## 3. Keeping the two colors separate

On the compact three-parameter solid of the interpolation test
$U=V=0$ separately on $W<0$ and $W>0$. There is no lost
color at $W=0$ by square exclusion and avoidance of $B$.
The sum of the six face degrees is zero modulo two, by a
transverse approximation within an isolating neighborhood
and counting the boundary of the resulting one-manifold.
Edges of the solid are clear. For each color the straight
face contributes one, the comparison face and the two
$t$-end faces zero. Hence the degrees on the two pin faces
sum to one **for each color**.

On a pin face the uncolored degree is the winding of $(U,V)$
along $p_B$ followed by the reverse straight segment, taken
modulo two. In the overlap case the broken path before insertion
and the reverse straight path are in $\{U>0\}\cup\{V>0\}$.
The connector cancels with its reverse and the large circle
is in the negative quadrant. The uncolored degree is zero.
Consequently one pin face has odd degree for **both** colors.

In the disjoint case the initial piece of $p_B$ stays in
$V>0$ and ends at $U<0,V>0$. Its middle part reaches
$U>0,V<0$ avoiding the closed positive quadrant. Its final
part and the reverse straight path stay in $U>0$, returning
to the positive quadrant. Consecutive argument branches
$(0,\pi),(\pi/2,2\pi),(3\pi/2,5\pi/2)$ give one turn.
Each pin therefore has odd uncolored degree, and exactly
one color is odd there, with the assignment reversed at
the other pin. In particular both configurations are
genuine, although their anchors differ.

## 4. One weighted interval

Use the overlap case and the pin with both colors odd.
Let $L$ be the broken path **without** the added excursion
followed by the reverse straight segment at that pin. It
lies in $\Omega\cup k_B\Omega$. On
$E=\{U\le0,V\le0\}$ define
$$
                  w(A)=\operatorname{ind}_L(A)-n\pmod 2.
$$
It is locally constant on $E$ and zero near $B$ there,
since the index of $L$ at $B$ is $n$. At any simultaneous
$U=V=0$ contact it is precisely the winding of the actual
corrected boundary loop. This formula on the whole of $E$
is important because the connector itself can meet $E$.
For odd $n$ the weight may extend to infinity.

By composition of planar degree, the pin-face count on the
exterior color is the mod-two count along $U=0$ of $V=0$
with weight $w[W<0]$. Indeed the point map of the pin
homotopy has degree given by its boundary winding. The
compact set of simultaneous hits away from that boundary
can be isolated according to this integer and the sign
of $W$. On each part eliminate $U$ by a boundary chart
of $\Gamma$. No finite crossing assumption is used.
The excluded point $B$ has a neighborhood of zero weight.

Cut the parameter circle at $B$. Along the resulting
interval put $f=V$, $g=W$, evaluating both at the actual
$A=\gamma(s)$. Use the integer representatives zero and
one of the weights. On $f=0$ the function $j=w[g<0]$
is continuous by square exclusion and its vanishing near
the cut ends. The scalar index of this selection is odd
by the preceding paragraph. To see the exact convention,
partition the zero set by its bit and surround its compact
bit-one part by finitely many closed intervals with ends
off the zeros and containing no bit-zero roots. Sum the
endpoint changes of the negative-side indicator on them,
up to an overall sign. This computes the scalar degree
also for tangencies and zero intervals.

Use two integer readings $P_-,P_+$ continuous respectively
on $f\le0,f\ge0$, with jump $P_--P_+=j$ on the zeros.
These exist on an interval by [jump extension](../SquarePeg/JumpExtension.lean).
Equivalently take cumulative scalar index, using the two
possible endpoint conventions at a zero. Differences on
each isolating interval agree with those of readings
$(1,0)$ there, since the difference of two pairs with
identical jumps glues to a continuous integer. Elsewhere
the jump is zero. Thus the endpoint difference of $P_+$
on the whole cut interval is nonzero.

Among $f\ge0$ take the first point with a different
$P_+$ from the start, then the last preceding point
with the original reading. These exist by compactness.
Between them $f<0$, and both ends have $f=0$ by continuity.
Hence $P_-$ and $w$ are constant from one end to the other.
The endpoint jumps differ. Consequently $w=1$ and the
two $g$ signs are opposite. These ends are away from $B$.
At an intermediate parameter $g=0$ while $f<0$.
[WeightedExcursion](../SquarePeg/WeightedExcursion.lean)
verifies this selection from the stated scalar data and
[AcutePin.three](../SquarePeg/AcutePin.lean) supplies the
corresponding physical tests. The two end diagonals must
actually differ, since $D=B+(1-i)(A-B)$ determines $A$.

## 5. The other Jordan copy

On $U=0$ the same weighted endpoint calculation counts
the hits $W=0$ on $V<0$ with weight one, modulo two.
Here are details in the presence of infinitely many
returns. Only finitely many whole $V<0$ excursions with
weight one meet $W=0$. Indeed these contacts are a
compact set away from $V=0$ by square exclusion and the
weight near $B$, and the excursions are its open cover.
On each such excursion the crossing degree of $W$ is the
difference modulo two of the endpoint colors.

The parity of unlike ends is the weighted degree in §4.
For a direct check, extend the endpoint bit $j$ from
$V=0$ by affine interpolation along its gaps. There are
only finitely many gaps with differing bits by uniform
continuity. The changes across the half level on $V<0$
compute the weighted degree. Indeed take the negative
indicator times the bit, using the rounded interpolation.
Changes at $V=0$ are the weighted scalar degree by the
finite isolators above, changes away from zero occur
only at these half levels, and the total change is zero
modulo two. Thus the count on $W=0$ is odd.

At the selected hits one can interchange the roles of
$U=0$ and $W=0$ by symmetry of the planar intersection
degree modulo two. Use the two-parameter difference of
the two Jordan curves in an isolator of the compact
intersection and eliminate either parameter in a collar.
Along $W=0$ take
$$
              f=\max(U,V),\qquad g=V-U.
$$
At $f=0$, $g<0$ exactly selects $U=0,V<0$, where $f$
equals $U$ locally. Thus the weighted scalar count on
this new copy is again odd. The same gap argument gives
a whole $W=0$ interval with both $U,V$ strictly negative
inside. One end has $U=0,V<0$, the other $V=0,U<0$.
Some interior point satisfies $U=V<0$. See
[AcutePin.linked_arc](../SquarePeg/AcutePin.lean).
In physical coordinates $C$ is actual along this interval,
$A=i_B(C)$ and $D=B+(1+i)(C-B)$. In particular the two
types of triangles involve the **same** fixed $B$.
Direct intersection of the two chosen excursions has not
been assumed.

## 6. Keeping a family of actual centers

There is a more local comparison if a center $T\in\Omega$
has no $B$ in the closed interval of $O$ at any phase from
$-45^\circ$ to $135^\circ$. Equivalently for each such $B$,
if $a_0,d_0$ are the first radial exits from $T$ at angles
$-45^\circ,90^\circ$ relative to $TB$, then
$\sqrt2 a_0+d_0>|B-T|$. Indeed this phase range is exactly
$X+Y\ge0$, and a $C$ mark always exists on its ray.
In particular a sufficient condition at all late brackets
is $|T-Z|<(1+\sqrt2)\operatorname{dist}(T,\Gamma)$.

Use any compact interior path from $T$ to $O$ as the
center coordinate in the actual strips $m_B$. The initial
face has no hits, and at each pin the path along the
initial $t$ edge switches from $k_B\Omega$ to $\Omega$
at any $t$ strictly between
$$
 \max(0,1-\sqrt2 a_0/|T-B|),\qquad \min(1,d_0/|T-B|).
$$
This follows from the explicit frame in §1. The final
edge is entirely in $\Omega$ and the remaining edges
lie in those same open sets. The boundary winding on the
double exterior now vanishes at infinity and near $B$
because the strip avoids $B$. The face calculation and
§§4–5 apply at one pin. Every physical point of either
weighted excursion is attained in the strip by nonzero
winding. For example every $A$ of the first excursion
has the form $m_B(t)$ at some center on the path. This
does not require $D$ to be actual in its open interior.

## 7. A finite test of the limitation

[Exact polygon tests](../tests/test_acute_excursion.py)
use pins $(0,0),(100,100)$, initial center $(-1000,0)$ and
final center $(100,0)$. The polygon is simple and the path
is interior. The initial radius exceeds $500$ and the
final nearest set consists of precisely the two pins, of
radius $100$. Both pins are clear at both ends. The
weighted numbers of acute contacts, in interior then
exterior order, are $(4,2)$ at the first pin and $(3,1)$
at the second. Neither pin belongs to a square. Thus the
odd color counts at one anchor really can coexist without
the desired diagonal.

The entire short arc in the test stays within $1200$
of the initial center and $185$ of the final center, by
the vertex checks and convexity of disks. Thus it is clear
at both ends for the indicated sector. This example
does **not** realize the hypothetical square-free branch.
The pin-face parity cannot persist through that whole
arc with square exclusion. Some intermediate $B$ must
give a square in this example by the solid boundary count.

**Research and checks.** Euclid supplied the acute reduction,
the two exterior excursions, the polygon and the disjoint
case. Turn checked the full-circle elimination and the
initial strip test. Cusp checked the broken comparison
and Euclid reviewed the cut conditions. The lead proposed
the large-circle correction, which Euclid developed and
checked, and formalized the scalar and physical steps.
Connector checked and strengthened the linkage. Gauss,
Degree and Erdős independently analyzed the intersection
calculation, including arbitrary turn defects. The remaining
gap is a common second acute vertex or a connected family of
genuine triples carrying a side change away from collapse.
