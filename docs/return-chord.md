# Later chord observers and a local common-end obstruction

December 30, 2026

**Conditional paper argument.** Keep the hypotheses of
[the return iteration](return-iteration.md), including the original
carrier without upper escape, the 216° starting model and prescribed
degree transport. Let $Z$ be the shared limit and keep $c_e-1\le z$.

## 1. A second connected lift

On a compact connected lift from [§7](return-iteration.md#7-a-later-point-of-the-chord-must-sweep-the-outgoing-arm)
the parameter order is $C<A<B<Y$, with $Y\in(C,A)$ in space.
The reading of $A$ minus $C$ is 405° at $B$ and 180° at $Y$.
Use the scalar connected lift on the variable parameter interval
from $B$ to $Y$, linearly parameterized by $[0,1]$.
There is a compact connected lift over the whole base with
$B<W<Y$ and $\Theta_W(A)-\Theta_W(C)=360$.
Thus $W$ lies on the line $CA$ outside the segment.

Clip through a low member to the first-hit radius box about $Z$,
with radius less than half the top side. A compact component meets
the box boundary by clopen separation. Only the first or last mark
can exit. Strict convexity excludes the last mark $Y$, so $C$ is
the incoming first hit. If $W$ lay beyond $C$, then $C$ would be
a strict convex combination of $A,W$ in the disk, impossible.
The coefficient in $W=C+\lambda(A-C)$ is continuous and cannot
cross 0 or 1. Hence $\lambda>1$ throughout the clipped component.

At the $C$ exit the intervening arc stays in the disk. Readings
at $C$ toward $A,W,Y$ are equal since they are on the same ray.
Equality persists by connectedness and fixed residues. The
three-mark identities in orders $C,A,W$ and $C,A,Y$ give
$$
\Theta_A(C)=\Theta_A(Y),\quad
\Theta_A(W)=\Theta_A(C)+180,\quad
\Theta_A(B)-\Theta_A(W)=90.
$$
The parameter order is $C<A<B<W<Y$; the spatial line order
is $C,Y,A,W$. The outgoing sweep proof still applies.

## 2. Two more forced ray contacts

At observer $W$, the avoiding arc from $C$ to $A$ has argument
increment 360°. Lift the intermediate 180° level to obtain
$C<D<A$ in parameter, on the opposite ray from $W$.
Its spatial order is $C,Y,A,W,D$.
At observer $A$, the arc $W\to Y$ has increment -180°.
Lift its intermediate level $\Theta_A(C)+90$ to produce an
actual $F$ with $W<F<Y$ on the ray opposite $B$.
Both scalar lifts preserve connectedness and can be applied
in succession. In particular $A$ lies in the interiors of two
perpendicular genuine chords $WY$ and $BF$.

The radii $AB,AC$ are equal by the original right-isosceles
condition. If additionally $AW=AB=AF$, then the four distinct
boundary marks $B,C,F,W$ form a square centered at $A$,
of positive side. Neither extra equality is proved.

## 3. Protection of the swept observer

At $Y$, normalize $A=0,B=1,C=i,Y=ti$, $0<t<1$.
Relative to the direction of $C$, the lift of $A$ is 180°,
whereas that of $B$ has residue $-90-\arctan(t)$ (degrees),
strictly between -135° and -90°. Every sheet has range
at least 225° together with the first two readings.
At a fixed exterior tangent-disk mark $Y$, sufficiently small
lifted configurations are therefore impossible: all marks would
tend to $Y$, and the connected punctured local arc avoiding
the tangent disk has angular width tending to 180°.
This protects a fixed outgoing observer but does not yet
provide a replacement preserving it.

## 4. Local common-end model

An explicit outward interval experiment gives a much stronger local
obstruction. Define two infinite logarithmic arms by
$$
L_j(r)=r\exp(i(-30\log r+j\phi)),\qquad
\phi=3609/2000,\quad r>0,\quad j=0,1.
$$
For a Jordan curve truncate at radius 3 and join the large ends
by the circular arc from phase $\phi$ to $2\pi$, and the small
ends at 0. The radial-phase sector $(0,\phi)$ is exterior,
and $(\phi,2\pi)$ interior. Every direction is limiting at 0.

Normalize $C=1$ on arm 0, set $A=L_1(e^t)$,
$B=(1+i)A-i$ and $Q=B+1-A$. The
[interval root and label check](../research/2026-12-30-common-end-labels.py)
gives these strict brackets:

| Family | Interval for $t$ | Arm of $B$ | Phase residual multiple of $2\pi$ | $Q$ phase |
|---|---|---:|---:|---|
| $I$ | [-.1447537,-.1447535] | 0 | 0 | (3.44518,3.44542), inside |
| $E$ | [-.4118346,-.4118344] | 1 | -2 | (.76721,.76742), outside |
| $R$ | [-.1593652,-.1593650] | 1 | -3 | (4.44173,4.44218), inside |

The residual is $\arg B+30\log|B|-j\phi$ minus the indicated
multiple of $2\pi$. Opposite strict endpoint signs give each
root. The radius orders are $B>C>A$ by radius for $I$,
$C>B>A$ for $E$, and $C>A>B$ for $R$, so the local parameter
orders are $B<C<A$, $C<A<B$, and $C<B<A$ respectively.
The checked lift vectors are exactly the earlier $I,E,R$ vectors:

| Family | $N$ | $H$ |
|---|---|---|
| $I$ | (-90,-45,-45) | (315,90,270) |
| $E$ | (270,-405,-45) | exterior |
| $R$ | (270,-45,-45) | (-45,-270,-90) |

For observer $P$ on arm $j_P$, the argument at a mark $U$ of
smaller radius is
$$
-30\log|P|+j_P\phi+\pi+\arg(1-U/P).
$$
For a mark $U$ of greater radius on arm $j$ it is
$$
-30\log|U|+j\phi+\arg(1-P/U)+(1-j)2\pi.
$$
These match across equal radius on the other arm, across the
outer cap and at the zero end. For an interior prediction of
greater radius use its radial phase in $(\phi,2\pi)$ in place
of the arm phase and correction. The angular enclosures are within
.05° of the specified readings, and the exact geometric residues
force those readings.

For the probe take $U(x)=1+x(A-1)$. The same residual on arm 1
has roots with $x$ in (.14514,.14516) and (1.18501,1.18504),
both for multiple -1. They give $Y,W$ respectively, with
$|A|<|B|<|W|<|Y|<1=|C|$. Their lift readings are 180° and
360°, respectively. For the carrier the interior diagonal
mark $X$ follows from its angular levels as in the earlier
carrier construction. Multiplying by $\rho^{1-30i}$,
$0<\rho\le1$, gives three continuous homothetic local families
with the same limit, preserving all listed labels and the two
later probe marks. The probe has incoming $C$ at the first
hit of its radius and outgoing $W,Y$. These configurations
have strictly positive size for each $\rho>0$.

A [smaller independent interval example](../tests/test_return_chord.py)
checks an upper probe at pitch -15 and phase 1.44 as well.

## 5. Square exclusion on the two infinite arms (interval computation)

We also tested square exclusion on the **entire infinite arms**,
not merely on the small portion containing the named triangles.
A square containing 0 would require two perpendicular equal-radius
marks; the fixed phase separation is neither $\pi/2$ nor
$3\pi/2$. Every other square admits a labeling satisfying
$C-A=i(B-A)$ and $Q=B+C-A$. Spiral scaling normalizes its nonzero
$C$ to radius 1 on arm $j_c$, with $A=L_{j_a}(e^t)$ and
$B=(1+i)A-iC$. It suffices to consider the four arm choices
and all real $t$.

* For $t\le-10$, the ratio $B/C$ is within $\sqrt2 e^{-10}$
  of $-i$. For $t\ge10$, $B/A$ is within $e^{-10}$ of
  $1+i$. The radial phase perturbation is bounded by
  $-31\log(1-\sqrt2 e^{-10})<.003$ using
  $|\log(1+u)|\le-\log(1-|u|)$ for $|u|<1$.
  The center phases $-\pi/2$ and $\pi/4+15\log2$ are each
  over .23 radians from all possible phase differences
  $0,\pm\phi$ modulo $2\pi$. Thus neither tail can give
  $B$ on an arm.
* For same-arm $|t|\le .0001$, the derivative of a continuous
  radial-phase lift of $B$ is enclosed strictly between 0
  and 10000. The shift from $t=0$ is nonzero for $t\ne0$
  and at most one radian, less than the smaller phase separation.
  At $t=0$ the configuration has collapsed.
* On the remaining compact bands the checker subdivides rational
  parameter intervals and encloses the radial phases of both
  $B,Q$. A cell is discarded only when one of those marks has
  neither phase 0 nor phase $\phi$ modulo $2\pi$ available.
  Candidate integers are checked using exact rational conversions
  of the interval endpoints, not rounded floating-point floors.
  Cells containing possible zero marks or a branch cut are
  conservatively retained for further subdivision.

The [outward interval exclusion script](../research/2026-12-30-common-end-exclusion.py)
reported 17,074, 31,343, 17,527 and 31,870 visited cells in the
four arm choices (97,814 in total), **zero unresolved cells**.
The finite interval calculation relies on mpmath.iv enclosures;
the branch/tail reductions are paper arguments. It has not
been ported to the integer interval library or formalized in Lean.

This is an obstruction to a purely local proof even with local
square exclusion. It is not a square-free closed Jordan curve:
the closing cap is outside the exclusion certificate. Nor do the
homothetic families have the original starting attachments or
original joint signed degree from $P$. Therefore there is no
contradiction to the conditional global result or the conjecture.

## Verification, review and next step

[Lean](../SquarePeg/ReturnChord.lean) encodes first-exit exclusion,
the angular width inequality given the residue bound, and the
calibrated angle identities. Lifts and curve geometry are paper
arguments. The spiral checks are computational. The lead derived
the double lift; Euclid independently checked it, derived the
extra ray marks and protected observer; Erdős checked the clipping
and constructed the local obstruction; Gauss independently checked
the width and explored a four-fiber projection cycle at one
outgoing observer. The latter switches which parameter gap is
being reduced; no monotonic descent is established through folds.
The ten roles were combined into four assignments. A complete
reconstruction of the original signed degree did not run.

The next target is to exploit the original global $I,E,R$ connections
and their alternating attachments. Find a square-preserving
replacement at the protected observer, or force both radial
equalities on the same connected family. Local labels, local square
exclusion and a shared return are insufficient. Original carrier
upper escape, unrestricted starting conditions, and Lean
identification of the joint geometric degree remain open.

The [following global comparison](return-order.md) proves that the original carrier has C strictly outgoing at this return; the named incoming-C spiral carrier cannot realize that continuation.
