# Local acute crossings and an earlier center

**Status.** An implication on paper of the all-orders
[odd medial branch](medial-branch.md) under exclusion of
squares in every order. The two colors may be at different pins.
Lean checks the scalar excision, the two secant alternatives,
the center geometry and a connected selection from explicit
clopen degree data. The construction and evaluation of the
degrees, the planar translation test and the crosscut argument
remain on paper.

## 1. Statement

Use a positive Jordan curve $\Gamma$ with interior $\Omega$
and signed distance $\rho$, positive inside. Write $Z=0$ after
translation. Use exactly the [acute test](acute-excursion.md)
$$
 k=(1+i)/2,\quad k_B(X)=B+k(X-B),\quad
 D_B(A)=B+(1-i)(A-B),\quad C_B(A)=B-i(A-B).
$$
Set $U=\rho(A)$, $V_B=\rho(D_B(A))$, $W_B=\rho(C_B(A))$.
At an ordinary center $O$ tending to $Z$ write $I$ for its
shrinking boundary interval and $B_0,B_1$ for its two nearest
contacts. We need odd degree for the $B$ mark on $I$ at
**both** phases $-45^\circ,135^\circ$, without any order
filter. Neither pin can equal $Z$ since the branch end admits
no inward tangent disk.

In every neighborhood of $Z$, for every sufficiently late such
$O$, and for **each** strict sign, one of these pins $B$ admits
a compact subarc of actual $A$ marks with the following properties.

* $A\ne B$, and $A,B,C_B(A),D_B(A)$ are all in the neighborhood.
* $W_B$ has the prescribed strict sign throughout.
* $V_B$ has opposite strict signs at the ends. In particular
  there is a genuine acute triangle with that color and an odd
  scalar crossing degree on this arc.
* For any fixed earlier start $T$ of the branch, taking $O$
  sufficiently late relative to it, a compact connected family
  of matches to **actual earlier centers** projects over the arc.

At a strict new record $r=\rho(O)$ measured from $T$, each
$V_B=0$ contact on the arc has
$$
                   |A-B|>2r.
$$
The same bound holds wherever $V_B\le0$ on this arc. There is
no overlap hypothesis on $\Omega$ and $k\Omega$.

## 2. One limiting comparison for the two pins

Fix $T\in\Omega$ on the earlier medial branch. Use the
subarc of that branch from $O$ back to $T$ for a path $\alpha$,
by linear change of the original arc parameter. These paths
converge uniformly to the path $Z\to T$ interior off its
initial endpoint. No arclength limit or continuous motion of
the nearest pair is needed.

Let $Q=\Gamma\cap k\Gamma$. This is a proper compact subset
of $\Gamma$ by diameter, so choose a path $\beta$ from $kT$
to $T$ missing $Q$. Use the [large circle correction](acute-excursion.md#2-two-comparisons-with-the-same-ends)
to prescribe argument change $-\pi/4$ about $Z$. Prepend the
short segment $k_B(T)\to kT$. For all $B$ near $Z$ the resulting
path $\beta_B$ misses $\Gamma\cap k_B\Gamma$ by compactness,
and its argument change about $B$ remains $-\pi/4$ by continuity.

For either pin let $L_B$ be the concatenation
$$
 k_B\alpha,\quad \beta_B,\quad \alpha^{-1},\quad
 (m_B^O)^{-1},\qquad
 m_B^H(t)=B+k(1-it)(H-B),\quad 0\le t\le1.
$$
Here the path superscript $-1$ means reversal. The first
three pieces are available over the whole interval $I$.
Their total change of argument about $B$ is the same as
on $m_B^O$. They miss $U=V_B=0$. At either pin the straight
segment is interior, hence the loop misses the simultaneous
contacts. At such contacts set $w_B=\operatorname{ind}(L_B,A)$
reduced to $0,1$ modulo two. It is zero near $B$ for each
fixed test. It extends locally constantly everywhere off $L_B$.

For each prescribed color separately the two scalar crossing
degrees of $V_B$ along $\Gamma$, weighted by $w_B$ and the
color indicator, sum to one modulo two. Indeed the
[full-circle deletion](acute-excursion.md#1-a-count-on-the-whole-pinned-interval)
gives the straight face, the common comparison has no hits
and the argument-preserving interpolation loses no color
on its boundary. Apply the face calculation and composition
rule of [the acute comparison](acute-excursion.md#3-keeping-the-two-colors-separate).
Only the winding **at the simultaneous hits** is needed here.
The comparison can cross other parts of the double exterior.

As $O\to Z$, both pin loops converge to the **same** loop
$L_*$ missing $Q\setminus\{Z\}$. Indeed its two side paths are
interior to the respective copies except at $Z$, the middle
path avoids $Q$ and the final side is constant at $Z$.
On each compact part of $Q$ off $Z$ the two windings therefore
agree with the limiting winding on a common neighborhood
eventually, by straight interpolation of the loops. There is
no corresponding uniform assertion at $Z$.

## 3. Cancel only the common remote contribution

Work in a small open boundary interval $G$ at $Z$ so all four
positions are in the prescribed neighborhood for late pins.
It suffices to obtain the asserted sign change on a closed
subinterval in $G$ **entirely** in the open set where $w_B=1$
and the color is prescribed. Shrink $G$ also as required in §5.

Suppose this fails for a sequence of late centers and one
color. On any interval in that open set the corresponding
$V_B$ is weakly one-sided. Require one cut on each punctured
arm of $G$. There are three usable cases.

1. Off $Q$, a fixed cut has the same strict sign for the two
   tests eventually.
2. On an arm coincident with $k\Gamma$ as a germ, the limiting
   weight and color are constant on the punctured germ. Indeed
   $L_*$ misses it and $W_Z\ne0$ there by square exclusion.
   If this weight is zero or the color is wrong, take a fixed
   cut there, even on a whole interval of zeros.
3. In the remaining coincident case take a fixed compact
   nontrivial band on that germ. Both weights and colors qualify
   throughout the band eventually. If the two tests admit a
   common strict sign somewhere on the band, take a cut for
   each with that sign. The positions may differ. The two tests
   are weakly of this sign on the whole band by our supposition.

If both arms supply such cuts on fixed bands on a common
subsequence, consider a fixed closed parameter interval $S$
around the far side, off $Z$, containing these cuts and bands.
Take a periodic parametrization and lift to the real line.
Let $f,g$ be the two $V_B$ tests, and $P,Q'$ their integer
jump potentials on the line, with jumps on their zeros equal
to the weight bit times the prescribed color indicator. Use
[jump extension](../SquarePeg/JumpExtension.lean). The jumps
are continuous on their respective zero sets since the pin
itself has a zero-weight neighborhood.

The disagreement set $S\cap\{fg\le0\}$ approaches the limiting
zeros on $S$ in the sense of upper semicontinuity, by uniform
convergence of both functions to the same test. Near these
limiting zeros both loops avoid the arc, their indices agree
with the limiting index and both colors agree with the limiting
color. Hence on the disagreement set for all late tests there
is a single continuous integer $j$ extending both jumps. Define
it arbitrarily elsewhere.

Use the two readings $P_-,P_+$ on $f\le0,f\ge0$
respectively with $P_- - P_+=j$ on $f=0$ in $S$, and likewise
for $Q'$. Replace the first reading by $P_- - j$ and the
second by $P_+$. Subtract the analogous shifted readings for
$Q'$. The difference is continuous on $S$. On the two closed
same-sign pieces the corrections cancel. On the other two
pieces use continuity of $j$. The four formulas coincide on
their overlaps. Thus the difference is constant.

At a fixed cut of types 1 or 2 this equals the difference of
the unshifted readings, using the negative reading at a zero.
For type 3 evaluate at the first pin's cut. For the second
test choose its reading there on the common weak side, which
is also its unshifted reading at its own cut by constancy
throughout the band. The shift terms again cancel. Thus the
two **outside** scalar indices between the cuts are equal
as integers, even for arbitrarily many returns.

The full period indices differ modulo two by §2. Hence on
one complementary interval about $Z$ the selected index is
odd. Its ends carry zero jump if they are zeros. Finite closed
intervals isolating the compact selected part inside the good
open set give a sign-changing subinterval there. Equivalently
use [the scalar cut lemma](../SquarePeg/WeightedExcursion.lean).
[PinExcision.localize](../SquarePeg/PinExcision.lean) checks
this argument from the common jump, cut and index data,
with unequal whole indices already sufficient. This
contradicts the supposition.

## 4. Coincidence cannot prevent the cuts

It remains to justify simultaneous availability. Exhaust each
type 3 germ by increasing compact bands. If no fixed pair of
bands works on a subsequence, at each stage take a sufficiently
late center so both weights and colors qualify there but a
common strict sign fails on at least one band. Pass to a
subsequence on which this is the same arm $P$ every time.
Each test is weakly one-sided on that band. Failure of a common
strict sign allows **opposite** weak signs to be assigned,
including the case where one or both functions vanish identically.
Pass again to fix this assignment. This diagonal choice gives
the assigned inequalities eventually on every compact subarc
of $P$.

Write $P=kS_0$ as germs with $S_0$ a boundary arm, using
the inverse similarity and local injectivity. Since
$D_B(kD)=D+iB$, compact pieces of $S_0$ translate by $iB_0$
into one closed side of the Jordan curve and by $iB_1$ into
the other. Orient $S_0$ **outward** from $Z$. Choose the pin
sequence whose translated pieces lie weakly on the right in
this orientation. This means the exterior on an outgoing arm
and the interior on an incoming arm. Let $e$ be a limiting
unit direction of these nonzero pins, after passing to a
subsequence.

Every outward secant $v$ of the open arm must satisfy
$\det(v,ie)\le0$. Here are the details of the
[translation test](../research/2026-12-15-c4-four-roles.md).
Rotate $ie$ upwards. A contrary secant moves to the right.
Take a left-to-right crossing of a vertical strip between
the endpoint abscissae, by first hitting the right side and
taking the last preceding left hit. The open crossing lies
strictly between the sides. Close it above with the two sides
and a sufficiently high horizontal edge. This is a positive
Jordan loop, as seen along the top edge. The part in the
closed middle third of the crossing has positive clearance
from the rest of the original curve outside the open crossing.
There the bounded side of the capped loop locally agrees with
the left side in the chosen orientation by local Jordan
separation.

A line parallel to the actual translation through a fixed point
on the strip midline meets the crossing for all late indices.
All its hits lie in the middle third by boundedness and convergence
of directions. At the highest hit, the short positive translation
enters the capped interior. Indeed the ray up to the high edge
stays between the sides and misses the crossing. The translation
length tends to zero, so by compact clearance this gives a
strict left-side point of the original curve, a contradiction.
This proof allows equality everywhere in either closed-side test.

The projection of $S_0$ on $e$ is therefore nonincreasing
outwards, so it stays nonpositive. If $P$ and $S_0$ are
different arms, the chosen pins on a subsequence either lie
on $S_0$ or pull back from $P$ to $S_0$ by multiplication by
$1-i$. Their normalized projections tend to $1$ or $1/\sqrt2$
respectively. If $P=S_0$, multiplication by $k$ preserves the
germ. Taking a sufficiently small starting point gives eight
successive directions separated by $45^\circ$ on the arm,
also impossible. Equivalently use any fixed finite number of
inverse iterates on sufficiently small points.
[AcuteArm](../SquarePeg/AcuteArm.lean) and
[GermTranslation](../SquarePeg/GermTranslation.lean) check
the displacement and the positive secants in both cases.
This proves the local assertion without any assumptions on
how the two sequences of pins move.

## 5. Genuine centers and a connected family

Fix either selected arc with its actual pin $B$. The loop
$\beta_B$ followed by the reverse of $m_B^T$ has zero winding
on a fixed neighborhood of $Z$ for late pins. At $B=Z$ it
misses $Z$ and has zero winding there since the two argument
changes agree. Use compactness and continuity for nearby $B$.
We may impose this neighborhood when choosing $G$ in §3.

On the entire selected $A$ arc the odd index of $L_B$ is
therefore exactly the parity of the sweep
$$
                  (s,t)\longmapsto m_B^{H(s)}(t),
$$
where $H$ follows the actual medial branch from $T$ to $O$.
The sides are the two chart paths in §2 up to orientation.
The $T$ end stays far and the $O$ end is interior. The
entire arc, including its points with $V_B\ne0$, misses
the boundary of this sweep.

Thus there is a compact connected set of matches
$(A,s,t)$, with $s,t$ interior, projecting over this arc.
Indeed assign each clopen part of the compact solution space
its fiber degree modulo two. The degree is constant over the
arc by continuation, vanishes when a fiber is missed, and
has nonzero total. Use [full projection](../SquarePeg/DegreeComponent.lean).
At a match write $R=\rho(H)$ and
$$
 a=|A-H|,\quad b=|B-H|,\quad d=|D_B(A)-H|,\quad \ell=|A-B|.
$$
Then $d=tb$, $b=\sqrt2a+d$, and the center $H$ lies on
the quarter circle from $D_B(A)$ to $A$ of the square with
diameter $BD_B(A)$. In particular
$$
    2\ell^2=b^2+d^2,\qquad
    \ell^2=a^2+\sqrt2ad+d^2.
$$
Thus $\ell>R$ and $b\le\sqrt2\ell$. On $V_B\le0$ also
$d\ge R$, giving
$$
 b\ge (1+\sqrt2)R,\qquad \ell^2\ge (2+\sqrt2)R^2,\qquad
 |H-O|\ge(1+\sqrt2)R-\rho(O).
$$
[AcuteSweep.protected_contact](../SquarePeg/AcuteSweep.lean)
retains a compact connected part on $V_B\le0$ joining the
negative end to an actual $D$ hit, with the common bounds
at a radius record. Along it $A$ and $B$ are actual and the
color stays strict. The predicted $D$ need only be actual
at the zero. At that zero any extra mark required on the
$C$ ray can be found by full-circle degree. The mark beyond
an interior prediction can be remote.

## 6. The stronger straight chord bound

For every $A$ on the selected arc with $V_B\le0$, replace
the quarter circle by the straight chord from $D_B(A)$ to $A$.
Indeed the odd sweep degree is the parity of intersections of
$H$ with
$$
              B+\frac{1-i}{1-it}(A-B),\quad 0\le t\le1.
$$
This follows by multiplying the difference rows by a continuous
nonzero complex factor. Interpolate the multiplier in this
display linearly to $1-i(1-t)$. Throughout, the multiplier
$z$ satisfies
$$
           \operatorname{Re} z\ge 1,\qquad |z|\le\sqrt2 .
$$
So the $T$ endpoint is avoided by taking $G$ small. And
$|z-1|<|z|$ means any center equal to this expression would
be closer to $A$ than to $B$, impossible for $O$ since $A$
is actual. This last exclusion works for any weakly exterior
$A$. The ends $D_B(A),A$ miss the interior branch at all
times. Thus the chord intersection degree remains odd.

At a matched center on that chord,
$$
 \ell=|A-H|+|D_B(A)-H|\ \ge\
 2\rho(H)-\rho(A)-\rho(D_B(A)).
$$
The inequality uses the signed distance bound. At a strict
record $r=\rho(O)$ this gives $\ell>2r$, even if $V_B=0$.
[ChordSweep](../SquarePeg/ChordSweep.lean) checks the deformation
bounds and the length inequality.

There is a separating open straight crosscut $PQ$ on this chord.
Indeed each component of its intersection with $\Omega$ meeting
the branch has length greater than $2r$ by the open disk at
the meeting point. There are only finitely many such components,
each with two boundary endpoints. By excision one has odd
intersection degree. A proper crosscut of a Jordan disk
separates the two ends of an interior path of odd intersection
degree. To see this, straighten the crosscut by a disk chart
formed from the two Jordan subdisks and use the scalar side
change. No finiteness of individual hits is required.

Both nearest spokes at $O$ miss the whole chord since its
distance from $B$ is at least $\ell>2r$. Thus both nearest
pins are on the same boundary arc between $P,Q$. This is
the short one. As $G$ shrinks about $Z$, the short arc also
shrinks by continuity of the inverse parametrization. The
cap it bounds with $PQ$ misses $T$ by convex hull containment,
so $O$ is on that short side. With $P$ closer to $A$,
$$
              |A-P|+|D_B(A)-Q|<\ell-2r.
$$
For $\ell\le4r$ exactly one such component meets the branch.
There may still be returns near either end. Nothing identifies
both endpoints with the original marks.

## 7. Why one pin cannot be treated as a conserved count

Use the [rational polygon](../tests/test_acute_excursion.py)
and center path of [the fixed-pin test](acute-excursion.md#7-a-finite-test-of-the-limitation).
Move the first pin to $(0,s)$ for small $s\ge0$. Number edges
from zero. Two transverse actual $A,D$ contacts move affinely
on the indicated supporting lines.

| $A,D$ edges | $A$ at $s=0$ | $A$ at $s=1$ | $C$ color | winding at zero |
|---|---|---|---|---|
| 4, 14 | $(49544407,-40209365)/183794$ | $(24781873,-20034200)/91897$ | exterior | $+1$ |
| 13, 6 | $(-20,-681)$ | $(-933/49,-681)$ | interior | $-1$ |

Here the sweep boundary uses the transformed path forward
and the initial path in reverse. The samples at one only
establish nonzero slope. Transversality, color and degree
persist near zero by compact clearance. There is no square
based at such a pole for all small $s$. A nonshrinking
sequence would contradict the exact check at zero. A shrinking
sequence would eventually lie on the two local lines at the
vertex, neither parallel nor perpendicular. Each line can
contain at most two vertices. Two opposite pairs require
perpendicular lines, and two adjacent pairs require parallels.

Cut the $A$ edge at an intermediate position of either
moving crossing in that small neighborhood. On a short fixed
interval next to the cut that crossing enters or leaves alone.
Its individual weighted count changes by one. This refutes
conservation for a single moving pin on an arbitrary fixed
chart. The example makes no assumption of a global odd branch.

**Review.** Euclid supplied the joint localization, earlier
center comparison and moving-cut test. Connector and Cusp
checked the two-pin subtraction and all arm cases. Euclid
confirmed in response that it is the whole selected arc
which must avoid the comparison loop in §5. The lead gave
the common-jump proof of §3 and formalized the indicated
implications. Turn supplied the straight chord and separating
crosscut, checked independently by Scale and the lead.

**Open.** The two local signs need not use the same pin.
Even at one pin they have different diagonals. The bound
$\ell>2r$ is relative to a shrinking radius. No upper bound
on $\ell/r$ or fourth contact at positive size follows here.
