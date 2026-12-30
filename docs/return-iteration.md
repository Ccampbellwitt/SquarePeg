# Repeating the comparison over an interval of last marks

December 30, 2026

**Conditional paper theorem.** Keep the positive limiting 216° tip
$P$, square exclusion, the collar and degree assumptions, a common
supported carrier without upper escape, and the distinguished
exterior probe of [the original comparison](exterior-probe.md).
Choose the starting windows sufficiently small as specified below.

* **The distinguished probe has no lower shrinking sequence, even
  with all directions present.**
* It must therefore shrink at the upper gap. There is a single such
  limit $Z$, strictly before $P$ in the supporting cut. It is the only
  shrinking limit of the indicated carrier. For the probe the lift
  satisfies $c_e-1\le z$ **on the entire continuation**. The same
  bound holds on the reverse connections used below.

These conclusions concern the specified seeds. The argument still
allows an upper probe with an incoming first mark. It requires the
hypothesis about upper escape on the original carrier.

## 1. Two orders at the starting tip

Use the [reverse class and strip lifts](return-sides.md#1-a-compact-connection-for-each-comparison).
The positions of the physical marks of a triangle satisfy
$$
 C-A=i(B-A),\qquad Q=B+C-A .
$$
The compact reverse connections $R$ meet the fixed starting comparison
and reach the fixed collar top. They may be different on different
uses. Write $E$ for the increasing union of compact probe truncations.
Use actual parameter lifts in the supporting cut and let $c=b+h$ for
forward gap $0<h<1$. On the two families
$$
 R:\quad 0<b<a<1,\quad a<c<b+1,\qquad
 E:\quad 0<a<b<1,\quad b<c<a+1 .
$$
The last inequality follows from the cyclic order $A,B,C$.
Thus in **both** strips $(u,c)$, with $u=b$ or $u=a$, one has
$0<c-u<1$. Either projection determines the triangle, and the two
families are disjoint in either projection by their different orders.

Attach each compact connection at the start to the lower edge $u=c$.
We can include a fixed compact starting passage in every probe
truncation used. The orders along that edge are

| Projection | Earlier attachment | Later attachment |
|---|---|---|
| $(b,c)$ | $R$ | $E$ |
| $(a,c)$ | $E$ | $R$ |

In either strip the two segments or polygonal paths miss one another
and the entire opposite collection. Here are details since the
reversal will be used more than once.

Use the [cap deletion for the 270° observer](return-sides.md#2-keeping-small-interfering-hits-in-the-model-cap)
on $R$, and [probe deletion](exterior-probe.md#2-the-two-compact-truncations)
on $E$. Small interfering hits attached to their respective fixed
tops are subject to [cluster persistence](double-projection.md#4-what-a-persistent-small-end-looks-like).
The [integer test](../tests/test_return_classes.py) gives these
strict margins for the exact roots, with radii measured from $P$.

* All four reverse clusters have $A,C$ outgoing and $|C|/|A|<1.17$.
  The unique one with incoming $B$ has $|C|/|B|<1.85$.
* All five exterior probe clusters have outgoing $C$. The only one
  with incoming $B$ has incoming $A$ and $|C|/|B|>1.95$. When $A$
  is outgoing the ratio $|C|/|A|$ exceeds 2.

Retain these strict margins by taking small cluster neighborhoods.
Only the incoming-$B$ clusters are used to start the attachments.
Take the tops and the uniform small-hit thresholds first, the
following rectangles next, the comparison row well inside, and
finally the seed cutoffs as in
[the starting index calculation](return-classes.md#3-transport-through-folds-at-the-starting-tip).
For the probe use its passage from the distinguished cluster.
For $R$ the capped passage to the top stays in the starting cluster
by [the compact crossing argument](return-sides.md#3-two-disjoint-starting-attachments).

In the diagonal projection take first outward hits of radii
$\rho,1.90\rho$ for incoming $B$ and outgoing $C$. In the rectangle
up to these two parameters the reverse passage reaches the $B$ edge,
since it cannot reach the $C$ edge. Keep this $B$ and decrease $c$
to $b$. The outgoing part has ratio at most 1.90 and the rest
has no outgoing $C$, excluding every interfering probe. The probe
passage instead reaches the $C$ edge. Keep $C$ fixed and move $B$
toward $P$ up to $P$ itself. The ratio while $B$ is incoming is at
least 1.90. At $B=P$ decrease $c$ to $p$. No reverse hit has $B=P$
in these small windows. These paths are disjoint by the strict edge
exclusions. Their landings are incoming and $p$, respectively.

In the other projection take first outward hits of radii
$\rho',1.19\rho'$ on the outgoing arm for $A,C$. The reverse passage
reaches the $A$ edge and closes to the diagonal at fixed $A$, missing
the probes by the outgoing ratio bound. The probe closes at fixed
incoming $A$ directly from its starting cluster. It misses all
reverse hits since they need outgoing $A$. First-hit radii make
the estimates valid through radial folds. Every possible interfering
hit is small by uniform continuity and the triangle equation.

## 2. Keeping a connected comparison

In either strip take a compact connected source with its starting
attachment. Close pairs from a compact connected subfamily to a
specified edge, holding $c$ fixed. Suppose the opposite family has
visits approaching that edge strictly to one side of the test interval
of $c$ values. Take a sufficiently close visit with its compact
connection and starting attachment. Add the short closing segment at
the visit. It misses the fixed source and its starting attachment
by compactness since their only edge contact is remote. Call the
resulting compact connected set $F$.

In the applications the landings of $F$ alternate with the source
landing and each test foot. Hence the source and each foot are in
different complementary components of $F$ by
[compact connected crossing](return-sides.md#4-two-alternating-comparisons).
Put the sets in a large rectangle in $(c,c-u)$ and map to a disk.
The components of the relative complement are open and path connected.
Give distance to $F$ one sign on the component containing the source
and the other sign on the rest. It is continuous. On the family of
closing segments the signs at the two ends are strictly opposite.
The [connected scalar lift](diagonal-fibers.md#2-a-connected-second-mark)
gives a compact connected set of intersections over the whole
subfamily. The test values of $c$ exclude all added paths, so every
hit is an actual triangle strictly inside its test segment. One compact
target connection works over the entire subfamily. It can be changed
on the next step.

## 3. Exclusion of every lower return

Suppose the probe has a lower limit $Z$. By the
[one-sided argument](return-sides.md#6-what-survives-without-a-gap-of-directions),
$z<p$ away from the starting windows. There are reverse connections
with visits tending to $(z,z)$ in both strips from straight comparisons
between low carrier and probe pairs.

Choose a fixed closed interval $[u,v]$ strictly between $z$ and the
starting windows. The probe sweeps this interval in $c$ from the
starting row to a low visit. Clip to the interval by
[connected clipping](radius-transfer.md#1-the-apex-passes-the-fixed-observer).
Throughout this passage $0<a_e<b_e<c\le v<1$. For any such compact
connected probe family spanning the interval use two comparisons.

1. Close the probe diagonal at fixed $c$ to the lower edge. A late
   reverse landing gives the order $R_{\rm low},c,R_P,E_P$.
   Thus a connected reverse family has $b_e<b_r<c$.
2. Close the reverse $(a_r,c)$ at fixed $c$ to the lower edge. A
   late probe landing gives $E_{\rm low},c,E_P,R_P$ in this
   second strip. The new probe family has $a_r<a'_e<c$.

Both steps preserve the full interval. Every new member has a
predecessor with **the same last parameter** and
$$
        b_e<b_r<a_r<a'_e<b'_e<c.                         \tag{1}
$$
The new compact family lies on one compact probe truncation and can
be used again. No continuous choice of individual triangles is needed.

Choose $x\in(u,v)$ with an exterior tangent disk. Such points are
dense by taking nearest boundary marks to exterior points. There is a
number $\eta>0$ such that $b_e=x$ forces $c-b_e\ge\eta$. Otherwise
$s\to0$ and the other two marks tend to this fixed observer. In a
small punctured relative disk neighborhood the argument has width
less than 270° by the exterior disk, contradicting the 405° turn.

Every connected family spanning this interval has a member with
$$
       c-b_e\ge\epsilon=\min(\eta,v-x)>0 .
$$
At $c=u$ we have $b_e<x$. At $c=v$ either the bound already
holds or connectedness forces $b_e=x$ somewhere. On $[0,v]$
injectivity and $2|B-A|^2=|C-B|^2$ give $b_e-a_e\ge\delta>0$
whenever $c-b_e\ge\epsilon$. Minimize $b-a$ on the compact
ordered triples satisfying the length identity and the gap bound.
A zero would force $A=B=C$.

Repeat (1) just $N$ times with $N\delta>v$. Backtrack from a member
in the last family with gap at least $\epsilon$. Each predecessor has
the same $c$ and a gap larger by at least $\delta$. The initial gap
would exceed $v$, which is impossible. Pointwise nesting at just one
$c$ would not give the uniform bound.

## 4. The upper probe and the original carrier share one limit

The [probe](exterior-probe.md#4-one-probe-seed-at-all-cutoffs)
must shrink somewhere. By §3 it does so only at the upper edge.
Take **any** upper limit $z$ and **any** shrinking limit $w$ of the
original carrier $I$, necessarily lower by hypothesis. Both are
away from the starting and supporting windows by the previous
cutoff arguments. We give the comparisons explicitly.

* On the $(b,c)$ strip the
  [diagonal anchors](alternating-ends.md#2-the-starting-order-on-the-diagonal-cylinder)
  are ordered $I_P,E_P$. The probe can be closed near the upper
  edge missing the entire carrier by upper clearance. Attach a
  late carrier visit at $w$ away from this fixed compact probe.
  If $w>p$ the order is $I_P,E_P,w$ along the lower edge and the
  remaining end is upper. This is impossible. Thus $w<p$.
* On the side strip use $I_S=(c_i,a_i)$ and $E_V=(a_e,b_e)$.
  The [side anchors](side-attachments.md#1-attaching-the-side-pairs-at-the-starting-tip)
  are ordered $E_V,I_S$ near $P$. Also use
  $E_U=(c_e-1,a_e)$. It is disjoint from $I_S$ by uniqueness
  of the triangle from $(C,A)$ and the different labels.
  To attach $E_U$ to the lower edge in the half-plane of
  increasing pairs, at its starting hit keep $c_e-1<0$ fixed and
  decrease $a_e$ to it. This misses $I_S$ since $c_i>0$.
  The short carrier starting attachment near $P$ misses all $E_U$.
  Indeed a small interfering pair there would be an upper probe
  hit in the starting window, excluded by deletion and persistence
  since all five model clusters are lower. Choose $d$ sufficiently
  small after that uniform threshold. In particular
  $E_U$ lands to the left of zero.

Here is a way to compare these last three projections **without**
assuming distinct limits can be closed simultaneously. Take a low
upper probe configuration and the side segment joining
$(c_e-1,a_e)$ to $(a_e,b_e)$ linearly. Its points are strictly
increasing pairs and it tends to $(z,z)$. Use a single compact
probe truncation including both starting passages, so the two
projections with this segment connect their starting landings.
Attach a late carrier visit at $w$ away from this fixed compact
connection. The endpoints alternate since $w<p$ and the starting
windows are remote. Thus the short joining segment meets the actual
carrier. Taking the limit shows that $z$ is a lower carrier limit
and $z<p$. Indeed the $I_S$ gap going to zero forces the side to
zero. Upper carrier escape is excluded by hypothesis.

Once uniqueness of the upper probe limit is proved below, every
$w$ equals $z$. Otherwise both $E_U$ and $E_V$ have no side gaps
shrinking at $w$. Such a sequence would force physical sides to
zero, and $z$ would be the only possible probe limit. Thus first
attach the carrier near $w$ missing both entire probe projections.
Then join the two probe projections by a short segment near $z$
avoiding this fixed compact carrier. This contradicts alternation.
The order of the two compact choices matters here.

## 5. Reaching the upper edge with the reverse class

Fix any upper probe limit $z$. We first produce upper reverse
visits at some $t\le z$ in the coordinate $c-1$.

**A lower reverse visit cannot shrink on the left of the starting
window.** On the $(a,c)$ strip, an approach to the lower edge with
$c$ to the left of both anchors would permit a short attachment
missing all probes. Indeed $c_e-a_e\to0$ would force
$c_e-b_e\to0$, already excluded in §3. Attach a late upper probe
visit missing the fixed compact reverse set. The order along the
lower edge is the low reverse landing, probe anchor, reverse anchor.
The probe goes to the upper edge. This is forbidden by alternation.
The same argument on $(b,c)$ excludes a lower reverse approach
strictly to the right of the starting windows.

**A comparison going around the left.** Use the actual starting
path from [the signed table](return-classes.md#2-one-comparison-path-near-the-starting-tip).
Only its reverse hits in the straddling cluster of §1 are required.
Their mass is $-1$ by
[the individual cluster calculation](return-classes.md#3-transport-through-folds-at-the-starting-tip).
A compact component meeting those hits cannot meet any other
starting cluster. To change clusters it would have to reach the
collar top. Then persistence allows only that one cluster for
incoming $B$ on this sufficiently small starting path.

From the carrier endpoint $(b_0,c_0)$ of that path, where $c_0<p$
is incoming, use the following comparison path to a probe point
$(b_j,c_j)$ with $h_j=c_j-b_j\to1$, $b_j\to z$.

1. At fixed $c_0$ increase $b$ until $h=c-b$ is a small $\lambda_j>0$
   tending to zero.
2. Go left to $b=0$ at this gap.
3. Increase the gap there to $h_j$.
4. Go right to $b_j$ at that gap.

Each path lies in a compact positive-gap rectangle together with the
starting path and compact seed connections. A component of the reverse
class through the straddling starting hits meets this new path.
Otherwise clopen separation would isolate these hits from the other
starting clusters and the new path. The jump potential would have
increment $-1$ on the original path and zero on the new one, forbidden
by [strip transport](return-sides.md#1-a-compact-connection-for-each-comparison).

The first leg stays in the small starting window with $C$ incoming.
It misses this component by persistence if it reaches the top, and by
cluster confinement otherwise. The third leg has $B$ at the supporting
cut. The last leg requires reaching the top because the starting
cap has small forward gap on its lower branch. More explicitly,
within the cap below the top both marks are near $P$ and continuity
separates the two ends of the gap interval. On the second leg, $c\le
c_0<p$ so a component staying below the top in the straddling cluster
cannot meet it. If meetings occur for arbitrarily small $\lambda_j$,
the resulting lower reverse visits have a subsequential limit in
$[0,c_0]$. A limit in the small starting neighborhood is impossible
by micro deletion, cap confinement at small side and $c_0<p$.
Outside that neighborhood it is forbidden by the preceding lower-edge
comparison. Here choose both anchors of §1 strictly inside the
deletion neighborhood. Thus eventually only the last leg is possible.

These upper reverse visits have $0<b\le b_j$ and $c-b=h_j$.
The two projections approach the upper edge together. Indeed $A,B$
avoid **every** supporting mark by their 270° readings. In addition
to the chosen cut take a different supporting mark. The starting
$A,B$ lie on the same side of it, so $a-b$ is bounded away from one
on the entire connection. Since $s\to0$, inverse continuity on the
circle gives $a-b\to0$. Thus $c-a\to1$ as well. On taking a
subsequence $c-1\to t\in[0,z]$. No assumption of a uniform cone
near the supporting cut has been used.

## 6. A second finite iteration and the upper bound

In both strips use the horizontal parameter $q=c-1$ on the upper
edge. For $c>1$ the two orders are now
$$
               q<a_e<b_e<1,\qquad q<b_r<a_r<1 .
$$
Suppose some probe has $q>z$. On its compact connection from the
starting window clip to an interval $[u,v]$ strictly between $z$
and such a $q$. The two following operations apply over the whole
clipped family by §2.

* Close $(a_e,c)$ to the upper edge at fixed $c$. The bottom order
  is $E_P,R_P$. A late reverse visit has upper landing near
  $t\le z<u$. The cyclic order is $E_P,R_P,q,R_{\rm high}$
  since the upper edge is traversed backwards. A reverse family
  satisfies $q<b_r<a_r<a_e$.
* Now close $(b_r,c)$ to the upper edge. The order is
  $R_P,E_P,q,E_{\rm high}$ using a late upper probe visit near $z$.
  This gives a new probe family with
  $q<a'_e<b'_e<b_r<a_r<a_e$.

The same finite proof as §3 applies in **reversed parameters**,
using the three coordinates $(-b_e,-a_e,-q)$ on $[-1,-u]$
and the curve evaluated at the negated parameter. The side identity
is now $|B-A|^2=|C-A|^2$. The protected middle mark is $A_e$ with
turn 270°, which the tangent disk excludes at sufficiently small
size. This proves $c_e-1\le z$ everywhere. Any reverse connection
with $c_r-1>z$ would give such a probe by the second operation alone.

The proof worked for every upper probe limit. Applying the bound
at the smaller of two proposed limits excludes the larger, proving
uniqueness and completing §4. The reverse connections also have
upper visits tending to $z$. If $t<z$, apply the first operation
alone to probe visits with $q\to z$ and $q>t$. The resulting
$a_r,b_r$ are between $q$ and $a_e$, so these visits tend to $z$
as well. This does not assert uniqueness of all reverse limits.

## 7. A later point of the chord must sweep the outgoing arm

This gives an additional constraint on the surviving upper case.
On arbitrarily small trapped probe passages there is a connected
lift with four actual boundary marks in local order
$$
                 C<A<B<Y,\qquad Y\in(C,A)
$$
where the second relation denotes the open **straight segment**.
Although $C$ stays at or before $Z$, the $Y$ projection covers a
fixed outgoing interval on passages starting sufficiently low.
The interval can depend on the chosen small top.

Trap a connected upper crossing from a low point approaching $Z$
to a fixed small side by the two exterior tangent-disk cuts at
$B$ as in [the probe argument](exterior-probe.md#5-an-upper-probe-cannot-return-at-a-positive-gap).
Keep all three parameters in a short chart. Move an observer $Y$
from $B$ to a fixed later mark beyond this chart. The reading
$\Theta_Y(A)-\Theta_Y(C)$ starts at 405° and ends below 180°
by taking the chart and top small. At the far observer the whole
short arc $CA$ subtends a small angle. The scalar lift at 180°
gives a compact connected family over the crossing. Its hits
satisfy the chord condition. By inverse continuity $Y$ stays
local when the passage is small.

Fix a radius $r$ less than half the top side, small enough for
first hits on both arms from $Z$. Clip the lift from the low point
to the first exit of its four marks from the parameter interval
between these first hits. More precisely, the component through
that point in the closed box meets its boundary by compact clopen
separation, since the top cannot fit in the box. At the boundary
only the first or last parameter can be at an end. The last mark
$Y$ lies strictly inside the disk by strict convexity. Thus $C$
is the first incoming radius hit there. On the earlier-to-later
arc from $C$ to $Y$ all points lie in the disk. Its directions
at $C$ have width at most 180°, so $\Theta_C(Y)=\Theta_C(A)$.
The equality persists throughout the connected clipping by its
fixed residue. The [three-mark identity](reverse-passage.md#2-the-reverse-component-reaches-both-axes)
for $C,A,Y$ now gives
$$
 \Theta_A(C)=\Theta_A(Y),\qquad
 \Theta_A(B)-\Theta_A(Y)=270 .
$$

At the $C$ exit, $A$ stays a fixed parameter distance from $Z$.
Otherwise a limit would have $A=Z$ and $|B-Z|=r$, so $B$ would
be the outgoing first hit, impossible with $Y$ later in the box.
There is no collision in that limit between $B$ and $Y$ since
the distance from $B$ to the segment $CA$ is the side.
If the exit has $A$ on the outgoing arm, $Y$ reaches at least
as far in parameter. For exits on the incoming arm choose a
smaller fixed first incoming radius covered by the apex projection
from the low point to each such exit. At this apex the arc from
$A$ to $Y$ cannot remain inside the smaller disk, by the 270°
reading between two later marks. Thus $Y$ passes the corresponding
outgoing first hit. In either case $Y$ starts arbitrarily near
$Z$ and reaches a fixed outgoing parameter. Connectedness gives
the stated sweep. The new point is on a side of the triangle and
does not itself complete the square.


## Verification and scope

[ReturnIteration.lean](../SquarePeg/ReturnIteration.lean) gives the
component implication from clopen indices, a uniform parameter
advance on an injective compact chart, the gap bound on a connected
passage, composition of the two comparisons, and the finite
contradiction for either length factor. The
[previous module](../SquarePeg/ReturnSides.lean) treats half-plane
intersection. The [integer tests](../tests/test_return_classes.py)
check the two first-hit margins on the exact roots. The geometric
applications, seed degree and actual construction of the families
remain paper arguments.

The lead developed the repeated two-projection comparison, the
finite bound and the path to the upper edge. The fixed-observer
reviewer checked the lower comparison and the upper order reversal,
the outgoing-cluster interference and the second supporting mark.
The topology reviewer and fixed-observer reviewer derived the
independent side comparisons for carrier and probe. The topology reviewer also supplied the
later chord construction in §7. The geometry reviewer explored a separate diagonal-mark obstruction. The ten
research roles were combined in four assignments. A full independent
reconstruction of the previous degree inputs did not run.

Upper escape has not been excluded. The upper inequality permits
approach with $C$ on the incoming arm. If the original carrier
itself has upper escape, the comparison giving the distinguished
probe also needs a replacement. The unrestricted conjecture and
full formal identification of the geometric degree remain open.

For the next connected chord lifts, protected observer and local common-end obstruction, see [the continuation](return-chord.md).

The [next strict-order argument](return-order.md) rules out equality in the upper bound, proves the carrier's C is strictly outgoing, and fixes the probe and reverse apex strictly after Z.

**Subsequent conditional result.** [Exterior/reverse side crossing](return-upper.md) excludes the upper E return under the existing no-upper-carrier and model hypotheses. The original carrier upper escape and the unrestricted conjecture remain open.
