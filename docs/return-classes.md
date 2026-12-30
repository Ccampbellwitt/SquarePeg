# Opposite signs over one common arc of observers

December 30, 2026

**Conditional paper result with integer interval inputs.** Use the
[positive-gap return](reverse-passage.md) and its hypotheses. Keep the
positive limiting 216° model at the starting tip $P$, square exclusion,
the same supported carrier without upper escape and the distinguished
exterior probe. Take the initial cutoffs sufficiently small as specified
below. We use both connections to $P$ and the
[persistent cluster argument](double-projection.md#4-what-a-persistent-small-end-looks-like).

In the **same compact band** as the reverse component there are two
compact connected families $Y_+,Y_-$ satisfying
$$
 Q<B\le Z\le C,\qquad B<C,\qquad B,C,Q\in\Gamma,
 \qquad C-A=i(B-A),\qquad Q=B+C-A .
$$
Each reaches both $B=Z$ and $C=Z$. Their common minimum side is
positive. They have the same three turns at their boundary vertices.

There is a compact connected set of **pairs** from these families
with a common boundary observer $T$ covering a nondegenerate arc
about $Z$. At every pair, with $s=|B-C|/\sqrt2$ on each triangle,

| Family | Missing $A$ | Parameter order | Radius at $T$ |
|---|---|---|---|
| $Y_+$ | inside | $Q<B<T<C$ | $|B-T|=|C-T|<s$ |
| $Y_-$ | outside | $Q<B<T<C$ | $|B-T|=|C-T|>s$ |

In both rows $Q$ is now the marked right-angle vertex and $A$ the
prediction, by $B-Q=i(C-Q)$. The marked vertex stays uniformly away
from $T$. The two rows are still different triangles. A change of
side of $A$ on one connected family with these three boundary marks
would give the fourth contact.

## 1. Which indices are compared

Use an ordered pair $B,C$ with forward parameter gap $h\in(0,1)$ and
$$
 A=((1-i)B+(1+i)C)/2,\qquad Q=B+C-A .
$$
Take inside-positive signed distance at the tested corner.
For an $A$ hit use $(J,U,V)=(A,B,C)$. For a $Q$ hit use
$(J,U,V)=(Q,C,B)$. In both cases $V-J=i(U-J)$. Write $D$ for
the remaining corner. In degrees use the [interior arguments](angle-observer.md)
to define
$$
\begin{aligned}
 N&=(\Theta_J(U)-\Theta_J(V),
      \Theta_U(V)-\Theta_U(J),\Theta_V(J)-\Theta_V(U)),\\
 H&=(\Theta_J(U)-\Theta_J(D),
      \Theta_U(J)-\Theta_U(D),\Theta_V(J)-\Theta_V(D))
                    &&(D\text{ interior}).
\end{aligned}
$$
For $Q$ hits the last two entries are in **$C,B$ order**.
The arc $BC$ is the forward open arc even away from the two tips.
These classes are clopen among zeros of their respective residuals
on any compact positive-gap cylinder by distinctness, the fixed turn
residues and square exclusion.

| Class | Tested corner | Position relative to arc $BC$ | $N$ | $H$ or exterior condition | Signed index |
|---|---|---|---|---|---:|
| $R$ | $A$ | in | $(270,-45,-45)$ | $(-45,-270,-90)$ | $-1$ |
| $X$ | $Q$ | out | $(-90,315,-45)$ | $(-45,-270,-90)$ | $-1$ |
| $Y_+$ | $Q$ | out | $(-90,-45,315)$ | $(-45,90,270)$ | $+1$ |
| $Y_-$ | $Q$ | out | $(-90,-45,315)$ | $A$ exterior, $\Delta_A(B,C)=-270$ | $-1$ |

Here $\Delta_A(B,C)$ is the increment along the positive arc $BC$
about $A$. It has residue 90 and is continuous when $A$ is exterior.
We prove the table from carrier to probe at $P$ and on **each**
return axis. The two earlier classes cancel in the unrefined outside
index. The $R,X$ rows refine the selection in the previous note.

## 2. One comparison path near the starting tip

Put the origin at $P$ temporarily. Choose fixed small comparison
tops and use the connected passages in the starting clusters of
the two seeds. On each, $B$ is incoming. Normalize by $|B|$ and use
$$
 w=\frac{\text{signed radius of }C}{|B|}
$$
with negative on arrival. The nine exact carrier ratios are strictly
in $(-0.920,-0.785)$ and the distinguished probe ratio in
$(1.950,1.960)$. Use disjoint narrow cluster intervals retaining all
strict comparisons in the [integer test](../tests/test_return_classes.py).
Small enough phase errors suffice by the
[normalized compactness argument](ordered-observers.md#4-transfer-of-a-whole-block-through-folds).

Choose a fixed reference radius $r'$ small relative to both tops.
For a smaller working radius $r$ take the seeds sufficiently low for
the construction at both $r$ and $r'$. Take $B$ at the **first**
outward hit of $r$ on the incoming arm. There is a point on each
starting passage with exactly this $B$. For the carrier use the
rectangle of outward parameters up to this first hit for $B$ and the
first incoming hit of $0.93r$ for $C$. The low point is inside and the
fixed top outside. The $C$ edge is impossible by the ratio bound
since $|B|\le r$ throughout the rectangle. For the probe instead use
the first outgoing hit of $2.05r$ for $C$, and the same argument
applies. Now increase the parameter of $C$ at fixed $B$ from the
carrier to the probe. Everywhere $-0.93\le w\le2.05$ and the size
is comparable to $r$. For incoming $C$ this follows from the
radial margin. For outgoing $C$ use the arm separation at equal
radius and compactness. The path can pass through $C=P$.

## 3. Transport through folds at the starting tip

For each residual the zeros in this ratio window split into separated
intervals of $w$ about the exact roots. Indeed after normalization $B$
limits to the unit incoming mark and $C$ to the model mark of signed
radius $w$, including $w=0$ by the radius bound. A tested corner at
the tip would violate the quarter-turn exclusion. At each interval
wall the sign of the residual agrees with the exact model. The same
conclusions apply throughout a small local cut with $B$ incoming,
$b<c$ and the indicated ratios, by the same argument with $|B|$
as unit. Shrink the window in parameter first.

For each interval clear of the two path endpoints, the signed
contribution of the **whole** cluster equals the one obtained by
following $w$ without backtracking. Interpolate the normalized signed
residual with the model residual at the actual $w$. Wall signs stay
strict, so the index is unchanged. For the model residual the scalar
endpoint formula cancels any backtracking. The derivative of
$w=-(1+p)/p$ in negative unit-gap position $p$ is $1/p^2>0$.
Thus the orientation agrees with the
[diagonal row](spiral-closure.md#2-a-count-that-forces-a-connected-crossing).
The parameter reversal and interchange of sides at the complementary
216° model preserve the sign together. For $Q$ no cluster interval
meets the two path endpoints. For $A$ the endpoint clusters are not
of middle order in the model. We next justify discarding any middle
hits in those clusters as well as filtering the other intervals.

**No unaccounted charge from a wrong label.** In a fixed cluster
consider one global class of §1. If the exact root is outside the
class, call the hits in the class wrong. If the exact root is in
the class, call its complement there wrong. For an $A$ endpoint
cluster only the first case occurs. In every case the wrong part
misses both actual starting passages. For the $Q$ residual this is
square exclusion. For the $A$ residual the passages meet only their
own clusters there and have apex outside the forward arc $BC$.

If the wrong hits had nonzero index on comparison paths at arbitrarily
small $r$, use also the path at fixed $r'$ on the **same** two
starting passages for each choice of seeds. In the convex local
region $b<0,\ b<c$ with $P$ at parameter zero, take a compact
convex subset containing the two paths and the two compact connected
starting passages joining their respective endpoints. One can take
the convex hull, with a positive gap floor depending on this choice.
Within it the wrong part of this cluster is clopen among residual
zeros, by the clear ratio walls and the global labels.

A component of the wrong part must meet **both paths**. Otherwise
clopen separation gives a clopen part containing its small-path hits
and missing the reference path. Use a scalar jump potential on
the convex set with that part's indicator as jump. Its value is
locally constant away from the chosen part, including at other
zeros where the jump is zero. Hence it is constant on each connecting
passage and on the reference path. Its endpoint difference on the
small path must be zero, a contradiction. Equivalently one can lift
a [circle band](ordered-observers.md#2-reading-crossings-without-adding-their-signs)
for just the chosen part. No paths of actual roots have been assumed.

Such spanning components have side comparable to $r$ at one end
and bounded below in terms of $r'$ at the other. Within one normalized
cluster they are impossible by
[persistence](double-projection.md#4-what-a-persistent-small-end-looks-like).
In detail, clip them at a common smaller fixed top if necessary.
Order on one arm is certified by the first outward hit of a fixed
radius. The observer labels follow from the separate angular
extremum witnesses on each arm and the slit calculation there.
The same proof applies after exchanging the two hypotenuse endpoints
at a $Q$ hit. The sign of the remaining corner uses the model contact
margin. For the exterior arc condition use the widened-sector
argument below. The clopen order and integer labels are constant
on each component, so witnesses need not coincide.

This proves a uniform small-$r$ threshold for the required passages
reaching the fixed tops. Choose $r'$ first, then such an $r$, then
the initial seed sides small enough for the rectangles at both
radii, retaining [the original ordering of cutoffs](exterior-probe.md#2-the-two-compact-truncations).
The threshold argument allows varying candidate seeds. It takes
no limit through zero at a fixed positive seed.

**Checking the table.** The [interval test](../tests/test_return_classes.py)
uses the full unit-gap enumeration, checking separated ratio intervals
and endpoint margins. To read the turns at a boundary observer $O$ in
the normalized model, use the target's spiral angle at larger radius
and the observer's angle plus 180 on the outgoing arm or minus 180
on the incoming arm at smaller radius. The remaining argument
correction has absolute value below 90, by factoring the larger
complex number. At equal radii the two formulas agree by taking
limits from the interior of the sector. Subtract two references
and use the unique representative of the given residue within 180
of the difference. This also works for the interior target in $H$.

The two earlier $Q$ roots between the starting positions lie near
$p=-0.42414$ and $p=-0.34342$ respectively. For the latter the
exterior $A$ has phase strictly between 216 and 360. Use the
[exterior reference](exterior-clearance.md#1-exterior-winding-labels-of-the-distinguished-cluster)
at angle $\theta_A-180$ inside its radius and the spiral angle outside.
The difference from $B$ to $C$ is strictly between $-450$ and $-90$
before the corrections, which gives exactly $-270$ after correction
by the 90 residue. The lift extends through the tip. This calculation
survives in a slightly widened sector since the exterior phase stays
strictly outside, the endpoint comparisons are strict and the whole
short boundary arc stays in the local chart. Summing the signed
contributions gives §1. The calculation checks the exact input.
The preceding argument carries it to the chosen passages.

## 4. Why the very same indices reach the return

Use the diagonal cylinder with coordinates $(c,h)$, and lift it to
$\mathbb R\times(0,1)$. Fix either return axis segment from carrier
to probe in the polygon of [the reverse crossing](reverse-passage.md).
Both its endpoints are on actual passages. Use one compact truncation
of each seed large enough to contain its two comparison endpoints
at $P$ and at the return. Each projects to a compact connected set.

There is no extra turn of the cylinder to insert. On the carrier
lift $c$ by the parameter cut at the supporting mark, since $C_i$
avoids the cut. On the probe lift $b$ by that same cut, since $B_e$
avoids it, then put $c=b+h$. At both comparisons the pairs are in
local order $b<c$ away from the cut, so these are just their ordinary
local $c$ coordinates. The [cut avoidances](double-projection.md#1-two-views-of-the-same-triangles)
hold on the entire respective continuations. In particular the lift
does not rely on the behavior of the unused coordinate on a remote
part of either continuation.

In a compact rectangle in the lifted strip containing these sets and
the two comparison paths, take the scalar potential for the indicator
of any one of the global classes in §1. It is constant on each lifted
connected set, since the selected hits miss the carrier and probe.
Thus the increment between them is identical on both paths. The same
holds on the other return axis. The argument uses ordinary compact
positive-size truncations, regardless of how far the two continuations
travel between the windows.

The horizontal approximating edges of the return polygon can be
kept clear of all four classes, as in
[the index calculation](reverse-passage.md#1-one-index-for-the-middle-order).
The [component selection](reverse-passage.md#1-one-index-for-the-middle-order)
now supplies a crossing of both axes within each class. On $Y_\pm$,
$Q$ lies outside arc $BC$. At $C=Z$, the turn
$\Theta_C(B)-\Theta_C(Q)=-45$ rules out later $Q$ by the strictly
positive earlier-minus-later bound. Hence $Q<B$ on the entire
crossing. On $X$ the turn $\Theta_B(Q)-\Theta_B(C)=-45$ similarly
rules out earlier $Q$ at $B=Z$, giving $C<Q$ throughout. This is why
the comparison used global turns instead of transporting a local
linear order through the supporting cut.

## 5. A connected set of paired witnesses

Work entirely in the return chart. For $T$ on the closed positive
arc from $B$ to $C$ use
$$
 W_T=\Theta_T(A)-\Theta_T(Q)\quad(Y_+),\qquad
 W_T=\Psi_T(A)-\Psi_T(Q)\quad(Y_-).
$$
These differences are continuous jointly in the configuration and
observer. Neither target can equal $T$. On $Y_+$ the table gives
$(W_B,W_C)=(-270,-90)$.

On $Y_-$ the turn of the arc $BC$ at $Q$ is $-90$ by $N$.
Move the observer $T$ along $BC$. The increment of $W_T$ is the
difference of the turns of that arc about $A$ and $Q$. Indeed the
vectors from $T$ to the two targets are the negatives of the
corresponding vectors from the targets to $T$. Thus
$$
                      W_C-W_B=-270-(-90)=-180 .
$$
The values $W_B,W_C$ are constant on the component by their
residues $90,-90$. At the respective axis visits both have
absolute value below 360 by the local exterior chart at $Z$.
The only possible pair is $(90,-90)$.

For each triangle parametrize $BC$ in boundary order by the unit
interval. Use the [connected scalar lift](diagonal-fibers.md#2-a-connected-second-mark)
of $W_T=-180$ over $Y_+$ and of $W_T=0$ over $Y_-$, reversing
the sign of the scalar if needed. Each lift is compact and connected
and covers its entire triangle family. Its observer is strictly
between $B,C$ in parameter, and on the perpendicular bisector $AQ$
of $BC$ in the plane. Consequently
$$
 |B-T|=|C-T|,\qquad |B-T|^2-s^2=(A-T)\cdot(Q-T).
$$
On the first lift $T$ lies strictly between $Q$ and $A$ on the
line. On the second it lies outside their closed segment. This gives
the two strict inequalities. On the second lift even the line order
is constant by connectedness. All clearances from equality just
used have positive minima on the compact lifts.

At a $B=Z$ visit the observer is after $Z$, and at a $C=Z$ visit it
is before $Z$. The two observer projections therefore cover a common
nondegenerate closed subarc about $Z$ strictly inside both ranges.
[Match the two projections](common-base.md#3-matching-without-continuous-root-choices)
over that subarc. This gives the claimed compact connected set of
pairs. It requires no continuous choice of an individual triangle
at each observer.

**Remaining obstruction.** One observer, the same boundary order,
equal radii and a uniform side bound now hold simultaneously for
the two members of each pair. Their base pairs need not agree. At
a matched observer, if the ordered base pairs approach coincidence
on this fixed compact set, their limits coincide, forcing the
common prediction to be both in the closed interior and in the
closed exterior, hence on the boundary. Under square exclusion the
two base pairs therefore stay uniformly apart. This leaves a precise
separation to exclude. Shrinking the entire band could lose the
positive lower bound.

## Review and scope

The topology assignment found the two compensating earlier classes
and the common-observer lift. The lead derived the two-row argument
for folds, implemented the interval test, checked the turns and
derived the exterior calibration. The topology assignment separately
checked the fold transfer, deck lifts and exterior sign. The geometry
assignment checked the interior readings and the failure of the
exterior sign alone to fix a radius sign. The exterior arc increment
is essential here. The assignments were combined as recorded in the
[reverse note](reverse-passage.md#verification-and-review). The
[formal index lemmas](../SquarePeg/ReversePassage.lean) and
[scalar lifting lemmas](../SquarePeg/DiagonalFibers.lean) are used
with geometric inputs. The physical comparison and the common-arc
application have no complete Lean proof. No unrestricted starting
construction or unconditional square theorem follows.
