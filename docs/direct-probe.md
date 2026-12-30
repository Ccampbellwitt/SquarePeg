# A square from one positive limiting 216° tip

December 30, 2026

**Conditional paper theorem.** Let $\gamma$ be a positively oriented
period-one Jordan parametrization, injective modulo one. Suppose that
at $P=\gamma(p)=0$ the argument on the punctured closed Jordan disk
has a lift $\theta$ in degrees satisfying
$$
 \theta+360\log_2|z|\longrightarrow
 \begin{cases}
 0&\text{on departure},\\
 216&\text{on arrival}
 \end{cases}
$$
along the boundary. Rotation and translation are harmless. Under the
local model and persistence results specified below, the curve has
a nondegenerate inscribed square. There is no radial order hypothesis
on the two arms or regularity hypothesis on their join. In particular
we dispense with the marked starting degree, a positively supported
component and any initial carrier $I$.

The argument is by contradiction. It starts from two signed tests on
the **same** diagonal. It uses
[the model enumeration](double-projection.md#2-the-finite-local-calculation),
[connected persistence](double-projection.md#4-what-a-persistent-small-end-looks-like)
and [the cap deletions and scalar jump](probe-end.md#1-what-a-signed-window-can-transport).
We use only their local conclusions at this tip. The end comparisons
use the [complementary side identity](return-upper.md#1-a-new-ordered-side-comparison)
with a wider separation of the starting ratios. The only
additional family needed after extraction is the reverse triangle.
The restrictions on the tip remain substantial. There is no reduction
of an arbitrary Jordan curve to such a tip.

## 1. The two tests

Assume there is no square. Take three distinct supporting points of
the curve, for instance extrema in one direction and a support off
their line. The tip is nonsupporting since its directions wind. Cut
at the third point outside the interval between consecutive chosen
supports containing $p$. This gives supports at $0<q<p<m<1$ as
well as at $0=1$ on the circle. Whenever a boundary observer near
$p$ has a fixed absolute lifted angle difference of at least $270°$
between two targets on the closed disk, it stays in $(q,m)$ along
a connected family preserving that difference. At a support the
directions lie in a semicircle and a continuous lift there has range
at most $180°$. We use [interior angle differences](angle-observer.md)
in degrees.

In strip coordinates $(b,h)$ set
$$
 c=b+h,\quad 0<h<1,\quad B=\gamma(b),\quad C=\gamma(c),
 \quad A=B+\tfrac{1+i}{2}(C-B),\quad Q=B+C-A.
$$
Write $F_A,F_Q$ for the two inside-positive signed distances to the
boundary. On $F_A=0$ one has $C-A=i(B-A)$, and on $F_Q=0$ one has
$B-Q=i(C-Q)$. Both tests have side $s=|B-C|/\sqrt2$. Their common
zeros give actual squares with this positive side. We use the
following labels, in the [order of the angle table](return-classes.md#1-which-indices-are-compared).

* $E$ is an $A$ contact, with $A,B,C$ in positive cyclic order,
  $Q$ exterior and $\Theta_B(C)-\Theta_B(A)=-405°$.
* $Y_-$ is a $Q$ contact, with $J=Q$ outside the positive open
  arc $BC$, $A$ exterior and $\Theta_B(J)-\Theta_B(C)=315°$.

Choose the cap tops and the uniform small-hit thresholds of the
cited local results first. In particular a small triple in
$|M|\le 200s$ belongs to one of disjoint normalized model clusters
and none lies on the lateral wall. Here $M=B$ for both tests in
this section. There is no assignment of angular labels to arbitrary
tiny components. For a compact connection in the open strip through
a small capped hit, either it stays below the fixed top in the
starting cluster, or there is a connected passage from that hit to
the top inside the closed cap. To see the latter, separate a
component missing the top by a clopen part of the truncated compact
set. The empty lateral wall makes this part clopen on the original
connection. Each individual compact test has a positive side minimum.
For passages to the top, the cited persistence argument gives the
order, angular readings and sign at sufficiently small hits. They
then hold on the whole connection by distinctness, fixed angle
residues and square exclusion. Only now can the large turn at $M$
be used to put every other small interfering hit near $P$ in the
cap. Such a hit has its own passage to the same top by the same
separation argument. All these thresholds can be chosen uniformly
once the tops are fixed.

## 2. A polygon in the diagonal strip

Choose all larger comparison rows and attachments of §§4–6 before
taking the much smaller radius $r$ here. Take first outward
parameters $\alpha<p<\beta$ at incoming radius $.52r$ and outgoing
radius $r$. For every sufficiently small $\delta>0$ work on
$$
 0\le b\le 1,\qquad \delta\le h\le 1-\delta,\qquad
                 b\le\alpha\ \text{or}\ c\ge\beta.
$$
The polygon is star shaped about $(0,1-\delta)$ in $(b,h)$
coordinates, since this point satisfies both alternatives when
$\beta<1-\delta$. The scalar jump construction applies on it.
The two inner edges are
$$
 b=\alpha,\quad\alpha+\delta\le c\le\beta
 \qquad\text{and}\qquad
 K:\quad c=\beta,\quad\alpha\le b\le\beta-\delta.
$$
The complementary path to $K$ consists of the first edge, two
bottom segments, two verticals at $b=0,1$ and the top edge.
On $K$ put $w=$ signed radius of $B$ divided by $r$, negative
on arrival. It extends continuously over the polygon using $b$,
with value zero at $p$. Its ends are $-.52$ and a number tending
to $1$ as $\delta\downarrow0$. It may backtrack.

The [integer interval checks](../tests/test_probe_polygon.py)
give these open windows. Signs are in order of increasing $w$.

| Test | Window | Wall signs | Model type |
|---|---|---|---|
| $F_A$ | $(-.5127,-.5123)$ | $-,+$ | distinguished $E$ |
| $F_Q$ | $(.4989,.4993)$ | $+,-$ | $Y_-$ |
| $F_Q$ | $(.7034,.7038)$ | $-,+$ | $Y_-$ |

Each box has exactly one model root **before** any labels are
imposed. For the signs normalize by the complex displacement of $C$.
The model value of $B$ becomes
$|w|\exp(i(6\pi/5)\mathbf1_{w<0}-i\,2\pi\log_2|w|)$.
Untwist the predicted point and test the open sector from $0°$ to
$216°$. Strict signs persist at small $r$. All boxed hits are
capped, by the reverse triangle inequality. The other hits on
either inner edge have uniformly small side by the first cuts.

In the enumerator the slots for the lower order $b<c$ are
$(B,A,C)$ for the first test and $(C,Q,B)$ for the second.
In both cases the physical positions of $B,C$ on this short
edge are $-\mathrm{start}-1,-\mathrm{start}$. The $Q$ test uses
the **third** reading at $B$. Across both orders, all five
persistent $E$ types have
$N=(270,-405,-45)$, local order $a<b<c$ and outgoing $C$.
Only the distinguished one has incoming $B$. The others have
$.50<w<.68$ when $C$ is normalized as above. There are three
lower $Y_-$ types, the two positive ones in the table and one with
$w<-.52$. There are also six upper candidates with the indicated
outside order, reading and sign. The short edge has the ordinary
lower lift. We use the shorter list only there, after the
persistence check.

## 3. Two jumps and one common seed

A component of the full $Q$ zero set through either positive box
cannot meet a $K$ zero outside their union. If confined below the
top, it stays in its separated cluster. At a return to $K$, $C$
is fixed and the strict normalized ratio forces the same box.
If it reaches the top, §1 gives the $Y_-$ labels and the deletion
at $B$ with reading $315°$. Each other $K$ hit then obeys the
lower list. The negative possibility is strictly below $-.52$,
which the first incoming cut forbids. This argument allows
contact with the other edges and visits to arbitrarily small
sizes. It isolates the two boxes collectively.

Use the single coordinate
$$
              w'=\min(w,1.2027-w).
$$
The inverse image of $(.4989,.4993)$ is exactly the union of the
two $Q$ windows. At its left wall the original coordinate is
$.4989$ or $.7038$, with $F_Q>0$. At its right wall it is $.4993$
or $.7034$, with $F_Q<0$. Apply the
[scalar jump](probe-end.md#1-what-a-signed-window-can-transport)
to $-F_Q$ on all of $K$ with two designated points. The first
is any hit of the $A$ box, the other any persistent alternative
$E$ on $K$. Their $w'$ lie respectively below and above this
window since $.50<w<.68$ on the alternatives. No compact connected
set of $A$ zeros in the polygon can join them, as the jump would
force a $Q$ zero there. The designated points need not occur in
that parameter order. Ignoring the second positive $Q$ box would
require an additional separation assertion about its component.

Consider next an $A$ component through the negative box on $K$.
If confined, all returns to $K$ lie in that box. On the first
edge $|B|=.52r$, whereas this cluster requires $|B|<.513|C|$
with $C$ outgoing of radius at most $r$. The component stays in
the small lower chart, missing both verticals and the high floor.
It also misses the low floor for small $\delta$ with $r$ fixed.
There $b\le\alpha$ or $b\ge\beta-\delta$, so $|B|$ is bounded
below while $s\to0$ uniformly. This contradicts the cap inequality.

If it reaches the top, §1 gives the $E$ labels and the $405°$
deletion at $B$. Both verticals are forbidden by support. The
only candidate on the first edge with incoming $B$ is the type
just excluded by the radius ratio. The folded jump rules out any
other type on $K$. We can therefore transport the $F_A$ window
along $K$ between its two endpoints, taking the complementary
boundary path as the comparison. Its increment is $+1$. A
connected component through the window must meet one of the two
floors, and it reaches the fixed top.

The set of boxed $A$ hits on $K$ is compact by the clear walls,
and independent of $\delta$ for all small cutoffs by continuity at
$b=\beta$. Its nonempty subsets reaching **either** floor are
compact by compactness of connected witnesses in the hyperspace.
As $\delta$ decreases they are nested. Indeed clip a deeper
witness to the old polygon. The component of its starting point
there reaches an old floor. Otherwise separate it from the floors
by a clopen part of this intersection. The part is clopen in the
whole witness since the only varying inequalities are the two
gap bounds. This contradicts connectedness and the deeper visit.
Consequently along $\delta_n\downarrow0$ one may take a single
boxed diagonal and the increasing compact components through it.

Denote their union by $E$ henceforth. Any finitely many members
belong to a common compact connected piece of actual triples. We
have $q<a<b<m$, $b<c<a+1$ throughout, by the two large turns
at $A,B$ and the starting order. A **lower** or **upper** limit
is a limit of $b$ as $h$ tends to 0 or 1, respectively. At least
one exists. At either type $s\to0$ and $b-a\to0$ by injectivity
on $[q,m]$. No such limit lies in a fixed smaller deletion
neighborhood of $p$. The cap inequality there would force the
limit to be $p$. A lower approach to $p$ violates the removed
corner. An upper one violates persistence, since all five small
$E$ types have ordinary lower order. In particular the neighborhood
can be fixed before the extraction radius. We need no quantitative
bound on side along the whole union.

## 4. A reverse triangle on each detour

Take the starting row of
[the two diagonal comparisons](probe-end.md#2-two-windows-at-one-diagonal)
with a first incoming radius $r_0$ at $b_0$. Its $E$ endpoint
belongs to this very union. Follow the closed cap passage through
the distinguished box up to its top, in the sense of a compact
connected set. It must leave the first rectangle cut at incoming
$B$ radius $r_0$ and outgoing $C$ radius $2.05r_0$. The latter
exit is impossible since $1.950<|C|/|B|<1.960$. Hence we have
a member $(b_0,c_E)$, writing the coordinates here as $(b,c)$.
Use the fixed initial point $(b_0,c_0)$ where $c_0$ is at first
incoming radius $.50r_0$ and $b_0<c_0<p$. It need not be a triangle.

Fix the $E$ collar top and a smaller open neighborhood $W_E$
of $p$ free of shrinking $E$ limits by §3. In the order of
choices, take the reverse top **after** fixing $W_E$ and **before**
the attachments and rows. Make it so small that every confined
reverse cluster has all three parameters modulo one in $W_E$,
by the cap bound and inverse continuity. This will matter for
a final detour at fixed $c$ whose gap need not be small.

On this row vary $c$ between $c_0,c_E$. Use $F_A$ with
$1.815<w<1.830$, where $w$ is now the signed radius of $C$
divided by $r_0$. The [wall signs](../tests/test_probe_end.py)
are $+,-$ and the only unfiltered model hit in the window has
the reverse labels
$$
 R:\quad b<a<c,\quad Q\ \text{interior},\quad
 N=(270,-45,-45),\quad H=(-45,-270,-90).
$$
The starting $A$ is capped since $s\ge .815r_0/\sqrt2$.
Use §1 with $M=A$ and [the $270°$ deletion](return-sides.md#2-keeping-small-interfering-hits-in-the-model-cap).
A confined component stays in its normalized cluster. On reaching
the top it has these labels, which allow just
[four persistent types](../tests/test_return_classes.py), all with
$A,C$ outgoing and ordinary order $b<a<c$. Exactly one has
incoming $B$ and it is in the window. This proves isolation
on the entire starting row even with backtracking.

For any compact detour from $(b_0,c_0)$ to an $E$ member,
append a compact $E$ connection back to $(b_0,c_E)$ and take a
compact rectangle in $(b,h)$ with $0<h<1$ containing the comparison
and starting row. Transport the reversed sign of $F_A$. A component
through the window cannot touch the appended part. If it did, it
would contain that whole connected set of $A$ zeros, including
the row endpoint outside the window. Thus there is a compact
connection of actual $A$ contacts from the box to the detour.

Use all such row connections reaching the fixed top. The two
protected marks now use $N_A=270°$ and $H_B=-270°$ with interior
target $Q$. Hence $q<b<a<m$ and $a<c<b+1$. At either shrinking
gap end $a-b\to0$. A shrinking limit in the smaller deletion
neighborhood must equal $p$ by deletion at $A$, and an **upper**
one there is impossible by persistent order. Lower reverse visits
at $p$ are allowed.

Use the ordered side pairs
$$
 S=(a_e,c_e),\qquad D=(a_r,c_r),\qquad X=(b_r,a_r)
$$
where subscripts distinguish $E,R$ triangles. In strip coordinates
send $(u,v)$ to $(v,v-u)$. A common $S,D$ determines the same
triangle with incompatible orders. A common $X,D$ or $X,S$ would give the
two other corners $V+i(U-V)$ and $U+i(U-V)$ on the same ordered
side $V,U$, where $U=\gamma(u), V=\gamma(v)$. This is a genuine
square even if the two contacts came from different connections.

Use the disjoint starting attachments in
[the side comparison](return-sides.md#3-two-disjoint-starting-attachments)
and [the reversed orders](return-iteration.md#1-two-orders-at-the-starting-tip),
only in these projections. Here are the required choices.

* For comparison with $D$, close $X$ at the working row by decreasing $a_r$
  to the fixed $b_0=\ell$. No interfering $D$ has incoming $A$ there.
* In $D$ take the first outward outgoing cuts for $A,C$ at
  $\rho,1.19\rho$. The capped starting passage leaves at the
  $A$ cut $d>p$ since $|C|/|A|<1.17$. There decrease $c_r$ to
  $d$. An $X$ interference with outgoing $B$ would require
  $|A|/|B|>1.21$. An $S$ interference with outgoing $A$
  would require $|C|/|A|>2$.
* For $S$ take a first incoming $A$ cut $e$ with a first outgoing
  cut at $1.57$ times its radius. The initial
  passage leaves at $A$, since $|C|/|A|<1.557$. Decrease $c_e$
  to $e$. This misses all $D$ by incoming $A$ and all $X$
  by the ratio bound below.
* For comparison with $S$, use a **second** attachment of $X$.
  Take the very same cuts as for $S$, applied to $B_r,A_r$.
  With $B_r$ incoming we have $|A_r|/|B_r|>1.58$. Its starting
  passage therefore leaves at the outgoing cut, strictly inside
  the incoming one in parameter. Holding $a_r$ fixed, move $b_r$
  to $p$, then decrease $a_r$ to $p$ there. An interfering $S$
  on the first leg would require $|C_e|/|A_e|\ge1.57$ with
  incoming $A_e$. On the second leg it would have $A_e=P$,
  impossible for a small persistent hit.

Here $\ell,e<p<d$. The attached paths of each compared pair
are mutually disjoint by the first coordinates in the pair plane.
The strict bounds apply at all interferences because both marks
are local, the triangle equation forces small side, and the
connections reach their tops. Take the cuts defining $d,e$ well
inside the deletion neighborhood and below the small-hit thresholds,
then $r_0$, then $r$, then the decreasing floors. Each smaller row starts strictly
inside the rectangles required for it. The cuts and
landings are fixed before the remote comparisons. The segments
can depend on the particular connection, and the ratio tests
exclude interference with the **entire** opposite collection.

The choice of $1.57$ matters. The
[earlier comparison](return-upper.md#2-reverse-the-attachment-order)
used $1.55$ after ruling out other $E$ clusters by a marked
height reading. Here $1.557<1.57<1.58$ handles **all** incoming-$A$
probe types. The bounds are checked in
[the probe table](../tests/test_probe_end.py) and
[the direct table](../tests/test_probe_polygon.py).

On $S,D$ limiting strip points of height 0 or 1 are exactly the
lower and upper approaches of the corresponding diagonal, since
a side gap tending to either edge forces the physical side to zero
and then $b-a\to0$. Their horizontal coordinates for a limit $z$
are $z$ and $1+z$, respectively. On $X$ both give $(z,0)$, and
the heights are uniformly below one even with the attachments,
since both marks are protected.

## 5. A single fixed incoming level

Suppose there is a lower $E$ limit $z<p$. Take $x$ strictly
inside the deletion neighborhood on the incoming side, between
$z$ and all starting legs, also $x<b_0$. Choose it sufficiently
close to $p$ for the small-hit tests, taking the starts still
closer to $p$. The continuous projection $c_e$ attains $x$ by
connectedness and its starting and limiting values.

Given **any** $E$ with $c_e=x$, increase $b$ at $c=c_0$ from
$b_0$ to $c_0-\lambda$, move left at gap $\lambda$ to $c=x$,
then decrease $b$ there to $b_e$. Use
$0<\lambda<\min(c_0-b_0,x-b_e)$ small enough. No confined
connection from §4 can meet this detour. In its local lower
chart $C$ is outgoing, whereas $x\le c\le c_0<p$.

After reaching the top the first two legs are still forbidden.
There $B,C$ are both in the small incoming chart, so deletion
and persistence apply. On the last leg $B$ need no longer be
local. We get an $R$ with
$$
                 c_r=x,\qquad b_e<b_r<a_r<x.
$$
Equality at the endpoint would force the same $A$ from two
different orders.

At this $D$ point try to decrease the strip height to zero at
fixed second parameter $x$. If the segment misses $S$, freeze
the resulting compact connection. A sufficiently late $S$ near
$z$ can now close to the lower edge off that connection, since
the compact set meets that edge only at $d,x$. The bottom order
$z,x,e,d$ alternates, impossible by
[planar separation](../SquarePeg/StripEnds.lean).
The segment therefore meets $S$ at a strictly smaller positive
height, away from all added starting segments. Thus
$$
                 c'_e=x,\qquad a_r<a'_e<b'_e<x .
$$
There is a uniform positive lower bound on $b_e-a_e$ on this
slice. Otherwise $s\to0$ and $b_e\to x$ by injectivity on $[0,x]$,
giving a forbidden lower approach there. Iteration increases
$b_e$ by at least this bound at each step. This proves there is
**no lower limit left of $p$**. The argument used neither a
preselected lower reverse limit nor a diagonal attachment through
the unknown small returns at $B=P$.

## 6. Which ends can remain

Use [the ordered closure argument](upper-carrier.md#2-close-opposite-edges-in-a-specified-order).
If a landing misses the entire opposing closure, close there
first by a short segment, then freeze that compact connected set
before taking a sufficiently late opposing visit. For distinct
landings away from the starts, the second closure is clear of
the frozen set. Along the boundary of the strip the upper edge
is ordered by **decreasing** second parameter.

Suppose there is any upper $E$ limit $w$. From $(b_0,c_0)$
use the fixed-$c_0$ leg to gap $\lambda$, move left to $b=0$
at this gap, change there to the gap of a late upper visit,
then move right to that visit. Take $\lambda\downarrow0$ along
the sequence. The forced $R$ connections reach their tops.
The first and low legs have incoming $C$ or are remote from
the confined cluster, the vertical is remote and the high leg
has the wrong lift for that cluster. The first leg remains
excluded by persistence and the vertical by support. Pass to
a limiting $b_r=v$ on one of the horizontal legs.

* On the low leg $v\le c_0$, so $v<e$ by deletion. On the high
  leg $v$ is outside the starting neighborhood. If $v>p$, it
  exceeds $d$. Close $D$ above first against $X$, whose height
  is bounded away from one. A later $X$ closes below near $v$.
  The bottom order $\ell,d,v$ followed by $D$ above alternates.
* In all remaining cases $v<e$. In $X$ this gives a lower
  landing at $v$ regardless of the diagonal gap end. Use $X$
  with its second attachment, at $p$, against $S$.
  Close $X$ below first, clear of $S$ by §5. A late $S$ can
  now close above since $b_e-a_e\to0$. The bottom order $v,e,p$
  followed by $S$ above alternates.

This excludes all upper $E$ limits without identifying any two
remote points or requiring a single reverse connection to work
at all scales.

Suppose now there is no upper $E$ at all. Let $t$ be the greatest
lower limit, which exists by compactness and satisfies $d<t\le m<1$.
Start as above, go up at $b=0$ to $1-\lambda$, across to $b=1$,
down to the low gap of a visit tending to $t$, and left to it.
The same exclusions apply, with both verticals forbidden. The
last leg also misses a confined cluster. Its side tends uniformly
to zero, whereas $|B|$ is bounded below since $b$ starts to the
right of the tip and stays away from it.

A low-left $D$ landing $v$ closes first against $S$ as before,
giving bottom order $v,e,d,t$. A high $D$ closes first by absence
of upper $S$, giving $e,d,t$ with $D$ above. A last-leg low
limit $v>t$ closes first by maximality, giving $e,d,t,v$. Each
order alternates. Since on the last leg $b_r\ge b_e\to t$, there
must be low $R$ visits with $b_r,a_r,c_r\to t$.

Apply [the strict reverse bound](upper-carrier.md#4-a-strict-barrier-and-the-final-disk)
to $X,D$ on **all** the row-connected compact sets reaching the
fixed top. Each second parameter on $X$ has a larger one on $D$
from the same triangle, or from the starting triangle on an added
segment. The fixed apex of $X$ at an exterior tangent disk has
a positive gap floor by its $270°$ reading. Thus the alternating
comparisons and positive-gap limit there give $c_r\le t$, since
a common positive pair gives a square. The oblique closure and a
later $X$ near $t$ exclude equality. Hence $c_r<t$ on all these
connections.

To transfer this strict bound to $E$, suppose $c_e=t$ at an
actual member. Take the fixed-$c_0$ and low-left legs to $b=0$,
increase $c$ to $t$ there, then at $c=t$ move right to $b_e$.
These are admissible since $0<t<1$. A confined connection cannot
meet this last leg since $t\notin W_E$ and the reverse top was
chosen inside that neighborhood. The first leg and the support
are excluded as before. Low-left hits for arbitrarily small
$\lambda$ would give the same impossible order $v,e,d,t$. Thus
there must be a top-reaching reverse connection with $c_r=t$,
contradicting the strict bound. By connectedness and the start,
$c_e<t$ everywhere.

Take any initial apex $a_0$ and maximize
$|\gamma(u)-\gamma(t)|$ on $[a_0,t]$. A maximizer $u<t$
occurs as an actual $E$ apex since the apex projection is connected
and accumulates at $t$. The whole arc $u<b_e\le y\le c_e<t$ is
in the disk about $\gamma(t)$ through that apex. Its directions
there lie in a semicircle, incompatible with $N_A=270°$ on
this same triangle.

This exhausts the possible ends. The outgoing-$B$ windows
used to isolate the seed in §3 have no further transport
requirement. The independent [two-window argument](probe-end.md)
for the upper left end remains available without the $X,S$
comparison.

## 7. Verification and review

[ProbePolygon](../SquarePeg/ProbePolygon.lean) checks the polygon,
the complementary connected test, folding, exclusion of a return
and the forced floor for explicit continuous residuals with
the wall signs and component restrictions in `Data`. Both zero
sets are tied to the actual diagonal. The file scales $w$ by
10000. [ProbeSeed](../SquarePeg/ProbeSeed.lean) proves compactness
and clipping, then `common_seed` and `nested` for the corresponding
sequence with fixed inner cuts, decreasing floors and fixed
boxed hit set. In the application the floors tend to zero.
The geometric isolation inputs, order transfer and assembly of
the subsequent detours on the Jordan curve are on paper. The
existing [reverse limit](../SquarePeg/ReverseLimit.lean) and
[side comparison](../SquarePeg/ProbePassage.lean) check conditional
implications with specified projection and test data.

Euclid proposed direct diagonal extraction. The lead combined
the two positive boxes by folding. Erdős independently checked
all three unfiltered boxes, the order bits, the signs, clipping
and the six upper possibilities. Euclid reran those checks and
accepted the qualification to the lower edge. Connector and
Ramanujan supplied the fixed-end detours and the single-level
iteration. The lead separated the two top choices in §4 and changed the complementary
side cut to $1.57$. Scale and Gauss checked this step independently,
including the order of the attachments.
This continues the team's batched review of
[upper clearance](upper-carrier.md#5-verification-and-review)
and [the side test](probe-end.md#5-verification-and-scope).
No unrestricted conclusion follows from the model enumeration.
