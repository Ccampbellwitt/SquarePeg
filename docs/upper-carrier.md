# Upper clearance for the original marked carrier

December 30, 2026

**Conditional paper theorem.** Use the positive limiting 216° starting
tip $P=\gamma(p)$, positive orientation and supporting cut of
[the marked continuation](side-passage.md) and
[the two projections](double-projection.md). Assume square exclusion,
the original marked initial degree and positive support, the collar
deletions and persistence there, and the signed projection and strip
transport of [the return calculation](return-classes.md) §§1–4.
Use only its starting calculation and transport, before any choice of
a shared return. The local interval inputs are for this starting model.
Take the initial side $d$ sufficiently small in the order below.

For **each** common positively supported seed at this $d$, write $I$
for the increasing union of its marked compact truncation components.
There is a $\delta>0$ such that the forward parameter gap from $B$ to
$C$ on $I$ satisfies
$$
                    h_i\le 1-\delta .
$$
The clearance can depend on the curve, cutoffs and seed. This
discharges the no-upper-carrier hypothesis in [the iteration](return-iteration.md)
at the paper level. For the upper probe alternative see [the subsequent comparison](probe-end.md).

## 1. Extract the exterior probe using only the side

Parameterize with period one, cut at a supporting mark $\gamma(0)$
and write $A=\gamma(a),B=\gamma(b),C=\gamma(c)$. All three families use
$$
 C-A=i(B-A),\qquad Q=B+C-A,\qquad s=|B-A|>0,\qquad c=b+h,\quad 0<h<1.
$$
Keep the carrier marker $X$ on the forward arc $BC$, in the open
segment $AQ$, with the original level and all
[carrier labels](double-projection.md#1-two-views-of-the-same-triangles).
Use [the distinguished exterior probe](exterior-probe.md#1-the-distinguished-cluster)
$E$ and [the reverse class](return-sides.md#1-a-compact-connection-for-each-comparison)
$R$. The lifts on connected continuations from the starting row are

| Family | Ordered lifts | In the supporting cut | Prediction $Q$ |
|---|---|---|---|
| $I$ | $b_i<c_i<a_i<b_i+1$ | $0<c_i<a_i<1$ | interior |
| $E$ | $a_e<b_e<c_e<a_e+1$ | $0<a_e<b_e<1$ | exterior |
| $R$ | $b_r<a_r<c_r<b_r+1$ | $0<b_r<a_r<1$ | interior |

The two parameters in the third column of each row avoid **every**
supporting mark. Their $405^\circ$ or $270^\circ$ observer
differences exceed the half-plane bound. Take a second supporting
mark at parameter $m\in(0,1)$ outside the starting window. The two
parameters start on the same side of $m$. Thus each of
$a_i-c_i,b_e-a_e,a_r-b_r$ is bounded above by $\max(m,1-m)<1$
and tends to zero as $s\to0$, also on varying connections. This
uses inverse continuity on the parameter circle. The first carrier
parameter $b_i$ may still be negative.

Use [the initial and remote exclusions](exterior-probe.md#2-the-two-compact-truncations).
The two slit barriers at the supporting cut use the $405^\circ$
observer $A_i$ or $B_e$. The clopen deletions at $P$, the capped
initial faces and the empty cap walls exclude shrinking limits of
$I,E$ throughout a fixed starting window. Neither exclusion needs
upper clearance for the diagonal of $I$. Choose the fixed cap tops
and uniform small-hit thresholds first, the comparison rectangles
next and the signed starting row well inside them. Choose the probe
cutoff $\sigma$, the local reading floors and then $d$ as in
[the cutoff construction](double-projection.md#7-choosing-the-cutoffs-without-extending-a-selected-piece).
They are small enough to retain the required passages to those tops.

For each fixed probe truncation at $0<\tau<\sigma$ take **only**
the side annulus for $(c_i,a_i)$ against $(a_e,b_e)$ in
[the reading argument](exterior-probe.md#3-reading-the-difference-without-a-finite-list-of-ends).
The upper row can clear the entire carrier component by the second
support estimate and the compact probe truncation by compactness.
Use the local raised floors and choose the remote floors sufficiently
low for this truncation. Choose the carrier truncation below the
positive physical minimum allowed by that annulus, then a clopen
selection in a sufficiently small neighborhood of its compact seed
component with positive initial degree $t_P$. Preserve clearance
and the local exclusions. A common side pair would put the carrier
prediction on the boundary. Thus the integer side reading $S'$ with
the actual marker weights is locally constant on the probe space.

By [the oriented product and the cluster comparison](double-projection.md#5-from-the-marked-family-to-two-integer-heights)
the total increment on this projection is $t_P$. The distinguished
exterior cluster lies before every carrier side position, the other
four after all of them. The first-hit comparisons through folds
therefore give $h_S$ on any passage through the distinguished
cluster and $h_S+t_P$ on every other exterior passage, where $h_S$
is the left reading on this annulus. No diagonal reading or comparison
of the two left readings is needed. A component joining the first to
another initial cluster would have passages to the comparison top
from both, contradicting this difference. The distinguished initial
degree is $+1$. Clopen separation and conservation now give a
component reaching the remote face for each $\tau$. The compact
nested seed argument of [§4](exterior-probe.md#4-one-probe-seed-at-all-cutoffs)
gives a single $E$ with arbitrarily small sides. No remote location
has been identified yet.

## 2. Close opposite edges in a specified order

In the strip $(v,H)=(\text{second parameter},\text{forward gap})$
use the following ordered pairs and their starting attachments
$$
 D=(b_i,c_i),\qquad T=(c_i,b_i+1),\qquad E_D=(b_e,c_e).
$$
Here and below the displayed pairs give the two parameters **before**
changing strip coordinates. The actual sets are pairwise disjoint.
The two forward diagonals have different labels. Reversing the
carrier diagonal predicts its missing $Q$, which is off the boundary.

Use one fixed compact starting passage in each seed union. At a
small carrier hit with $B,C$ incoming, $b_i=k<c_i=i_0<p$, attach
$D$ by increasing $b_i$ to $i_0$ at fixed $c_i$. At the same hit
attach $T$ to the top by decreasing $c_i$ to $k$ at fixed $b_i+1$.
At a distinguished probe hit with $C$ outgoing attach $E_D$ by
increasing $b_e$ to its $c_e=e_0>p$. Thus the starts are
$(i_0,0),(k+1,1),(e_0,0)$. Any interfering pair in these small
segments would have small side near $P$. Deletion and persistence
allow only lower hits of $I,E$ there, with $C$ incoming for $I$ and
outgoing for $E$. The $T$ attachment has $v>1$ and misses $D$ as
well. This verifies disjointness including the attachments.

We use planar alternation for compact connected sets in a strip.
For example $(v,H)\mapsto e^v(\cos\pi H,\sin\pi H)$ puts both
edges on a single line with the upper order reversed. If two
families approach alternating landings, first close one near its
landing **away from the closure of the whole other family**. Freeze
this compact connection. The other can now close if its landing
misses that fixed compact set. It suffices that the second landing
be absent from the first actual set and that the added first segment
stay away from it. See [the strip lemma](../SquarePeg/StripEnds.lean).
Interchanging these choices without a clearance test could fail.

Suppose $h_i\to1$ along an upper sequence with $c_i\to z$.
By the cut and starting exclusions $0<z<1$ and $z$ is outside
the starting window. Then $D$ approaches $(z,1)$ and $T$ approaches
$(z,0)$. In particular there is an actual hit with $b_i<0$.

1. $D$ closes first at $(z,1)$ against either $T$ or $E_D$.
   Both have $v\ge H$ since their first parameters are positive.
   Against $T$, if $z<p$ the bottom order would be $T_z,D_P$
   and the top order $D_z,T_P$, impossible. Thus $z>p$.
   Against $E_D$ this excludes any lower probe limit $t<p$ by
   the bottom order $E_t,D_P,E_P$ with $D$ going to the top.
2. If $E_D$ has an upper limit $(w+1,1)$, then $0<w<1$.
   Close it first against $D$, where $v\le1$. Any lower carrier
   limit $y>p$ would give the bottom order $D_P,E_P,D_y$,
   forbidden with $E_D$ going to the top.
3. Consequently if $w>p$, the same probe landing misses the
   closure of $T$. A sequence in $T$ there would give a lower
   carrier end at $w$, and the fixed $T$ attachment ends at
   $k+1<w+1$. Close $E_D$ first and then $T$ at $(z,0)$.
   The bottom order $E_P,T_z$ reverses the top order $T_P,E_w$.
   This excludes $w>p$ even when $w=z$.

Only $w<p$ is left for an upper probe. No splice of two remote
limiting sets is required.

## 3. Use the signed reverse mass on two remote paths

Fix the [comparison near the tip](return-classes.md#2-one-comparison-path-near-the-starting-tip)
from the actual carrier to the actual probe at fixed incoming $B$.
For $R$ with
$$
 N=(270,-45,-45),\qquad H=(-45,-270,-90)
$$
in degrees, the **whole** signed increment is $-1$. For every
new comparison between the same two unions in $(b,h)$ coordinates,
[strip transport](return-sides.md#1-a-compact-connection-for-each-comparison)
gives a compact connected set of genuine $R$ triangles meeting both
paths. Indeed, take a compact positive-gap rectangle containing both
paths and a compact truncation on each seed joining its endpoints.
The lifts agree on the starting row. If no component reached both
paths, a clopen selection isolating all starting hits from the new
path would give a jump potential constant along both truncations
and the new path. This would give initial increment zero.

For the two paths below all possible hits for late choices are
either at the opposite gap end or outside the starting window.
The compact connection therefore reaches the fixed collar top.
Otherwise the empty wall would confine it to the small starting
cap, where the two gap ends are separated. By
[deletion and persistence for the reverse class](return-sides.md#2-keeping-small-interfering-hits-in-the-model-cap)
each sufficiently small interfering hit in the window is in a
persistent cluster. The component through the hit up to the fixed
top must reach that top by compact clopen separation. In particular
every starting hit on such a connection is in the unique straddling
cluster with incoming $B$. We can take different compact connections
on different comparisons. The proof never assigns a nonzero index
to an individual component.

### Upper probe on the left

Fix an actual carrier member with $b_i=n<0$. If $w<p$ is an upper
probe limit, take late probe members with $b_e\to w$ and $h_e\to1$.
Go vertically at $n$ from the carrier to $h_e$, then horizontally to
$b_e$. Only the horizontal leg admits $R$ since $b_r>0$. Thus
$0<b_r\le b_e$, $h_r\to1$ and $a_r-b_r\to0$ by the second support.
On a subsequence $b_r\to u\in[0,w]$.

Compare $(b,a)$ on $I$ and $R$, using strip coordinates $(b,a-b)$.
The projections are disjoint since $A,B$ determine $C$ and the
cyclic orders differ. The [interval test](../tests/test_return_classes.py)
verifies strict margins. For all nine carrier clusters $B$ is
incoming and $|A-P|<0.54|B-P|$. For all four reverse clusters $A$
is outgoing and if $B$ is incoming then $|A-P|>0.8|B-P|$.
Any interfering hit in a sufficiently small rectangle gives a small
side and a nearby $C$ by the triangle equation. The cap arguments
above apply uniformly to these hits.

Take the first outward hits of radius $r$ on incoming $B$ and
$0.8r$ on both arms for $A$, well outside the starting comparison
and well inside the small-hit thresholds. The starting passages to
the fixed tops must exit the rectangles.

* The carrier exits at the incoming $B$ cut, since $|B-P|\le r$
  excludes both $A$ edges. Decrease $a$ to $b$ at fixed $b$.
  The possible outgoing part is below the outgoing $A$ cut and
  violates the reverse lower ratio. The rest has no outgoing $A$.
* The straddling reverse passage exits at the outgoing $A$ cut
  with $b$ strictly after the incoming $B$ cut. Increase $b$ to $a$
  at fixed $a$. The incoming part has $|B-P|\le r$, impossible
  for the carrier at this $A$ radius. The rest has no incoming $B$.

These disjoint attachments have fixed landings $\ell<p<d_R$.
At $n<0$ decrease $a_i$ to $n$. This misses all reverse connections
and their attachments by positivity. Freeze this compact carrier.
A sufficiently late reverse connection can close near $u$ off it.
The boundary order $n<u<\ell<d_R$ contradicts alternation even at
$u=0$. This excludes every upper probe limit under the proposed
upper carrier escape.

### Last lower probe limit

The probe has shrinking visits by §1. Its lower limits form a
nonempty compact set by compactness of the parameter circle and
the exclusions near the cut. By §2 its maximum $t$ satisfies
$p<t<1$. In the $(a,c)$ strip an upper probe approach would imply
$s\to0$, hence $b_e-a_e\to0$ and $h_e\to1$, already excluded.
Lower approaches in this strip and on the diagonal have the same
limits by the same estimate.

Take late lower probe members at $t$. At the fixed $n$ go to
$h=1-\epsilon$ with $\epsilon\downarrow0$, across to $b=1$,
down to $h_e$ and then left to $b_e$. Both vertical legs miss
$R$. High horizontal hits on a subsequence give $c_r-a_r\to1$.
Low horizontal hits on a subsequence give $c_r-a_r\to0$ and a
limit $v\in[t,1]$ of $b_r$ and $c_r$. In the $(a,c)$ projection
the [starting attachments](return-iteration.md#1-two-orders-at-the-starting-tip)
are in order $E_P,R_P$. An upper reverse landing misses the entire
probe closure. A lower reverse landing at $v>t$ also misses it by
maximality, including $v=1$. Close such a reverse connection first,
then a late probe at $t$. Both orders are alternating, with
$E_P,R_P,E_t$ below and the reverse going above or landing still
farther right below. Thus there are lower reverse visits at $t$.
They give the same limit in $(b,a)$ and $(b,c)$ on the **same**
reverse connections.

## 4. A strict barrier and the final disk

Use [the two reverse sides](return-sides.md#3-two-disjoint-starting-attachments)
$L=(b_r,a_r)$ and $D'=(a_r,c_r)$ on these top-reaching connections,
in strip coordinates $(v,H)$. A shared positive gap would complete
a square. Their starts satisfy $\ell'<p<d'<t$. The first is the
fixed incoming $B$ of the starting row and the other the outgoing
$A$ cut of that construction. Each second coordinate of $L$ has
a larger one in $D'$, by the same tuple for actual hits and by
the corresponding starting tuple on the added $L$ segment.

If $D'$ reached a second coordinate $v>t$, it would pass a fixed
$x\in(t,v)$ admitting an exterior tangent disk. Apply
[the two alternating comparisons](return-sides.md#4-two-alternating-comparisons)
at this $x$. For clarity, to replace an $L$ hit, maximize its
second coordinate on its compact connection. Take a $D'$ hit still
farther right, which can close clear of this compact $L$ set.
Closing the original $L$ at $x$ now forces a strictly smaller
$D'$ gap at $x$. In the other direction freeze the $D'$ connection
and use an $L$ closure near $t$. Closing $D'$ at $x$ forces a
strictly smaller $L$ gap. Starting segments are remote. The common
infimum is positive because the $L$ apex at $x$ sees a $270^\circ$
turn, impossible at arbitrarily small side in the local sector
given by the exterior disk. It is below one since the two sets have
actual hits. This gives a common limiting pair of distinct boundary
points, with both completions on the curve by closedness, a square.

Thus $c_r\le t$ throughout and all second coordinates of $L$ are
strictly below $t$. For equality in $D'$ close a test point
$(v,H)$ with $v\ge t$ obliquely to $(v+1,0)$. The segment misses
the entire earlier family $L$ by second coordinate. Freeze this
compact connection. A late $L$ closure near $t$ misses it, and
$\ell'<d'<t<v+1$ is alternating. Hence **$c_r<t$**.
Repeat this strict barrier using $(b,c)$, now with starting order
$R_P,E_P$ from [the first-hit rectangles](return-iteration.md#1-two-orders-at-the-starting-tip).
All actual reverse second coordinates are the same $c_r$, and the
new starting segments are remote. This gives **$c_e<t$** on $E$.

Finally $0<a_e<b_e<c_e<t$. The connected set of apex parameters
contains an initial $a_0$ and accumulates at $t$. Maximize
$|\gamma(x)-\gamma(t)|$ on $[a_0,t]$. A maximizer $x<t$ exists
by injectivity and occurs as an actual apex parameter. On that
very probe the arc $B\to C$ is in the closed disk about $\gamma(t)$
with $A=\gamma(x)$ on its boundary. All its directions at $A$ lie
in one semicircle, contradicting the continuous lifted turn of
magnitude $270^\circ$. This ends the contradiction. The closure
of the bounded carrier strip projection is compact, so absence
of accumulation at height one gives the claimed clearance.

## 5. Verification and review

[StripEnds](../SquarePeg/StripEnds.lean) proves ordered compact
closings and alternation. [UpperCarrier](../SquarePeg/UpperCarrier.lean)
checks the three diagonal comparisons, the contradiction at a
negative first parameter, the last-limit comparison and strict
barrier. [ReverseLimit](../SquarePeg/ReverseLimit.lean) checks
the reverse gap argument, semicircle obstruction and the assembly
in `UpperCarrier.no_upper` and `UpperCarrier.upper_clearance`.
The hypotheses `Diagonals` and `ComparisonData` describe attached
projections, windows, closure relations and the outcomes of the
two signed transports. They include gap protection, separation at
positive gap and the actual continuous turn. Constructing these
inputs on the Jordan curve, including the extraction in §1, is
paper work. In particular the formal theorem alone supplies no
comparison diagram for an arbitrary curve.

Connector proposed the side reading and the reversed diagonal.
Scale supplied the first-mark comparison. The lead used consecutive
clearances and the maximum lower limit, and formalized the deductions.
Erdős independently checked the comparison order, the sign of the
transport, the endpoint cases and the interval bounds. The original
degree and collar inputs remain separate obligations. Degree, Turn,
Cusp and Euclid examined additional probe comparisons. Gauss and
Ramanujan tested alternative topological and area arguments. The
proposed iteration ordering two later chord marks failed a lifted
angle check. Further probe arguments require their own hypotheses
and review. C4 and ROOT remain open.
