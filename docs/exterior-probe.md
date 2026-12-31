# One exterior probe and the ends of the original marked family

December 30, 2026

**Conditional paper result.** Use a positive limiting 216° tip $P$, a
fixed supporting cut, and the sufficiently small initial side $d$ of
[the marked continuation](side-passage.md). Assume the curve has no
inscribed square. This last hypothesis also keeps an auxiliary triangle's
predicted corner off the boundary. We use the model, collar and degree
results of [the two projections](double-projection.md), in particular
the signed comparisons through folds in §§4–7 there.

For a common positively supported carrier seed, let $\mathcal S$ be the
increasing union of its compact components at positive truncations. Let
$L(\mathcal S)$ be the set of all boundary limits at side tending to
zero in this union. Call a sequence **upper** if its forward diagonal
parameter gap from $B$ to $C$ tends to one, and **lower** if that gap
tends to zero. For either kind of triangle the gap is measured on the
positively oriented parameter circle.

* An upper shrinking sequence on the original carrier, on passage to
  a convergent subsequence, requires all 360° of limiting directions
  at its limit. This follows from the earlier local order exclusion.
* If at least one common carrier seed has no upper shrinking sequence,
  there is a **single seed of an exterior probe** in a specified
  initial cluster, on components reaching arbitrarily small sides
  away from $P$. Every upper shrinking limit of this probe has all
  360° of limiting directions.
* Every **lower** shrinking limit of that probe belongs to
  $L(\mathcal S)$ for **every** common carrier seed at this $d$ having
  no upper shrinking sequence. In particular if all these ends leave
  some open gap, the probe and the original carrier have a common
  shrinking point. In this last assertion one must exclude full
  directions at probe ends as well as carrier ends.

This gives a second triangle family on the same curve under the
no-square hypothesis. The two families can approach a common point
at different rates. They have opposite interior and exterior
predictions. Their side ranges overlap. Coincidence of the ordered pair of
boundary points at positive side remains open.

## 1. The distinguished cluster

Write $a,b,c$ for parameters in the supporting cut and $A,B,C$ for
the corresponding points. On both families use
$$
 C-A=i(B-A),\qquad Q=B+C-A,\qquad s=|B-A|.
$$
Use the [original labels](double-projection.md#1-two-views-of-the-same-triangles)
on carriers, including $X$, the marker equation and $c<a$. A probe
has cyclic order $A,B,C$, $a<b$, and the three opposite windings
$n=(-1,1,0)$. Restrict probes further to $Q$ **exterior**. This
restriction is clopen among the positive-side solutions under square
exclusion. The probe turn at $B$ from $C$ to $A$ is 405° and at $A$
from $C$ to $B$ is 270°. Both $A,B$ avoid the support cut.

The diagonal projection in each case is $(B,C)$, predicting $A$.
In the side projection the carrier uses $(C,A)$ predicting $B$,
the probe $(A,B)$ predicting $C$. The two diagonal images are
disjoint by the labels. A common side pair would put the predicted
carrier corner on the boundary. Indeed at a common pair $(U,V)$
the third probe point is $U+i(V-U)$, the carrier prediction.

For signed radial coordinates $x,y,z$ at $A,B,C$ of a normalized
exact model, the side row positions are $z/(x-z)$ for the carrier
and $x/(y-x)$ for the probe. Here are the five exterior probes
in side order. Positions are enclosed in open intervals, and the comparisons use
separated intervals in the [model check](../tests/test_double_projection.py).

| Probe side position | Sign |
|---:|---:|
| $(-4.589,-4.588)$ | $+1$ |
| $(-0.591,-0.590)$ | $+1$ |
| $(-0.490,-0.489)$ | $-1$ |
| $(2.036,2.037)$ | $+1$ |
| $(7.865,7.866)$ | $-1$ |

All are lower and follow every carrier in diagonal order. The nine
carrier side positions are strictly between $-2.132$ and $-0.664$.
Write $E$ for the first probe cluster. Thus $E$ precedes every
carrier in side order, while every other exterior probe follows
them all. One can obtain the sublist by keeping the exterior flag
in the model enumeration before any interior winding test at $Q$.
This separation is stronger than the prefix sum alone.

By [cap straightening and cluster persistence](double-projection.md#4-what-a-persistent-small-end-looks-like)
the signed degree of the $E$ cluster on every sufficiently small
fixed capped side is $+1$. The isolating normalized neighborhoods
are disjoint throughout the sector isotopy after making the allowed
errors small. The sign of the fourth point is protected by the
model contact margin. The degree counts the whole selected part
of the cluster. Individual folded roots need not persist.

## 2. The two compact truncations

For the carrier take the original clopen selections of single
truncations, with the initial degree on the capped slice at $d$.
No carrier cutoff at another singularity is introduced. The
following details are important because other ends need not have
model neighborhoods.

First, neither family can approach the supporting cut on shrinking
crossings to a fixed larger side. Use the exterior segment there and
[the two barriers beside it](side-access.md#1-a-straight-exterior-segment-at-one-point)
with the 405° turn. Its observer is $A$ for the carrier and $B$ for
the probe. For the latter the endpoints $C,A$ are at distances
$\sqrt2s,s$ from $B$, and their short disk path has diameter tending
uniformly to zero. Thus the same argument applies. In detail, at
a fixed sufficiently small top the possible observers form a compact
set missing the cut. Take the two barriers inside its complement.
The component through a low point inside the barriers in the closed
sublevel must reach the top by compact clopen separation. Its
observer cannot cross either barrier, a contradiction.

Consequently a carrier upper sequence could only accumulate away
from the supporting cut. There it has local order $C<A<B$. Trap
the connected crossings from these low configurations to a fixed
small top by two nearby exterior tangent marks and the 405° test.
A gap larger than 45° is excluded by [nearest-point winding](nearest-winding.md),
and [the reverse order argument](diagonal-fibers.md#4-excluding-the-order-c-a-b-for-every-positive-gap)
excludes this order for every remaining positive gap. Therefore an
upper carrier limit requires all directions. Below we use a carrier
with **no upper shrinking sequence**. Its side gaps also cannot
approach one at small side because $c<a$ and the cut is excluded.
Both projections have a uniformly clear upper row on this union.
Indeed an approach to the upper edge forces $s\to0$ by uniform
continuity and the fixed length ratios.

At $P$ use precisely the [local cutoff construction](double-projection.md#7-choosing-the-cutoffs-without-extending-a-selected-piece),
steps 1–3, for carriers and exterior probes. In particular choose
the carrier and probe collars and the clopen deletions outside the
caps before $d$. For the probe this deletes the small configurations
with $B$ in the prescribed open arc about $P$ and $|B-P|>200s$.
The extremal barriers and empty wall justify clopenness also for
exterior probes. Choose a comparison top in the probe collar, the
first-hit rectangles for its finitely many persistent clusters,
and a sufficiently small fixed probe side $\sigma$ below that top.
Remove $s<\sigma$ in the probe cap at $P$. Take the local reading
floors below the comparison path floors and below the retained
probe gaps in the smaller window. Taper them inside the deletion
neighborhoods. Finally choose $d$ small enough that the carrier
seed lies below those local floors. The carrier seed and all its
initial clusters are strictly inside the window, away from its edges.

Let $\mathcal P_\tau$ be the resulting compact exterior probe space
with the additional restriction $s\ge\tau$, $0<\tau<\sigma$. Its
only faces are the capped face at $\sigma$ and the remote face at
$\tau$. There are no lateral faces at the cap wall, clopen deletion
or supporting cut. A shrinking sequence in the retained probes
stays away from a fixed neighborhood of $P$. The same holds for
the original carrier union by the initial cutoff and local deletion.
All constructions of $\mathcal P_\tau$ are independent of the
clopen carrier selections.

## 3. Reading the difference without a finite list of ends

Fix $\tau$. Outside the raised windows choose positive lower floors
small enough to include the entire probe projection on each
annulus. Use a clear upper row there high enough to include it also.
This is possible by compactness of $\mathcal P_\tau$ and the carrier
upper clearance in §2. In a sequence $\tau_j\downarrow0$ take the
remote lower floors tending to zero and the upper rows tending to
one. The raised portion and its taper can be kept in the fixed
neighborhood of $P$ free of remote shrinking limits, with closures
strictly inside that neighborhood.

Only now take an original carrier cutoff $e$ below the minimum
physical carrier side allowed by either annulus. This minimum is
positive by injectivity on pairs with gaps in a compact subinterval
of $(0,1)$. Take the compact component at that truncation of the
prescribed common seed, and a clopen selection $U$ in its neighborhood
with positive original initial degree $t_P$. Require the upper row
clearance and the initial exclusions from §2 on $U$. This is
possible by compactness and positive support, with arbitrarily
small slack in the neighborhood. Along $\tau_j$ require in addition
that $U_j$ be within parameter distance $1/j$ of its component in
the marked ambient space. Thus any limit from $U_j$ with $s\to0$
belongs to $L(\mathcal S)$. The coefficients and $t_P$ may vary
with $j$.

Use [the two integer heights](double-projection.md#5-from-the-marked-family-to-two-integer-heights)
with the signed multiplicity of the actual marker fibers of $U$.
Denote the diagonal and side readings by $D,S'$ and their difference
on probes by $w=D-S'$. Both projected band maps can be taken clear
of the probes and of the vertical lines at the support cut. They
have lifts normalized to zero on the clear upper rows. The probe
readings are locally constant. The marker multiplicity is preserved
under the change of projection by the oriented product formula in
the same reference.

**Comparison away from the ends.** Suppose a sequence of lower
probes in $\mathcal P_{\tau_j}$ shrinks at $T$ outside
$L(\mathcal S)\cup\{P\}$, away from the supporting cut and from the
raised floors. Then $w=0$ eventually. The following argument also
compares the heights on a common clear left edge of the $P$ window.
It replaces a sum over a presumed finite list of earlier tips.

Write $v_D,v_S$ for the second coordinates of the two probe pairs,
both tending to the parameter of $T$. On either vertical line from
the clear upper row down to the probe, the reading is the carrier
degree with scalar test $v-v_D$ or $v-v_S$, respectively, and
inside-positive residual $F$ first. Indeed in the oriented coordinates
$(v,h)$, the determinant sign for $(F,v-v_0)$ is the sign of
$-F_h$, the direction along the descending vertical line. For
continuous data the same formula follows by the one-dimensional
degree of the residual on the isolating vertical intervals, or by
eliminating the coordinate $v$ and reversing the order of the two
target coordinates. The integer coefficient on each part is the
original signed marker multiplicity.

For all large $j$ this vertical test sees **all** selected hits at
its specified second coordinate. A missing hit below the probe
would have gap tending to zero at $T$ and hence side tending to
zero there. A missing hit above is excluded by the upper clearance.
Now interpolate the second test on the physical carrier triangles,
using linear parameters in the supporting cut,
$$
 (1-u)(c-v_D)+u(a-v_S),\qquad 0\le u\le1 .
$$
For sufficiently large $j$ there are no zeros on either end face.
The initial face is localized at $P$ away from these remote parameters.
At the low face, $a,c$ are close in linear parameters since the
support cut is excluded, and any limit at shrinking side belongs to
$L(\mathcal S)$. A zero would force that limit to be $T$.
The same compact isolation and oriented change of omitted variable
as in [the projection comparison](double-projection.md#5-from-the-marked-family-to-two-integer-heights)
apply with this scalar in place of the side test. In particular one
can use the physical complex equation $C-A-i(B-A)=0$ and put the
scalar last. Eliminating $A$ or $B$ costs the same sign. No
boundary in the homotopy comes from a marker, since the clopen
selection keeps the original fibers and the marker cannot leave
through $A,Q,B,C$ at positive side. Thus the two degrees agree.

At the left edge of the initial window take the two second coordinates
equal to that edge and the evaluation gaps sufficiently small.
The edge is inside the local deletion neighborhood, outside the
initial face and separated from $L(\mathcal S)$. No carrier hits are
lost below those gaps by the local empty-edge condition. The same
vertical proof gives a common integer $h$ there. These exclusions can
be imposed directly in choosing $U$ since the initial cap and the
carrier low face are uniformly separated from the edge. The value
of $h$ need not be zero.

**Reading a passage through the initial collar.** On a connected
probe set crossing from the capped $\sigma$ face to the comparison
top inside one cluster the readings are
$$
 \begin{array}{c|cc}
  & D & S'\\ \hline
 E & h+t_P & h\\
 \text{other exterior clusters} & h+t_P & h+t_P .
 \end{array}
$$
Indeed decompose the increments over the window by carrier cluster.
In each projection their total is $t_P$ by the marked product and
change of slice. Use the [first-hit rectangles](double-projection.md#6-reading-a-folded-cluster)
to compare each summand with the connected probe crossing. Strict
separation of the side positions in §1 places the entire increment
on the indicated side. Constant readings on the crossing permit
different witnesses for different clusters. Nonpersistent clusters
cannot cross to the fixed comparison top by the choice of $\sigma$.
In particular this calculation uses no monotonicity of radius
along a folded arm.

## 4. One probe seed at all cutoffs

At a fixed $\tau$ the first cluster on the capped face is a compact
clopen part $E_\sigma$ of that face, of degree $+1$. No component of
$\mathcal P_\tau$ meeting $E_\sigma$ can meet another cluster on
that face. Such a component would have to reach the comparison top
from both clusters, since the closed collar below that top has
disjoint clusters and no lateral exits. More explicitly, take the
component through either face point within the closed collar up
to the comparison top. If it missed the top, compact clopen
separation there from the top would disconnect the original
component. The two resulting passages would assign $w=t_P>0$
and $w=0$ to the same component.

Consequently some component through $E_\sigma$ reaches the remote
face. Otherwise compact clopen separation in $\mathcal P_\tau$
isolates the entire $E_\sigma$ from that face and the other initial
clusters. Its signed degree would be zero by conservation in the
side variable, contrary to $+1$. This argument needs exteriority
to persist, ensured by the no-square assumption.

Take $\tau_j\downarrow0$. The compact subsets of $E_\sigma$
whose components reach the respective remote faces are nonempty
and decreasing. Compactness follows, for example, by taking
Hausdorff limits of compact connected sets meeting the closed
faces. For nesting take the component through the seed in the
larger-side truncation of a deeper crossing. It reaches the higher
remote face by the same clopen argument. Choose a single probe
seed in the intersection and take the increasing union of its
components. Each component reaches the comparison top from
$E_\sigma$, so on the entire component $w=t_P$ at that cutoff.

The seed choice used just one reference carrier with upper
clearance. For **any other** common carrier seed with upper
clearance, repeat §3 with its own clopen pieces, floors and
coefficients, keeping the same $\mathcal P_{\tau_j}$ and the
same probe seed. The passage from $E_\sigma$ gives $w=t_P>0$
on the very same probe component for this new choice also.
This uses the fixed local windows at $P$, chosen before $d$.
Every sequence in the probe union shrinking at a lower end
can be considered on arbitrarily deep truncations containing its
terms. Section 3 would give $w=0$ if the limit were outside the
chosen carrier's limit set. This proves the intersection assertion
without requiring a simultaneous choice of clopen neighborhoods
for different carriers.

## 5. An upper probe cannot return at a positive gap

Suppose the selected probe has an upper shrinking limit $Z$ with
a positive gap. Trap the crossings from low points to a sufficiently
small fixed side by exterior tangencies at the two ends of a local
chart, using the 405° turn at $B$. The supporting cut and $P$ were
already excluded. The local order is $C<A<B$, since $a<b$ and
the forward diagonal gap tends to one. All three points stay
local on the trapped pieces by taking the chart and top small.

An exterior subsector gives an exterior ray, excluded by §2.
Otherwise use a strictly interior subsector and the earlier and
later lift comparison at $Z$ from [the crosscut argument](nearest-winding.md#1-trapping-and-the-middle-mark).
At $A=Z$ the earlier $C$ has higher reading than the later $B$.
This contradicts $\Theta_A(B)-\Theta_A(C)=270$. It also excludes
the equality at all positive-side limits in the closed chart.
The $A$ projections therefore cover every sufficiently near fixed
mark on one punctured arm after passing to a subsequence. Indeed
$A$ cannot cross $Z$, tends to $Z$ at the low end, and stays
uniformly away from $Z$ at the fixed top by compactness.

Use now a nearest mark on that arm, as in [the nearest-center
construction](nearest-winding.md#2-placing-an-interior-center-for-the-swept-arm).
Only a narrow subsector adjacent to the assigned gap edge is
needed. At the nearest mark the open tangent disk and that free
sector supply an interior sector of positive width to a uniform
local radius [as in the moving-sector estimate](diagonal-fibers.md#3-moving-the-interior-sector).
For a wide gap take the center ray and sector within 20° of
the assigned edge, leaving a strict margin on either side of
the sector. Initial displacements into this sector enter the
disk. For longer displacements the sum with the edge vector
lies in a closed subsector of the original gap. This uses only
the chosen edge even for a singleton limiting direction.
Choose the chart and top within the corresponding uniform
local bounds on both arms. At this swept nearest $A$ the
earlier $C$ must again read above the later $B$, the same
contradiction. This proves the assertion about upper limits.

## Scope

The result uses the original marked degree and the continuation
to arbitrarily low sides. A local branch of positive degree alone
does not provide the second family. Even at a common lower end,
the two approaching sequences can collapse. To force a square
by comparing the side projections one still needs coincidence at
**positive** gap, or another argument excluding the paired return.
The model assumptions, annulus construction, application to Jordan
curves and degree comparisons are paper steps. No formalization of
the full argument or unrestricted square theorem is claimed.

**Subsequent conditional result.** [Removing original carrier upper clearance](carrier-upper.md) constructs the distinguished probe from the side reading alone and excludes both probe escape modes even when the original carrier has an upper sequence. The positive starting model and original geometric degree are still inputs; the unrestricted theorem is open.
