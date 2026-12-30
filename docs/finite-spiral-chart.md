# One finite 216° chart with an arbitrary core

December 30, 2026

**Conditional paper theorem.** Define
$$
 g(t)=|t|\exp\left(i\frac{6\pi}5{\bf1}_{t<0}-2\pi i\log_2|t|\right)
 \quad(0<|t|\le1),\qquad g(0)=0 .
$$
There is an $\varepsilon>0$ with the following property. In coordinates
given by an orientation-preserving similarity, suppose a positively
oriented Jordan curve contains an arc $\lambda:[-1,1]\to\mathbb C$,
in traversal order, with
$$
             \sup_t|\lambda(t)-g(t)|<\varepsilon .
$$
Suppose the complementary arc misses $B(0,1/2)$. Then the curve
inscribes a nondegenerate square. In fact a square can be taken with
one vertex in the open component of the nonsupporting part of the
curve containing $\lambda(0)$, at which two of the other vertices have an
absolute lifted angular difference of at least $270°$. Call this a
**tagged square**. The same assertion holds for any fixed complementary
clearance in $(0,1)$ with an adjusted $\varepsilon$.

The error is absolute on this one rescaled arc. Below the error scale,
even a smooth replacement of the tip or a highly folded central arc is
allowed. The proof uses the [two diagonal tests](direct-probe.md)
at fixed scales. It replaces the limiting-tip persistence inputs by
uniform convergence on the parameter interval, exterior tangent disks
and exclusions at one positive side. It gives no numerical value of
$\varepsilon$ or uniform lower bound on the final side, and gives no
reason why a general Jordan curve should contain this particular chart.

## 1. Local data on a countersequence

Suppose there are examples without a tagged square, with errors
tending to zero. The convex hull of four fixed model points in
successive quarter-turn directions contains a disk about zero. This
remains true on all late arcs. Hence a fixed central interval of
parameters lies in a single open nonsupporting component $W$. There
are at least three distinct supporting points. Cut the curve at one of
them off the closure of $W$ and use period one, so $W=(q,m)$ with
$0<q<p=1/2<m<1$. Keep $\gamma(p+t)=\lambda(t)$ for all sufficiently
small $|t|$ in a fixed interval, using any increasing extension outside.
The other parts of the curve miss a smaller fixed disk by the given
clearance and $|g(t)|=|t|$. The cuts and $q,m$ need only work on the
one curve being used.

Write $c=b+h$, $0<h<1$, $B=\gamma(b)$ and $C=\gamma(c)$. Test the
same predictions
$$
 A=B+\tfrac{1+i}2(C-B),\qquad Q=B+C-A,\qquad
 s=|C-B|/\sqrt2 .
$$
Use inside-positive signed distances $F_A,F_Q$. At an $A$ hit,
$C-A=i(B-A)$, and at a $Q$ hit, $B-Q=i(C-Q)$. Use the
[angle readings](return-classes.md#1-which-indices-are-compared)
$N,H$ at $(A,B,C)$ and the analogous readings at $(J,C,B)$ for
$J=Q$. The three selected classes are as follows.

| Class | Contact and order | Other corner | Readings in degrees |
|---|---|---|---|
| $E$ | $A$, cyclic $A,B,C$ | $Q$ exterior | $N=(270,-405,-45)$ |
| $Y_-$ | $J$, outside the forward arc $BC$ | $A$ exterior | $N=(-90,-45,315)$ |
| $R$ | $A$, on the forward arc $BC$ | $Q$ interior | $N=(270,-45,-45)$ and $H=(-45,-270,-90)$ |

Each row has a turn of magnitude at least $270°$ between **actual**
vertices at an observer in $W$ at its starting hit. On any connected
set of contacts through it, retain the order and $N$ by distinctness,
continuity and the fixed angular residues. A supporting observer
has range at most $180°$. The indicated observer therefore stays
in $W$. Meeting the other zero set would give a tagged square. The
sign is thus fixed, and on $R$ so is $H$, which keeps $B$ in $W$ too.
These arguments apply to compact positive-gap regions and to arbitrary
unions of connections through the specified hits. They make no
disjointness assertion for unselected zero sets.

**Convergence at a fixed positive scale.** Close the model by the
positive circular arc at radius one. On a sufficiently small fixed
disk, distances to the boundary converge uniformly since nearer points
are on the local trace. The inside of the model is the sector from
$0°$ to $216°$ after untwisting. For any two fixed points off the
trace in this small disk, the difference of their winding numbers
eventually agrees with the model. Indeed the straight homotopy of
the two parametrized local arcs misses both points. With the short
endpoint segments included, the remaining difference of the cycles
is supported outside the disk. Test one interior and one exterior
point to fix the absolute values, which are zero or one. Uniform
convergence of the signed distances follows by compactness, or
equicontinuity since each is 1-Lipschitz.

For converging triangles in a fixed compact range of positive sizes,
the [model enumeration](double-projection.md#2-the-finite-local-calculation)
and [lost-mark exclusions](ordered-observers.md)
keep every limiting boundary vertex off zero. For the readings used
here, join the limiting targets in the closed model sector by a path
missing the observer, with open part interior. Do this inside a
slightly larger fixed disk using the untwisted sector. At boundary
targets use small transverse end segments. The compact middle path
remains interior for all late curves. From it follow each transverse
segment to the first actual boundary hit, which exists by the opposite
side signs. Join that hit to the desired boundary target on the local
parameter interval. Its diameter becomes arbitrarily small as the
endpoint neighborhoods shrink, by uniform parametrized convergence
and model injectivity. At an interior target a short interior segment
suffices. Each small end path lies in a ball missing the observer, so
its angular increment is small even under repeated folds. Thus the
lifted differences converge, and their discrete residues give eventual
equality. This proof needs no convergence of tangents.

## 2. Excluding small sides in selected parts of the chart

Take a fixed $r>0$ so small that a mark within $10r$ of $p$ in
parameter, together with all vertices used in the finite row and
attachment tests below, is well inside the local comparison disk.
Here and below the distance of a local parameter from $p$ tends to
the corresponding model radius. If two such local marks specify a
triangle in a comparison, the third is local by its formula and
clearance. If only one local mark is specified, the same holds when
$s$ is small. These uses involve fixed multiples of $r$ only.

Choose four cuts tending to $p\pm .1r$ and $p\pm10r$. At each
model point take an exterior center sufficiently close on the smooth
normal so that its unique nearest boundary point is that point.
Nearest actual points then converge to it. Their open exterior disks
have radii bounded below.

Here a uniform cut bound is essential. No turn of at least $270°$
in magnitude can occur at these observers between targets of the
closed domain both sufficiently near the observer, uniformly for
late curves. Otherwise pass to a subsequence with both distances
tending to zero. Join each target to a nearest boundary point by a
segment in the closed domain, then the two boundary points by the
short local arc. Its diameter tends to zero by parametrized
convergence and isolation. To avoid the observer push the open
part of this path slightly into the domain, fixing the endpoints.
On each curve separately this follows by pulling back to the closed
unit disk and multiplying the path by a continuous factor equal to
one at its ends and slightly smaller inside. Choose the change so
that the new diameter still tends to zero. The exterior disk confines
these directions to an angular interval of width $180°+o(1)$,
a contradiction.

Choose a fixed $\eta>0$ much smaller than $r$, below the uniform cut
thresholds and below the positive side minima of the starting boxes
and reverse row in §3. The minima exist on compact model intervals
away from coincident parameters. At $s=\eta$ with a marked parameter
between the two outer cuts, all actual marks are local. Each limiting
actual radius is $<11\eta$ by
[the interval check](../tests/test_finite_spiral.py). Take
$11\eta<.04r$, so that on late curves all three parameter
displacements are less than $.05r$ at this side. At this point fix
**one** sufficiently late member so that all the fixed-scale strict
tests below hold. No later argument sends $\eta$ or $r$ to zero.

* **Annuli.** On either arm take the interval between its two cuts.
  The part where $B$ is there and $s<\eta$ is clopen in each of
  the stated classes. At the lateral cuts the large reading at $B$
  is impossible, and at $s=\eta$ the mark is too central. For $R$
  the cut bound applies to the closed-domain target $Q$. Thus these
  small sides are excluded on connections through the starting tests.
  The same holds if **any** mark has displacement in $[.4r,4r]$,
  since at a sufficiently small side all vertices are near it and
  $B$ is then in an annulus. This last use only needs the triangle
  inequalities, clearance and the fixed-chart radial error.
* **Reverse upper end.** On $R$ also take $B$ between the two outer
  cuts, $s<\eta$ and $h>1/2$. This is clopen. At $s=\eta$
  every model $R$ has ordinary lower order, and at $h=1/2$ the
  two acute marks cannot both be local. This excludes shrinking
  upper limits in the open central interval, even though lower
  returns in the core are still possible.

## 3. Force a probe, then a reverse contact

Use [the notched polygon](direct-probe.md#2-a-polygon-in-the-diagonal-strip)
with $\alpha=p-.52r$, $\beta=p+r$, and $w=(b-p)/r$, now in
**parameter** units. The inequalities are
$$
 0\le b\le1,\qquad \delta\le h\le1-\delta,\qquad
 b\le\alpha\quad\text{or}\quad c\ge\beta .
$$
Only the floor $\delta$ tends to zero. The two inner edges have
$b=\alpha$ or $c=\beta$, and we denote the latter by $K$.

**Probe deletion.** On $E$ in this polygon the part with $B$ between
the outer cuts and $s<\eta$ is clopen for **both** gap ends at once.
The $405°$ reading excludes the lateral cuts. At $s=\eta$, the
[complete table](../tests/test_probe_polygon.py) gives the ordinary
lower order $a<b<c$ on the local chart. In particular $c$ is near
$p$, with no added period. Then $b>\alpha$ and $c<\beta$ by the
$.05r$ bound. This violates the polygon inequality. Hence a component
through the designated box has $s>\eta$ whenever $B$ is between the
outer cuts. Every shrinking limit of such components is outside the
open interval between those cuts.

The [three windows and signs](direct-probe.md#2-a-polygon-in-the-diagonal-strip)
on $K$ apply by fixed-scale convergence. Their hits have their
assigned labels immediately. The following verifies all component
isolation needed by the [two jumps](direct-probe.md#3-two-jumps-and-one-common-seed).

1. A $Q$ component through either positive window retains $Y_-$.
   On $K$ the fixed $C$ excludes small returns by the outgoing
   annulus. The three lower model possibilities give just the two
   windows since the negative one lies below $-.52$. Thus the fold
   $\min(w,1.2027-w)$ still isolates both windows.
2. An $A$ component through $-.5127<w<-.5123$ retains $E$.
   Probe deletion gives the same fixed-scale control on both inner
   edges. On $b=\alpha$ any model hit would have incoming $B$ and
   outgoing $C$ with $|B|<.513|C|$, whereas $|B|=.52r$ and
   $|C|\le r$ in the limit. On $K$ all alternatives have
   $.50<w<.68$. Joining one to the initial box forces a $Q$ contact
   by the first jump and therefore a tagged square. The two vertical
   edges are excluded by support.

The second jump now forces a visit to a floor. The compact clipping
argument of the same section supplies a common boxed seed
$(b_*,\beta)$ in $(b,c)$ coordinates and increasing compact connected
sets through it reaching the shrinking floors. Call the union $E$
from now on. Throughout it $q<a_e<b_e<m$, $b_e<c_e<a_e+1$. At least
one gap end has a limit.

Set $\sigma=p-b_*$. The working units below are $\sigma$ in **signed
parameter** relative to $p$. We have
$$
 .5123r<\sigma<.5127r,\quad 1.950<r/\sigma<1.960,\qquad
                 -1.280<(a_e-p)/\sigma<-1.270
$$
at the seed. Use the row $b=b_*$ from $c_0=p-.95\sigma$ to $\beta$.
The positive minimum side on this fixed row is uniform over the
allowed seed interval by model injectivity. Use
[the reverse window](../tests/test_probe_end.py)
$1.815<(c-p)/\sigma<1.830$, with $F_A$ wall signs $+,-$.
There is just one unfiltered model contact in the box, of type $R$,
and no other $R$ on the row. All its perturbed hits satisfy
$$
 1.580<(a_r-p)/\sigma<1.600,\qquad
 1.820<(c_r-p)/\sigma<1.830 .
$$
Use all compact connected sets of $A$ hits in the open strip through
these row hits. Each retains $R$ throughout, so $q<b_r<a_r<m$ and
$a_r<c_r<b_r+1$.

For any compact detour in that strip from $(b_*,c_0)$ to an $E$
member, append a compact $E$ connection back to the seed. The
[scalar jump](probe-end.md#1-what-a-signed-window-can-transport)
for $-F_A$ in a compact rectangle containing the row and the
extended detour forces an $R$ connection to it. This connection
cannot touch the appended part by the incompatible orders. It
therefore reaches the detour itself. The union of all such
row-connected sets is meant whenever the reverse family is used.
We do not ask that these sets share a row hit.

## 4. Disjoint attachments

In the increasing-pair plane use
$$
              S=(a_e,c_e),\quad D=(a_r,c_r),\quad X=(b_r,a_r).
$$
Map $(u,v)$ to strip coordinates $(v,v-u)$. The first two sets
cannot meet since the pair determines the third mark but the
orders differ. A common pair of $X$ with either $D$ or $S$ gives
the two completions $V+i(U-V)$ and $U+i(U-V)$ with
$U=\gamma(u),V=\gamma(v)$. These give a tagged square by the
$270°$ reading at the right mark $V$ of $X$.

Use fixed first coordinates at the bottom of the strip for each
attached family. The following segments are in the pair plane.

* Let $e$ be the seed apex parameter. Attach $S$ by decreasing
  $c$ from $\beta$ to $e$ there. This misses $D$, which has outgoing
  local apex, and $X$, for which an incoming $B$ requires outgoing
  $A$ at a ratio $>1.58$. Here $r/(p-e)<1.557$.
* Attach every starting $D$ to $(d,d)$ where $d=p+1.60\sigma$,
  by affine interpolation of the **two parameters**. Both are
  outgoing and the second displacement remains below $1.17$ times
  the first by linearity. An interfering $S$ requires ratio $>2$,
  and $X$ requires $>1.21$.
* Against $D$ attach $X$ by decreasing $a$ at fixed $b=b_*$
  down to $b_*$. Again there is no local incoming $D$ apex.
  Against $S$ attach $X$ instead by increasing $b$ to $p$ at the
  fixed starting $a_r$, then decreasing $a$ to $p$. On the first
  leg a coincident $S$ with incoming apex would have ratio
  $>1.58$, whereas **every** incoming-apex $E$ has ratio $<1.557$.
  On the remaining segment a coincident $S$ would have $a_e=p$,
  and $p<b_e<c_e\le p+1.60\sigma$. Probe deletion forces $s>\eta$,
  and the fixed-scale list forbids an apex at zero in the model.

Every other possible interference just tested has a noncentral
mark with displacement in $[.4r,4r]$, so the annular exclusion
forces fixed-scale control. All the strict
[ratio tests](../tests/test_probe_polygon.py) thus apply to the
entire opposing collection. In each comparison the added segments
themselves miss one another by their first coordinates, with
$e<b_*<p<d$. For $X,D$ each second parameter on $X$ has a
strictly larger one on $D$, using the same triangle or the
corresponding row hit on an attachment.

## 5. Remote comparisons on this one curve

The [fixed-level proof](direct-probe.md#5-a-single-fixed-incoming-level)
and [end comparisons](direct-probe.md#6-which-ends-can-remain) now
apply with the following details. No small-triangle classification
on the joining arc is involved.

1. If there is a lower $E$ limit $z<p$, it precedes $x=p-3\sigma$,
   which precedes all the starting legs. For any $c_e=x$ take
   the fixed-$c_0$, low and fixed-$x$ legs of that proof. On the
   first two $x\le c\le c_0$, both acute marks are local and
   $C$ is incoming in an annulus. Hence $\eta$ and the model list
   exclude $R$. On the last leg we obtain $b_e<b_r<a_r<x$.
   Closing $D$ down at $x$ would alternate with $S$ in the order
   $z,x,e,d$. Thus another $E$ there has $a_r<a'_e<b'_e<x$.
   If $b_e-a_e$ had no positive lower bound at $c_e=x$, we
   would have $s\to0$ and $b_e\to x$ by injectivity on $[0,x]$,
   contradicting probe deletion. The uniform increment is
   impossible. This excludes all left lower limits.
2. At an upper $E$ approach take the detour left along a low gap,
   up at $b=0$, then right along the high gap of the visit. The
   fixed-$c_0$ leg is clear as above and support bars the vertical.
   Along a subsequence of reverse hits either the low limit
   $v\le c_0$ precedes $e$ by the incoming annulus, or a high
   limit lies outside the outer cuts. A high limit to the right
   exceeds $d$. Close $D$ above before $X$ below (at the same
   physical limit) to contradict the bottom order $b_*,d,v$
   followed by $D$ above. Otherwise $v<e$. Use the other $X$
   attachment, closing $X$ below before $S$ above. The bottom
   order $v,e,p$ followed by $S$ above alternates. The first
   closure is free because a low $S$ there would give a left
   lower $E$ in step 1.
3. Now there is a greatest lower $E$ limit $t$, with $d<t<1$.
   Use the detour from step 2 with the long high leg all the way
   to $b=1$, then down there and left to the low visit approaching
   $t$. As in the end comparisons, low-left, high and low-right
   limits strictly beyond $t$ on $D$ would alternate with $S$,
   closing $D$ first. Thus $X$ approaches $(t,0)$. The
   [strict reverse bound](upper-carrier.md#4-a-strict-barrier-and-the-final-disk)
   gives $c_r<t$ throughout. Its safe slices use the $270°$
   turn at $a_r$. At a positive-gap coincidence of closures past
   $t$ the same turn survives with its actual targets, so the
   forbidden square would be tagged. This also follows from
   [the calibrated cut lemmas](../SquarePeg/ProbeCut.lean) with
   the closed interval $[q,m]$, whose endpoints are supporting.
4. If $c_e=t$, go left as in step 2, then along $b=0$ to $c=t$,
   then right at this fixed $c$. The only possible hits are on
   the low-left or fixed-$t$ leg. The former for arbitrarily small
   gaps is already impossible by step 3, and the latter violates
   the strict bound. By connectedness from the seed $c_e<t$
   everywhere. Maximize $|\gamma(u)-\gamma(t)|$ between the seed
   apex and $t$. The connected apex projection takes a maximizing
   value $u<t$ since it accumulates at $t$. On this same triangle
   $u<b_e<c_e<t$. The intervening arc lies in the maximizing
   disk whose boundary contains the apex. Its angular range there
   is at most $180°$, contradicting $N_A=270°$.

This proves the conditional assertion. In particular a subsequence
of isolated parametrized blowups converging to $g$ suffices.

## 6. A geometric way to recognize the hypothesis

Suppose an arc has two outer pieces, each running **outward** from
radius $\delta$ to 1 within this closed annulus, and a joining
piece inside the closed $\delta$ disk. Keep the complementary
clearance. On each outer piece ask that the unit direction be within
chordal distance $\delta$ of the assigned model direction at the
same radius, and that no later radius drop below any earlier radius
by more than $\delta$. Pieces are traversed inward then outward
in the original orientation, with phases $216°$ and $0°$ respectively.

For an outward parameter $y\in[0,1]$ write $f$ for radius and
$M(y)=\max_{0\le x\le y}f(x)$. Use the new parameter
$$
        (1-\delta)M(y)+\delta\big(\delta+(1-\delta)y\big).
$$
This is continuous and strictly increasing onto $[\delta,1]$,
within $2\delta$ of the radius. Uniform continuity of each model
arm, including at zero, and the direction test give the required
parametrized approximation for small enough $\delta$. Use any
increasing parametrization of the core on $[-\delta,\delta]$
with error at most $2\delta$.

An arbitrarily thin angular neighborhood of each arm does not by
itself justify this change of parameter. In untwisted coordinates an
embedded arm can follow three parallel tracks, going far out, back
in, then out to the end. A later radius can be smaller by a fixed
amount. Any increasing model parameter then has error at least half
that drop at one of the two marks. This is a limitation of the
recognition test, independent of whether another square argument
could handle the resulting curve.

## 7. Why insertion alone is insufficient

Consider a simple proper line equal to the horizontal tails outside
a disk of radius $R$ about zero. Suppose the part inside contains
the chart, with room for the required clearance after the line
is closed by the upper semicircle at radius $8R$, traversing the
line left to right. The closure is positive. Its tagged square
is entirely on the original line, within distance $4R$ of zero.

Indeed the observer cannot be on the supporting semicircle.
On an open tail the directions of the semicircle and all other
tail points are in the closed upper semicircle of directions.
The compact core is strictly to one horizontal side of the
observer. Together the directions have width strictly below
$270°$, and this bounds lifted differences by connectedness of
the punctured curve. Thus the observer is in the core. If both
observed vertices had radius greater than $3R$, the boundary path
between them avoiding the observer would stay outside that disk
and in the closed upper half-plane. The vectors from the observer
have length at least $2R$ and vertical component at least $-R$,
giving width at most $240°$. Consequently another vertex is within
$3R$, the side is at most $4R$, and all vertices are within
$(1+4\sqrt2)R<8R$. This excludes the closing arc. At least two
vertices are in the core since the tails are collinear. Thus the
side is at most $2R$, giving the claimed bound.

Inserting smaller and smaller copies of this chart into straight
pieces can therefore supply all the required witnesses at the
modification scale. Passing to a limit in that procedure does not
supply a positive side on the original curve.

## Verification and review

[FiniteArm](../SquarePeg/FiniteArm.lean) proves the running maximum,
strict radial change of parameter, uniform arm estimate and core
bound. [FiniteDeletion](../SquarePeg/FiniteDeletion.lean) checks the
connected exclusions and passage to gap limits from the stated cut
and threshold tests. Its physical size is the diagonal length, so
one uses $\sqrt2\eta$ for a side threshold $\eta$ in the limit
lemmas. [ProbeCut](../SquarePeg/ProbeCut.lean) proves the local
turn estimate at an exterior disk for actual targets on one calibrated
curve, safe slices, the two completions and the strict bound including
the tagged version. The checks of the
[fixed scale](../tests/test_finite_spiral.py),
[box table](../tests/test_probe_polygon.py) and
[reverse signs](../tests/test_probe_end.py) use outward integer
enclosures. The uniform geometric realization, the assembly of all
the tests and the theorem remain paper arguments.

Ramanujan proposed the finite chart and localization argument.
Degree reviewed the change of scale. Erdős adapted the deletion
to the notched diagonal strip. Euclid checked the tagged coincidence,
the $1.57$ separation and the central endpoint of the second $X$
attachment. Scale checked the comparison against the full class.
The fixed-row proof here uses those checks with the shorter
[direct argument](direct-probe.md). C4 and ROOT remain open.
