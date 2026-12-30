# Two continuations cannot land in alternating order

December 30, 2026

**Conditional paper theorem.** Take the hypotheses and choices of
[the exterior probe comparison](exterior-probe.md). In particular the
starting tip $P$ has the positive 216° model, the curve is assumed
square-free, and the original positively supported carrier has no
upper shrinking sequence. Write $I$ for its increasing union and
$E$ for the distinguished exterior probe union from that comparison.
Let $Z$ be a lower shrinking limit of $E$ with a gap of limiting
directions of width $L>0$. Take the gap to be a connected component
of the complement of the limiting directions. The point $Z$ is also a lower
limit of $I$.
By [nearest winding](nearest-winding.md), $L\le45$ in degrees.
Write $Z=0$ in the plane and use positive coordinates in which the
gap is $(0,L)$. The incoming limiting directions form $[L,\alpha]$
and the outgoing ones $[\beta,360]$, by connectedness and the
[two-arm assignment](nearest-winding.md#2-placing-an-interior-center-for-the-swept-arm).

We prove the following bound, sharpened in §6.
$$
                  \boxed{\alpha\ge L+90.}                       \tag{1}
$$
In particular at $L=45$ one must have $\alpha\ge135$, even when the
outgoing arm alone covers 315°. Both actual families must hit
$C=Z$ at arbitrarily small positive sides. If $\alpha<L+315$, each must
also hit $B=Z$. Under this same strict bound the distinguished
probe has configurations at arbitrarily small **positive** sides with
$$
 R_e<A_e<Z=B_e<C_e,\qquad R_e=-iu A_e,\qquad 0<u<1 .
$$
Thus an earlier quarter turn with strictly increasing radius is
required on the incoming arm at the very configurations where the
probe hits $Z$. Neither $R_e$ nor $A_e$ is the predicted corner.
Under the same strict bound, §6 puts $Z$ inside one actual carrier
diagonal and on the extension of a probe diagonal on separate
compact passages.

Subscripts $i,e$ indicate membership in $I,E$. In either family
$C-A=i(B-A)$, $s=|B-A|>0$, and $Q=B+C-A$. Only on the carrier
is $Q$ interior. This argument uses both connections from $P$ and
an auxiliary Jordan curve made from one arm. It does not locate a
zero of the corner error on a particular finite crossing.

## 1. When the first diagonal mark of the probe must be outgoing

Use parameters $a,b,c,z$ for $A,B,C,Z$ on the same local cut.
A statement for all sufficiently near lower pairs means uniformly
over the indicated **union** as $b<c$ tend to $z$. The other two
corners tend to $Z$ by the square equations. The local orders are
$B_i<X_i<C_i<A_i$ and $A_e<B_e<C_e$ by the original labels.
A positive gap excludes upper sequences here.

Assume $\alpha<L+315$. We claim that either the stated probe hits
occur at arbitrarily small scales, with $\arg A_e\ge L+90-o(1)$
on the incoming branch, or
$$
           z<b_e<c_e \quad\text{for all sufficiently near lower pairs.} \tag{2}
$$

If (2) fails, take actual offending points tending to the end. For
each small fixed chart and top side, trap crossings from those low
points to that top using the 405° barriers at $B_e$. Each low point
lies in a compact connected truncation containing the fixed seed.
The component through it below the top reaches the top by compact
clopen separation. Thus it is the offending point itself that is
retained. Apply [the three-witness proof and exterior lift](exterior-clearance.md#2-obtaining-the-three-nearest-witnesses)
to this sequence at fixed top, then repeat with shrinking charts,
tops and angular margins. The three witnesses may be at different
configurations of the same piece.

Here are the details needed for smaller gaps. The first-radius
contradictions for uniform collapse of $A_e$ or $C_e$ are unchanged.
If $B_e$ shrinks uniformly, prescribe an outgoing $C_e$ with reading
near zero at $Z$. At a positive limit with $B_e=Z$ the required
405° difference is still impossible. Thus all three projections
supply nearest witnesses. Take the center angle from the relevant
edge strictly between zero and $\min(20,L/2)$.
The [moving sectors](diagonal-fibers.md#3-moving-the-interior-sector)
give exterior branches in $(L-\epsilon,360+\epsilon)$ at those
witnesses, of width less than 360 for $2\epsilon<L$. The winding
calculation in [§3 of the exterior proof](exterior-clearance.md#3-determine-the-actual-turns-in-the-exterior)
uses just this strict width to choose the integer. In its notation
$U-V=225$, $V-W=180$, $U=-45\bmod 360$, $U<360$, $W>-360$.
Consequently $U=315$ and $V=90$ throughout the piece.

At its nearest apex witness every limiting angle of $B_e-A_e$
has a representative in $[L-45,0]$ by $U=315$. If $A_e$ is
outgoing its direction tends to zero. If incoming its direction
tends to $L$, but then $s/|A_e|$ cannot tend to zero. Indeed the
inward normal of the nearest disk tends in direction to $L-90$
and the disk radius is comparable to $|A_e|$. Every displacement
in $[L-45,0]$ has strictly positive limiting unit dot product with
this normal for fixed $L>0$. A displacement of length $o(|A_e|)$
would put $B_e$ inside the disk.

It follows by adding $A_e$ and $B_e-A_e$ that $B_e$ is nonzero
and all limiting directions of $B_e$ have representatives in
$[L-45,L)$. In the incoming case the displacement has nonvanishing
weight and its direction is strictly below $L$. In either case
the two summands make at most a limiting 45° angle.
The open gap removes $(0,L)$, leaving $[315+L,360]$ in the
original branch. Hence $B_e$ is outgoing for late choices.
From the offending point $b_e\le z$ to this one the connected
projection must hit $b_e=z$.

At that hit $A_e$ is incoming and $C_e$ outgoing. Use the local
exterior branch at $Z$ in $(L-\epsilon,360+\epsilon)$. Then
$$
 \alpha+o(1)\ge\Psi_Z(A_e)=90+\Psi_Z(Q_e)\ge L+90-o(1).
$$
Moving the exterior observer backward from $A_e$ to a fixed earlier
mark takes the difference of readings of $B_e,Q_e$ from $U=315$
to near zero. Level 180 gives $R_e<A_e$ on the open segment
$B_eQ_e$, as in [the earlier-mark argument](exterior-clearance.md#5-transport-the-earlier-mark-from-the-low-end).
With $B_e=0$ the equations give $C_e=(1-i)A_e$, $Q_e=-iA_e$
and $R_e=-iu A_e$. This proves the alternative. It remains to
contradict (2).

## 2. The starting order on the diagonal cylinder

Write the pair space as the open annulus $(c,h)$ with
$h=(c-b)\bmod 1\in(0,1)$. Adjoin its boundary circles. At $h=0$
the parameter is the common value of $b,c$. The actual projected
sets are disjoint everywhere. Indeed $B,C$ determine
$A=((1-i)B+(1+i)C)/2$, whereas the opposite windings are $(0,0,0)$
on $I$ and $(-1,1,0)$ on $E$.

**At the starting tip.** Attach the two seed pairs to $h=0$ by
holding $c$ fixed and increasing $b$ to $c$. Their terminal
parameters are respectively before and after $P$. The two segments
are disjoint. Each misses the entire opposite union. Here the
uniformity of [the cap and cluster argument](double-projection.md#4-what-a-persistent-small-end-looks-like)
is essential. In the small starting window every sufficiently
small retained lower pair attached to the fixed comparison top
has $C$ incoming for a carrier and outgoing for an exterior probe.
This is the [diagonal cluster order](double-projection.md#6-reading-a-folded-cluster).
It applies to any potential interfering hit, even at a fold.

In detail, fix the two collar tops and the clopen deletions first.
A hit near $P$ at sufficiently small side is inside the cap after
deletion. In the compact component containing the seed it connects
to the comparison top. Below the top the component through the hit
must reach that level, since the full component reaches it and there
is no cap wall. It stays in its cluster. Failure of a uniform small
threshold would therefore give persistent crossings contradicting
the cluster classification. Take the probe seed side $\sigma$
and then the carrier side $d$ sufficiently small in
[the original cutoff choices](exterior-probe.md#2-the-two-compact-truncations)
that the whole of either added segment lies in this window and
below both thresholds. This is possible before choosing the remote
end, by uniform continuity on the short parameter arcs and
$s=|B-C|/\sqrt2$ at any hit. No new seed is chosen at the return.

## 3. Comparing the two actual continua at the return

Take a sufficiently small parameter neighborhood at $Z$, disjoint
from the starting window. There are two assertions about compact
connected sets $K$ of actual configurations there. We use sets in
one compact connected truncation through the indicated seed.

* Given $K$ in $E$ with $c_e>z$, one compact carrier truncation
  supplies a connected comparison over all of $K$ with
  $b_e<b_i<c_i=c_e$.
* Given $K$ in $I$ with $b_i<z$, one compact probe truncation
  supplies a connected comparison over all of $K$ with
  $b_e=b_i<c_e<c_i$.

Here a comparison is a compact connected set of the given
configurations paired with **projected** pairs of the other family.
A projected pair determines the unmarked triple continuously.
We do not assert a continuous choice of $X_i$ over these pairs.
The statements include singleton sets.

For the first assertion fill the $h=1$ boundary of the annulus by
a disk. Fix the compact probe truncation containing $K$, with its
starting segment attached. Choose an actual low carrier pair as
close to $(z,0)$ in $(c,h)$ coordinates as necessary. Attach it
to $h=0$ at fixed $c$ by increasing $b$ to $c$. This whole segment
can be made disjoint from the fixed compact probe set, since that
set misses $(z,0)$. It can also lie strictly before all the values
of $c_e$ on $K$ by compactness and $c_e>z$. Only now take a compact
connected carrier truncation containing this low pair and its seed.
Let $F$ be its projection with both carrier segments adjoined.
It is compact and connected and misses the fixed probe set by §2.

The whole projected probe set lies in the component $O$ of the disk
complement of $F$ containing its starting attachment. For any point
of $K$, the point at $h=0$ with parameter $c_e$ lies outside $O$.
The four endpoints occur in cyclic order
$$
         I_P,\quad E_P,\quad I_{\rm low},\quad c_e .
$$
A path in $O$ would join alternating points across the compact
connected $F$, impossible in a disk. Indeed take disjoint relative
neighborhoods of the path and $F$. Approximate the connections by
finite chains with small steps, perturb intermediate vertices slightly
into the round disk, interpolate and erase loops. The resulting
disjoint crosscuts contradict Jordan separation. The component $O$
is path connected by local path connectedness of the open complement.

For each point of $K$ hold $c_e$ fixed and interpolate $b$ from
$b_e$ to $c_e$. Use distance to $F$ with negative sign on $O$ and
positive sign on the other complementary components. This is
continuous since those components are relatively open and the
distance vanishes on $F$. It has opposite strict signs at the ends
of the interpolation. The [connected scalar lift](diagonal-fibers.md#2-a-connected-second-mark)
gives a compact connected set of zeros covering $K$. None lies on
a carrier attachment by the separated $c$ coordinates. Hence these
are actual carrier pairs with $b_e<b_i<c_i=c_e$.

For the second assertion start with the compact carrier truncation.
Attach a sufficiently low probe pair to $h=0$ at fixed $b$ by
decreasing $c$ to $b$, strictly after all $b_i$ in $K$ and away
from the compact carrier set. Now use the probe as $F$. The order
is $I_P,E_P,b_i,E_{\rm low}$. Interpolate at fixed $b_i$ from
$c_i$ down to $b_i$. The same separation and connected lift give
the second assertion, with the attachments avoided by $b$ coordinates.
No statement about a uniformly positive distance between increasing
unions entered this proof.

## 4. Two barriers from individual arms

Close the outgoing arm from $Z$ to its first hit on a sufficiently
small circle about $Z$, then follow that circle counterclockwise to
the ray at $L/2$, and return radially to $Z$. This is a positive
Jordan curve. The first-hit property and free ray give simplicity,
and the circle arc has the bounded side on its left. On the
higher-angle side of the inward radial return a narrow open sector
is exterior to this auxiliary domain. Indeed a closed subsector
about $L/2$ misses the original boundary near zero, and the higher
side is the right side of the return. For the incoming arm follow
the ray outward, the circle counterclockwise to the first exit
of the incoming arm viewed from $Z$, and the arm back to $Z$.
The lower-angle side of the radial segment is now exterior.

By [the two-arm slit lemma](side-access.md#1-a-straight-exterior-segment-at-one-point)
there are outgoing marks $H^+\to Z$ and incoming marks $H^-\to Z$
with straight exterior segments of a common positive length $r$
in their respective auxiliary domains. These segments may meet
the discarded arm. Fix both auxiliary constructions first. Use
a local interval so small that its image lies within $r/4$ of
$Z$ and its two halves belong to the two retained arcs.

**Transfer of readings.** At such an $H$ the original interior
reading difference about $H$ between two other marks on the same
retained arc in this interval has absolute value strictly below
360. Indeed follow their intervening boundary arc, detouring
around $H$ if necessary inside a tiny common interior half-disk
in a Schoenflies chart. This is possible since $H\ne Z$, the
boundaries coincide locally and their orientations agree.
The whole path is within radius $r$ of $H$, lies in both closed
domains and avoids $H$. It misses the auxiliary exterior slit,
so a single argument branch of width 360 computes the difference
also in the original domain. The endpoint $Z$ itself is allowed.

**Incoming barrier.** A local probe with $B_e=H^-$ must have
$C_e>Z$ in order, since otherwise $A_e<B_e<C_e\le Z$ and the
interior reading of $A_e$ minus that of $C_e$ at $B_e$ is 405°.
By the second comparison in §3 a local carrier with $B_i=H^-$
must likewise have $C_i>Z$.

**Outgoing barrier.** Consider a connected sweep of projected
carrier pairs from a single compact marked truncation, with
$C_i\ge Z$ throughout, from low configurations tending to $Z$
to an apex parameter bounded above $z$ by a fixed positive margin.
More precisely we rule out a sequence of such sweeps with a
common positive margin. All pairs are in a sufficiently small
working neighborhood. Every sufficiently late sweep attains
one fixed $H^+$ and one fixed ordinary nearest outgoing mark $N$
as $A_i$, both strictly inside the reach. Take $N$ sufficiently
near $Z$ for the [moving-sector bounds](diagonal-fibers.md#3-moving-the-interior-sector)
with $2\epsilon<L$. Choose the working neighborhood within their
uniform radius before taking the sweeps. It may also be chosen so
that the additional marks $X_i,Y_i$ used below lie in the local
interval, since both are on $A_iQ_i$.

On the whole corresponding compact connected **marked** carrier
truncation lift a second mark $Y$ by
$$
                  \Theta_Y(X)-\Theta_Y(Q)=180
$$
on the positive arc from $A$ to the fixed supporting cut.
Here $\Theta$ denotes the original interior argument and subscripts
$i$ are suppressed. The value at $A$ is 360 by
[the transported marker reading](diagonal-fibers.md#1-three-readings-transported-from-the-initial-tip).
At the cut it is strictly below 180 since both directions are in
the supporting half-plane and $Q$ is interior. The arc avoids $X$
by $X<C<A$ in that cut. Thus the connected scalar lift gives
a compact connected set over the entire truncation, with $Y$ on
the open segment $XQ$. In particular $X,Y$ are on the same ray
from $A$. At the local hits $Y$ is after $A$ by the chosen arc
and locality.

Take any preimage on this lift of a swept hit $A=N$. The earlier
$X$ and later $Y$ have readings in $(L-\epsilon,360+\epsilon)$
and $(L-360-\epsilon,\epsilon)$. Their difference is a multiple
of 360 strictly between 0 and 720. Hence
$$
 \Theta_A(X)-\Theta_A(Y)=360,\qquad
 \Theta_A(Y)=\Theta_A(Q).
$$
These identities persist on the connected lift by continuity and
the same-ray conditions. This includes a preimage of a swept
pair with $A=H^+$. There $Z\le C<H^+<Y$, yet
$$
            \Theta_A(C)-\Theta_A(Y)=\Theta_A(C)-\Theta_A(Q)=405
$$
by [the original turns](side-observers.md). This contradicts
transfer on the retained outgoing arm. We used no assumption
that $X$ or $B$ is outgoing.

An additional consequence will be useful. Once **any** configuration
in a compact carrier truncation calibrates this second lift at
$A=N$, every local hit of $A=H^+$ in that truncation must have
$C<Z$, even if the sweep used to reach $N$ allowed both signs of
$c-z$. The calibration only uses $X<A<Y$ locally.

## 5. Forced hits of the shrinking point

At any fixed sufficiently small top, use trapped crossings from
arbitrarily low configurations converging to $Z$, as in §1. All
localizations in §§3–4 can be imposed before choosing this top.
For the paired projections this follows by order between the two
coordinates and the formula reconstructing the triangle. Each
comparison is made on one compact crossing at a time. The new
truncation may depend on that crossing.

**Both families must hit $C=Z$.** Otherwise in the family missing
such hits sufficiently near $Z$, pass to a sequence of trapped
crossings on which $C$ stays strictly on one side of $Z$.
If $C<Z$ then $B<C<Z$ and $B$ sweeps an initial incoming interval
since $|B-C|=\sqrt2t$ at the fixed top $t$. This contradicts
the incoming barrier in §4 for either family.

For the carrier, $C_i>Z$ gives the prohibited outgoing sweep at
once since $Z<C_i<A_i$ and $|A_i-C_i|=t$ at the top.
For the probe, $C_e>Z$ gives the first comparison in §3.
The resulting carriers have $C_i=C_e>Z$, and their low pairs
shrink by $b_e<b_i<c_e$. The probe $C_e$ projection reaches a
fixed distance from $Z$ along a subsequence. Otherwise it collapses
uniformly, contrary to the first-radius test of §1. Explicitly,
the top forces $A_e$ a fixed distance earlier, so prescribe $A_e$
at a first small radius going outward on the incoming arm. A limit
with $C_e=0$ puts $B_e=(1+i)A_e$ strictly between this mark and
$Z$, impossible by its larger radius. Thus $a_i>c_e$ gives the
prohibited sweep again. This proves both $C$ incidences.

**The probe must have arbitrarily near $b_e\le z$.** This already
follows at $C_e=Z$ since $B_e<C_e$. It contradicts (2).
Thus §1 yields (1) and the asserted $B_e=Z$ hits whenever
$\alpha<L+315$. For $\alpha\ge L+315$ inequality (1) is automatic.

**The original carrier must also hit $B_i=Z$ if $\alpha<L+315$.**
If not, start carrier crossings at the arbitrarily small $C_i=Z$
hits just proved. They have $b_i<z$ and keep this strict inequality
on sufficiently local trapped crossings.

First $B_i$ cannot shrink uniformly to $Z$ on a subsequence.
Otherwise $A_i$ at the top is a fixed distance away and outgoing
by order. The $A_i$ projection then sweeps from the low value to
both a nearest outgoing $N$ and a slit mark $H^+$ as in §4.
The last paragraph of §4 forces $C_i<Z$ at $A_i=H^+$. But then
$B_i<C_i<Z$ squeezes $C_i$ to $Z$, and the triangle equation
would force the fixed $H^+$ to be $Z$.

Apply the second comparison of §3 to these carrier crossings.
It supplies connected sets of actual unmarked probe triangles
with $A_e<B_e=B_i<Z$ and $B_i<C_e<C_i$. The low triangles
shrink by order, whereas the $A_e$ projection reaches a fixed
incoming distance because $B_i$ does. This is impossible by the
nearest apex test of §1. For precision, the exterior readings
on these near probes can be calibrated on the actual probe union:
any sequence of uncalibrated low points tending to $Z$ would,
by trapping from those very points to a fixed small top and
taking the three witnesses as in §1, have a subsequence with
$U=315$ throughout the respective pieces. Readings agree in
nested charts by restriction. Now repeat with shrinking charts
and tops, prescribing an incoming nearest apex inside each
reach before choosing the low value. The estimate in §1 puts
$B_e$ on the outgoing arm, a contradiction.

## 6. What happens between the two incidences

**Angular bounds.** At an original $C_i=Z$ hit write
$a=\Theta_Z(A_i)$ with the normalization for earlier and later
marks from §4. Then $\Theta_Z(B_i)=a+45$, so
$L-45-o(1)\le a\le o(1)$. Choose $Y_i$ as in §4 and write
$\delta=\arctan(\ell/(1-\ell))$ and $\eta=\arctan(\mu/(1-\mu))$
for the fractions $0<\ell<\mu<1$ of $X_i,Y_i$ along $A_iQ_i$.
By [the original marker identity](diagonal-fibers.md#1-three-readings-transported-from-the-initial-tip)
$\Theta_Z(X_i)=a+\delta\ge L-o(1)$. The later $Y_i$ reads
$a+\eta$ modulo 360. Since $\eta>\delta$ and the later range has
width below 360, it must read $a+\eta-360$. Thus its angle in the
outgoing interval is at most $90+o(1)$, giving $\beta\le90$ for
every such positive gap. The errors here are taken along hits
tending to $Z$, reducing the chart margins to zero.

At $B_e=Z$ the interior reading gives
$\Theta_Z(A_e)=405+\Theta_Z(C_e)\ge\beta+45-o(1)$.
For $\alpha\ge L+315$ this bound on $\alpha$ is automatic from
$\beta\le90$. Together we have
$$
            \beta\le90,\qquad \alpha\ge\max(L+90,\beta+45).
$$

**Two different passages through the same observer.** Assume now
$\alpha<L+315$. In each family start the trapped crossings at the
arbitrarily small hits $B=Z$. There $C>Z$. On sufficiently late
crossings to a fixed small top the $C$ projection must hit $Z$:
otherwise a subsequence with $C>Z$ gives the very outgoing sweep
excluded in §5. For the probe choose the late crossings with the
three witnesses and calibration of §1. This is possible by passing
to a subsequence at the fixed top.

One may keep $B\le Z\le C$ on a compact connected passage between
the two hits. Indeed $(z-b)/(c-b)$ is continuous on each local
crossing and reaches both 0 and 1. Apply the connected scalar lift
to this function minus a moving target in $[0,1]$, restricting
first to targets $[1/n,1-1/n]$ for strict signs at the two chosen
points. Project and take a Hausdorff limit in the compact crossing.
On the resulting passage $A_i$ is strictly after $Z$ for the
carrier, and $A_e$ strictly before $Z$ for the probe.

At this **fixed** observer take the reading of $A$ minus that of
$Q$ using the interior lift on the carrier and the local exterior
lift on the probe. Both are continuous throughout their respective
passages. The [carrier readings](angle-observer.md) are 90 at
$B_i=Z$ and 270 at $C_i=Z$. The probe readings are 90 at $B_e=Z$
and $-90$ at $C_e=Z$ by §1. Intermediate values 180 and 0 therefore
give actual configurations with the following properties.

| Family | Position of $Z$ on the line $AQ$ | Radius at $Z$ |
|---|---|---|
| Original carrier | strictly between $A_i,Q_i$ | $\lvert B_i\rvert=\lvert C_i\rvert<s_i$ |
| Exterior probe | outside the closed segment $A_eQ_e$ | $\lvert B_e\rvert=\lvert C_e\rvert>s_e$ |

Indeed $AQ$ is the perpendicular bisector of $BC$, and the common
squared radius minus $s^2$ equals $A\cdot Q$ in coordinates based
at $Z$. Both passages have strictly positive minimum side on their
chosen compact truncations. Repeating at smaller tops may lose
this lower bound. The opposite signs are on **different** families,
so no intermediate value argument between them is justified.

## 7. Scope and review

The added segments lie in parameter space. No zero-side triangle
connects physical solutions. The argument uses the two starting
seeds and compact connections from them to arbitrarily small
configurations, which the local degree and the two visits in
[the polygonal example](selected-example.md) do not supply.
The four incidences can be at different triangles with different
positive sides tending to zero. They do not yet give a contact
of $Q$ or exclude the incoming quarter turns. The wider incoming
direction intervals, full directions, upper escape and the general
starting problem remain open.

The lead proposed the alternating attachments and the auxiliary
one-arm obstruction. Independent continuum and scale reviews
checked the attachment order, lifting through folds, transfer of
readings and slit orientation. The scale review supplied the
uniform slit shortcut and the 405° test. The continuum review
supplied the whole-truncation marker lift and the smaller-gap
estimate. The lead developed the two comparisons and §5.
Both reviewers then checked §§1–5, including the order of the
truncations and the smaller-gap argument. The scale review supplied
the angular refinement in §6. The lead derived the two fixed-observer
passages in §6, which have not had a separate review.
Other assignments are recorded in [the endpoint note](common-base.md#review-record).
The argument here is on paper. A full independent reconstruction
of the earlier degree and collar theorems and a Lean proof of this
crossing did not run.
