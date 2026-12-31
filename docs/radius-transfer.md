# Opposite radius inequalities on one positive-size crossing

December 30, 2026

**Conditional paper theorem.** Keep the [two original continuations](side-attachments.md)
from the positive limiting 216° tip. Assume square exclusion, a common
positively supported carrier seed with no upper shrinking sequence, and
a lower end $Z$ of the distinguished exterior probe with a positive
limiting gap $(0,L)$. Put $Z=0$ in physical coordinates and use degrees.
The incoming and outgoing direction intervals are $[L,\alpha]$ and
$[\beta,360]$, where $0<L\le45$ and $\beta\le90$. Write $z$ for the
parameter of $Z$ in the local cut.

The following conclusions use no further bound on $\alpha$.

* One compact connected crossing of the **original marked carrier**
  has both $|B|=|C|>s$ and $|B|=|C|<s$ at the fixed observer $Z$.
  All three corners $A,B,C$ stay on the curve and the side has a
  strictly positive minimum. This crossing also goes through $A=Z$.
* If $\beta<L+45$, both signs occur on a single compact connected
  part with **$A$ separated from $Z$**. For $L=45$ this covers
  $\beta<90$. Without that inequality the same conclusion holds
  unless there is a specific limiting-edge obstruction in §3.
* Without any extra angular bound, a **single fixed carrier triangle**
  supplies the opposite signs when the observer moves on one boundary
  arc separated from $A,B,C$.
* There is a separate compact connected family of boundary pairs
  $B,C$ on which **equal radii hold everywhere** and opposite signs
  occur at actual triangles drawn from the two selected passages.
  The reconstruction of $A$ need not stay on the curve on this family.

These are different connections. In particular none of the first
three assertions claims that the radii stay equal at intervening
configurations. The last assertion does not prescribe in advance
which passage supplies each of the two sign witnesses.

## 1. The apex passes the fixed observer

By [the reversed attachments](side-attachments.md#3-actual-configurations-on-both-sides-of-the-return)
there are arbitrarily small carriers with $B<X<C<A<Z$ in boundary
order. Trap from such a low point to one fixed small top, using the
original seed component and leaving all the marks in a small chart.
By [the arm barriers](side-attachments.md#4-removing-the-extra-angular-hypothesis-for-the-passages)
a sufficiently late such crossing hits $C=Z$, where $A>Z$.
Choose one such compact connected crossing $K$. On it
$$
 C-A=i(B-A),\qquad Q=B+C-A,\qquad s=|B-A|,\qquad
                  \min_K s>0.
$$
Here $Q$ is interior. We may retain the
[second boundary mark](diagonal-fibers.md#2-a-connected-second-mark)
on the connected lift from $A$ to the supporting cut, replacing
$K$ by this lift. It projects onto $K$. Thus $B<X<C<A<Y$ locally,
and on the straight segment $AQ$ the order is $A,X,Y,Q$.
In particular the distances of $X,Y,Q$ from $A$ have positive
minima on the chosen compact set.

Write $a,c$ for the local parameters of $A,C$ and put
$$
             p=\frac{a-z}{a-c},\qquad q=\Theta_Z(Q).
$$
The continuous function $p$ goes from a negative value to 1. The
interior argument $q$ is continuous even at $p=0$ since $Q\ne Z$.
Normalize the interior lift at $Z$ as in the
[sector bounds](diagonal-fibers.md#3-moving-the-interior-sector).
At $p=0$ both $B$ and $C$ are earlier than $Z=A$. Hence the
[original turns](side-observers.md) give
$$
 \Theta_Z(B)=q+315,\qquad \Theta_Z(C)=q+405 .
$$
With arbitrary sufficiently small error $e>0$, by choosing the
chart and top first we have on the zero fiber
$$
              L-315-e\le q\le\alpha-405+e .
$$
Compactness then gives some $\delta>0$ on this **fixed** crossing
such that
$$
       L-315-2e\le q\le\alpha-405+2e
                     \qquad (|p|\le\delta).                     \tag{1}
$$
We may decrease $\delta$ so that $-\delta$ is strictly above the
low value and $\delta<1$. All subsequent limits in $p$ are taken
with this crossing and its positive minimum side fixed.

We use the following elementary clipping rule. Any closed interval
of values of a continuous real function on a compact connected
metric space is covered exactly by some compact connected subset
if it is contained in the range. For a nondegenerate interval
first move a scalar target linearly across a slightly smaller
interval. The [connected scalar crossing](interior-excursion.md#4-a-return-with-a-connected-family-of-near-contacts)
gives a connected set of hits covering the targets. Project and
pass to a Hausdorff limit. This also covers intervals with one
or both endpoints at the extrema.

## 2. Two signs with the same three boundary contacts

When $A\ne Z$ let $W=\Theta_Z(A)-q$. Fix $e$ small compared
with $L$ and 45. On a clip $p\in[-\delta,-\epsilon]$ with
$0<\epsilon<\delta$, the apex is incoming. Its parameter projection
covers any two prescribed sufficiently near incoming marks as
$\epsilon$ decreases: indeed $a-c$ has a positive minimum and a
finite maximum on $K$, and $a-z=p(a-c)$. Choose marks approaching
the directions $L$ and $\alpha$. At the first the bound (1) gives
$W\le315+3e$ and at the second it gives $W\ge405-3e$.
Thus $W=360$ somewhere on this clip. We may make $A$ arbitrarily
close to $Z$ at these hits by first reducing $\delta$.

On a clip $p\in[\epsilon,1]$ the apex is outgoing. Its projection
covers a prescribed sufficiently near outgoing mark of direction
within $e$ of $\beta$ on the outgoing branch. Choose this mark
close enough to ensure $p\le\delta$ whenever $A$ is that mark,
then take $\epsilon$ small enough for coverage. There
$$
                  W\le\beta-L-45+3e<180.                        \tag{2}
$$
At $p=1$ we have $C=Z$ and $W=270$. Hence the same clip has a
hit $W=180$. These two clips both lie in the original $K$.

The line $AQ$ is the perpendicular bisector of $BC$. At $W=360$
the vectors $A,Q$ point in the same direction, and at $W=180$
they are opposite. At either visit
$$
             |B|^2=|C|^2,\qquad |B|^2-s^2=A\cdot Q .
$$
This proves the two strict signs. At $A=Z$ on the full crossing,
however, both radii already equal $s$ with $Q\ne Z$.

**Fixed triangle, moving observer.** Choose a 360° hit with $|A|$
smaller than the minimum of $|X-A|,|Y-A|,|Q-A|$ and sufficiently
small that $Y$ is after $Z$ in the local order. The latter follows
by inverse continuity and compact separation of $A$ from $Y$.
On the line the order is $Z,A,X,Y,Q$. On the boundary it is
$B<X<C<A<Z<Y$. Move the observer along $[Z,Y]$ in boundary order.
This compact arc misses $A,B,C$. The common radius is above $s$
at $Z$ and below $s$ at $Y$, with the same triangle throughout.
The intervening arc can leave the perpendicular bisector.

## 3. Keeping the apex off the observer

If $\beta<L+45$, choose $e$ so that the right side of (2) is
negative. On the **same** clip $p\in[\epsilon,1]$, $W$ now
attains both 0 and 180. Since $p\ge\epsilon>0$, $A$ stays a
positive distance from $Z$ on that clip. This proves the protected
version of the two signs. For example it suffices that $L=45$
and $\beta<90$.

Here is an exact remaining alternative without the strict angle
inequality. If no such positive-$p$ clip ending at 1 has both
visits, $W$ must stay positive on each one, by the endpoint value
270. Prescribe outgoing apex marks tending to zero with outgoing
readings tending to $\beta-360$. For each choose a clip reaching
it. Take a limit in the fixed compact crossing. This gives an
**actual positive-side** hit
$$
             A_*=Z,\qquad q_*\le\beta-360 .                    \tag{3}
$$
At this hit $X_*$ and $Y_*$ are earlier and later marks on the
same ray. Their interior reading difference is 360 by the two
sector ranges, and $\Theta_Z(X_*)=q_*+360$ by the marker
identity. Consequently $\Theta_Z(Y_*)=q_*$. In exterior angle
coordinates $Y_*$ is on or below the lower limiting edge $\beta$
and $B_*$ reads at most $\beta-45$. In particular if $\beta=L+45$
then $B_*$ reads at most $L$. These are one-sided bounds on actual
marks, even though the limiting gap alone need not be an empty
sector at finite scales.

## 4. One connected set preserving equal radii

Now use the two [passages straddling the fixed observer](side-attachments.md#4-removing-the-extra-angular-hypothesis-for-the-passages),
one from each actual family. Keep their projections $U,V$ in the
coordinates $x=z-b$, $y=c-z$. Both are compact connected subsets
of the nonnegative quadrant, joining the axis $x=0$ to $y=0$.
They avoid the origin. Choose a small closed rectangle based at
the origin containing both, then cut off $x+y<\rho$ with $\rho>0$
below the minima on both sets. Write $D$ for this compact convex
region and $T$ for the union of $U,V$ and the two remaining axis
segments. Use a single local parameter interval for the rectangle.

For each point of $D$ take the actual boundary marks
$B=\gamma(z-x)$, $C=\gamma(z+y)$ and reconstruct
$$
 A=\tfrac12((1-i)B+(1+i)C),\qquad Q=B+C-A,\qquad
 s=|B-C|/\sqrt2 .
$$
There is a uniform positive minimum of $s$ on $D$ by compactness
and injectivity. Define real functions $g,f$ by
$$
 A\overline Q=g+if,\qquad
 g=\frac{|B|^2+|C|^2}{2}-s^2,\qquad
 f=\frac{|C|^2-|B|^2}{2} .
$$
In particular $F=\{f=0\}$ is the equal-radius locus. On $T$,
$A\overline Q$ never vanishes. On the axes this follows from the
formula. On $U,V$ the apex is strictly outside the ordered arc
from $B$ through $Z$ to $C$, and $Q$ misses the curve. On each
projected set the actual argument difference depends only on the
pair because the two reconstructed corners are unique.

**Claim.** For every continuous real $h$ agreeing with $g$ on
$T$ there is a point of $F$ with $h=0$. Otherwise $h+if$ has a
continuous real argument on the convex region $D$. On the axes
it has constant arguments modulo 360, respectively 90 and $-90$.
Its lift is therefore constant on each axis segment. Its increment
from the first axis to the second must be the same on $U$ and
$V$. But on $U$ the original reading $W$ goes from 90 to 270,
and on $V$ the calibrated exterior reading goes from 90 to $-90$.
Both are lifts of the corresponding restrictions. Two lifts on
a connected set differ by a constant whole turn, so the increments
are $+180$ and $-180$. This is impossible, proving the claim.
No parametrization of either passage is required.

**Localization.** There must be one compact connected subset
$S\subset F$ meeting both $T\cap F\cap\{g<0\}$ and
$T\cap F\cap\{g>0\}$. Otherwise these two disjoint compact sets
can be separated by a clopen partition of $F$ by compactness and
the component characterization by clopen neighborhoods. Choose
the signs on that partition to match $g$ on $T\cap F$.
Extend the continuous positive function $|g|$ from $T\cap F$
to $F$ with a strictly positive lower bound, using Tietze and
clipping. Multiply by the chosen signs. Paste the result on $F$
to $g$ on $T$ and extend to $D$ by Tietze. This contradicts the
claim. The two signs cannot be on the axes since $F$ misses them.

Thus all pairs in $S$ satisfy $B<Z<C$ with equal radii and
uniformly positive size. The two sign witnesses are actual
triangles on the selected passages. This proof does not require
them to come from different passages. Between the witnesses the
third mark $A$ has only been reconstructed.

## 5. Which corner accounts for the winding?

The sign change on $S$ gives an equal-radius pair with $g=0$.
In general the exact identity is
$$
             g^2+f^2=|A|^2|Q|^2 .
$$
Thus either $A=Z$ or $Q=Z$. There is a further test of the ambiguity
using the two passages themselves. It shows that a unit of winding
can actually be accounted for by $A$.

Use $b',c'$ for the original interior readings of nonzero $B,C$
at $Z$, respectively earlier and later. Travel across $U$ from
$B=Z$ to $C=Z$, along the $C=Z$ axis to $V$, back across $V$,
then along the $B=Z$ axis to $U$. The endpoint readings in degrees
are as follows, with the carrier using the original interior chart
and the probe using its exterior chart.

| Passage | $A$ at $B=Z$ | $A$ at $C=Z$ | $Q$ at $B=Z$ | $Q$ at $C=Z$ |
|---|---|---|---|---|
| Carrier | $c'+45$ | $b'-45$ | $c'-45$ | $b'-315$ |
| Probe | $c'+405$ | $b'-45$ | $c'+315$ | $b'+45$ |

For the first column use the actual earlier-versus-later 405°
probe turn and the carrier 45° turn. On the probe $A$ is earlier,
so its exterior representative at $Z$ is its earlier interior
representative. In the second column $B$ reads 45° above $A$
in the respective charts. Subtract the two calibrated readings
of §4 to get the last two columns. The axis increments track
$b',c'$ since each corner is a fixed nonzero complex multiple
of the remaining mark there. Adding all four increments gives
360° for $A$ and zero for $Q$.

Here is a precise way of taking the loop even for continua without
paths. Both projected passages are compact, disjoint by the opposite
windings, and avoid zeros of both reconstructed corners. Extend
their real argument lifts to neighborhoods using Tietze followed
by the principal correction of the actual unit direction relative
to the extended lift. This works simultaneously for both corners
after narrowing the neighborhoods. Choose distinct endpoints on
each axis, one from each passage. Join the endpoints of each
passage by a simple polygonal arc in its neighborhood with interior
in the interior of $D$, using finite chains, small inward
perturbations and loop erasure as in the
[disk crossing proof](alternating-ends.md#3-comparing-the-two-actual-continua-at-the-return).
The neighborhoods can be disjoint. The two arcs and axis segments
make a Jordan polygon with exactly the computed increments. The
approximating arcs need not consist of actual triangles.

**A third family of triangles.** In the polygon the map $(x,y)\mapsto A$
has nonzero Brouwer degree at $Z$, of absolute value one. On a
sufficiently short compact boundary interval $J$ about $Z$,
the boundary of the polygon stays clear of every target $T'\in J$
and the degree remains nonzero. All preimages in the polygon
of $A=Z$ are off both axes by the formula for $A$. Compactness
therefore allows $J$ to be chosen nondegenerate with
$B<T'<C$ in local curve order at every preimage of $T'\in J$.

A compact connected set of these hits covers $J$. Indeed, for
each clopen part of the compact solution set in the closed polygon
times $J$, its isolated degree on the target slices is locally
constant by excision and homotopy invariance, hence constant on
$J$. A nonzero part therefore covers $J$. For each finite clopen
partition retain the union of its nonzero parts. Additivity and
common refinement give a point in the intersection of these compact
unions. Every clopen neighborhood of that point has nonzero degree.
Intersecting such neighborhoods on each compact slice shows that
its connected component still covers $J$.

This gives actual positive-size triangles
$$
              B<T'=A<C,\qquad C-T'=i(B-T')
$$
with uniform separation. Their cyclic order is reversed relative
to either starting family. This construction uses the degree of
the reconstructed apex, not the original marked degree. The new
family is not asserted to lie on $S$. Its predicted corner $Q$
could stay on one side of the curve throughout. The zero winding
for $Q$ does not prove that it has no zeros.

## 6. Exact remaining condition and checks

If $A$ stays on the boundary on a connected equal-radius set
joining the two sign witnesses of §4, it cannot pass through $Z$.
Indeed it starts outside the positive arc $BC$, with $B<Z<C$,
and cannot cross $B$ or $C$ at positive side. Then the product
identity forces $Q=Z$ and a genuine square. A direct connection
of two triangles with different opposite winding labels is itself
impossible while $A,B,C$ stay distinct on the curve. A proof by
contradiction would have to force the incompatible conditions,
or use a different family. No such implication is established here.

[RadiusTransfer.lean](../SquarePeg/RadiusTransfer.lean) treats the
incompatibility of two lifted increments, the passage from a
nonextendible phase to a compact connected set with both signs,
and the implication from equal radii and apex separation to $Q=Z$.
For the last implication $A$ must additionally be a boundary mark
to conclude inscription. The Jordan geometry, choices of passages,
degree calculation and application to the actual curve are paper
arguments.

The lead and independent geometry reviewer obtained the equal-radius
localization by separate lift arguments. The independent fixed-observer
and topology assignments obtained the two side comparisons. The first
developed the carrier clipping. The lead and geometry reviewer checked
the endpoint ranges and the observer arc. The topology reviewer
checked the localization and derived the reversed-order family.
The lead checked the four phase increments, assembled the proof and
wrote the Lean source. These assignments combined the ten research
roles. Separate reviews of the earlier physical degree construction
and a full Lean formalization of the geometric application did not run.
