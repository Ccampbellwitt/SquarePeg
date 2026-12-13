# Whole nested returns around a genuine flank endpoint

This paper argument strengthens [relative matching](2026-12-13-relative-caps.md).
It uses a common center as in that argument and its W, m=floor((W/20000)^(1/11)),
d=1/W and δ=W⁻³. In this note angles are in **turns**. Assume m≥3.
[Lean](../SquarePeg/NestedCap.lean) checks the safe interval, alternating
witnesses and joint counting bound. The separation and index steps
are not formalized.

## Result

On each original flank separately one obtains at least m disjoint
genuine passages of one of the following kinds.

* Angular crossings of width m turns with the relative matching of #213.
* **Whole nested caps**, including the connector between their two
  radial legs. Each closes on the δ circle to enclose the same actual
  endpoint P of the flank. The two legs still match in pairs, and the
  entire caps now have common [gate signatures](2026-12-13-passage-transfer.md).
  In addition, the first visits to the distinct tiles of the whole-cap
  grid have a common order, and so do the last visits, separately.

Both alternatives have errors at most 12π/m in radians and
log(6W³)/m in log radius. The net first-exit bound πW/8 in radians
persists. In the second alternative the entire component of Γ outside
the closed δ disk containing P stays inside every selected cap disk.
For the conformal paired-winding input the corresponding endpoint
of the other flank and its exterior component are trapped there too.

## Selecting the center for the paired input

In [paired boundary winding, §§2–4](paired-boundary-winding.md) the
two original flanks are joined at corresponding ends by two rectifiable
end crosscuts of total length O(R), with interiors off Γ. Take R to
contain the whole patch as there. Add one exclusion to #213's choice
of center. Write L(q) for distance to the union of these crosscuts.
Its t-neighborhood has area O(Rt+t²), by covering each arc with
O(1+length/t) disks of radius 2t along an arclength subdivision.
In the containing disk the integral of L(q)^(−1/3) is O(R^(5/3)):
on 2^(−k−1)R<L≤2^(−k)R the bound is O(R^(5/3) 2^(−2k/3)),
and L>R costs O(R^(5/3)). The cuts themselves have zero area.
Discarding W(q)≤L(q)^(−1/3) therefore loses vanishing common mass.
Together with the two exclusions in #213 this still leaves an allowed
center for small R. Now L(q)>W⁻³=δ. For abstract paired arcs without
such crosscuts omit this exclusion and the other-endpoint conclusion.

## A fixed probe through all turns

Use the [proper radial crossing C](2026-12-13-net-exit.md) of the full
radial range [a,b] of A, now oriented from a to b. Write α,β for
the endpoint lifts. The two original A endpoints have lift difference
at least W−1/2. Choose the one farther in lift from β as P. Translate
and if necessary reflect the angle coordinate so P is at 0 and
β≥W/2−1/4. Its radius p is strictly above d by the center choice.
It is strictly below b, since at the top wall A lies between the two
translates of C by one turn and β>1.

There is a window I=[l,l+W/40] in [W/10,11W/40] staying at least W/16
from α and at least W/8 below β. Use l=1/4 times W if α≤3W/16 and
l=W/10 otherwise. This is safe_window. In particular every C contact
over I has the claimed absolute net first-exit bound to both radial
extrema, in either parameter direction.

If a≥δ the entire C stays above or on δ. Its angular range includes
I by β and the horizontal comparison at P with C shifted by −1.
If a<δ let the terminal stem be C from its last hit of δ to b.
If this stem attains any angle at or below the midpoint of I then it
traverses the upper half of I. In both situations a passage above or
on δ spans W/80≥250m¹¹ turns inside I after trimming. Extract at least
100m¹⁰ disjoint windows of width m with integer endpoints and one-turn
gaps. This gives the angular case by §3 below.

Otherwise take every integer j between l+W/160 and l+W/80. There
are at least 124m¹¹ such integers. Use C in its original lift and the
point Pⱼ=(j,p), a copy of P. This point is strictly on the right of
C: P is right of C−1, the successive translates are ordered by strip
separation, and j≥1. The top point (j,b) is on the left of C. The
stem misses the upward vertical ray from Pⱼ.

**Cap separation.** Close C on its right by the two wall segments and
a vertical line far beyond C and all the probes. The Jordan loop has
nonzero index at Pⱼ. For each component of C above δ other than the
stem, replace its arc by the straight segment between its two δ ends.
The initial part before reaching δ is left unchanged. The resulting
closed path misses the entire upward ray from Pⱼ: the top closing
segment starts at β>j. Its index is zero. These replacements are
continuous even with infinitely many excursions, since disjoint
parameter intervals have image diameters tending to zero by uniform
continuity. Excursions of height less than (p−δ)/2 above δ can all be
replaced in a single straight homotopy below Pⱼ. Only finitely many
others remain. By index additivity some original excursion closed by
its reversed base segment has nonzero index at Pⱼ. It is a simple cap
and contains Pⱼ strictly inside its disk. In particular its arc hits
the upward ray above p.

## Why the caps are nested even in the plane

Translate each selected cap by −j. All these lifted disks contain
(0,p). Their open arcs are disjoint by planar injectivity of C and
the distinct translations. Each base has length less than one turn
by the one-sided excursion lemma applied after inversion about the
center. Thus two translates of the **same** cap have disjoint bases.
Caps with disjoint bases and disjoint arcs in the upper half-plane
have disjoint interiors by Jordan separation. Consequently no original
cap was reused. Distinct excursions could in principle share a δ
endpoint, but shifted endpoints cannot coincide for different j by
planar injectivity. The bases cannot interleave. The translated disks
are therefore strictly nested, with consecutive bases strictly nested
as intervals.

Each closed disk is disjoint from its own nontrivial integer translates
by the same disjoint-base argument. Hence polar projection embeds it.
The planar disks are nested as well. If two original arcs shared a
δ endpoint, the projected inner base endpoint would coincide with a
projected outer base endpoint despite strict inclusion in a base of
length less than one turn. This is impossible. In particular the
selected subarcs are genuinely disjoint including their endpoints.

In Γ intersected with the open exterior of the δ disk, each selected
open cap is a component, since its two endpoints are on the circle.
P is not on C in this case: as an endpoint of A it could only be an endpoint of C, whereas a<p<b. The component through P cannot meet the cap arc or the closing base.
It is inside the disk by connectedness. In particular both directions
of the actual Jordan continuation from P must hit radius δ before
escaping the disk. The base itself is never used as a genuine contact.

The chosen end crosscut through P stays strictly above δ and misses
the cap arc: its interior avoids Γ, and the opposite endpoint is on
the disjoint other flank. Hence the whole crosscut stays inside the
same disk. The component of Γ above δ through that opposite endpoint
is trapped by the same argument. Both directions from either endpoint
reach the δ circle before escaping, including the continuations outside
the two flanks. This uses the global Jordan curve, since a cap already
provides points of Γ on that circle.

## 3. Matching the whole return

If at least half the caps have angular span ≥3m, take one proper
angular crossing of width m with integer ends from each such cap.
Indeed the original angular range contains j and extends at least
3m/2 to one side, so use [j,j+m] or [j−m,j] inside I. In either angular case translate the windows to [0,m] and
use the log-radius box [log(δ/2),log(3R)] as in #213. With m² angular
and m radial divisions the B=m³ grid gives at least m matched
passages by #212.

Otherwise take the short caps. These remain strictly within 3m of their
respective j and thus inside I. After translation all lie in the box
[−3m,3m] × [log δ,log(3R)]. There are at least 62m¹¹ of them.
Use m² by m divisions. Orient each from its left base endpoint to its
right and order by inclusion of the disks.

The proof of #212 applies to the whole caps. In the closed upper
half-plane an intermediate cap separates the inner and outer arcs,
including their endpoints, because the inner base is strictly inside
its base and the outer endpoints are outside. Thus a straight segment
between tile hits meets every intermediate cap. For two disjoint
gate tiles, the bounded disk between two gate passages remains in
the box by convexity. Every path across it between the two passages
meets any intermediate cap. The rectangle-duality proof of #212
therefore supplies an intermediate passage in the same run. This is
the only change of separation needed in that argument.

Each cap reaches above p>d. Its two initial radial legs from the
base to first d are disjoint. Apply #212 separately to each leg
family in the same angular box with log radii from log δ to log d.
Their orders at the bottom are the nesting order and its reverse.
Thus each of the three lists of signatures partitions the same
index set into at most 13B³ consecutive blocks.

### First and last visits

Use closed tiles and a fixed total priority for ties. For any two
distinct tiles G,H consider only caps meeting both, an interval of
indices. Suppose H wins ties. The comparison of first visits changes
at most twice. Otherwise four caps in endpoint order alternate G,H,G,H
or its reverse. Take the prefixes ending at the first hit of either tile.
Join the two strict G-first ends by a simple broken line through the
interior of G, avoiding H. Indeed the ends are distinct points of G
outside H, the tile interiors miss all other closed tiles, and one can
choose an interior point off the line between the ends. The prefixes
and bridge form a simple crosscut from the bottom wall to itself,
allowing zero-length prefixes at starting hits. Its interior is above
the wall. The two H-first prefixes miss this crosscut, including at
ties. Yet they start on opposite sides of it and end in the connected
tile H disjoint from it. This contradicts separation in the closed
half-plane. Reversing the cap direction proves the last-visit assertion.

Thus at most 4B² additional cuts suffice for the two orders once
whole masks agree. The combined partition has at most 47B³ blocks
by joint_budget. Even retaining only one traversal orientation relative
to the original parameter within a largest block leaves at least m
caps. The first and last lists do not specify the interleaving of
repeated visits.

## Remaining obstruction

No regularity of the winding arcs was assumed. The enclosure is a
constraint on the actual continuation, but it allows that continuation
to return below δ. Matching entire caps and their first and last lists
does not yet force four protected contact windows. The angular branch
also retains the [eighth-turn alternative](2026-12-13-net-exit.md).
C4 and ROOT remain open.
