# Matching genuine subpassages across turns

This is a paper-level extraction on the original curve from
[net first exits](2026-12-13-net-exit.md). The difference from matching
individual contacts is that we keep the endpoints **and a connecting
passage** in prescribed cells. The topology needs no regularity of
the curve or radial graph hypothesis. [Lean](../SquarePeg/PassageTransfer.lean)
checks the finite transfer from interval covers, the budget and angular
padding.

## 1. A family on each flank

Use the proper radial crossing C and interval J of §1 of the net-exit
note. For each genuine flank with angular range H≥16π we have
|J|≥H/12. Fix W a positive integer multiple of 2π. Inside J choose
N disjoint closed angular windows of width W, their left ends differing
by multiples of 2π. For W=o(H) we can take N of order H/W by leaving
one turn between windows.

C traverses J. On a traversal between angular extrema take a proper
angular crossing of each window (first arrival at the far wall, last
departure from the near one). Orient them from left to right. These
are disjoint subarcs of C because their lift ranges are disjoint.
Translate their angles into [0,W]. The resulting proper crossings in
the rectangle [0,W] × [a,b] are still disjoint by planar injectivity.
Here a,b are the original radial extrema. They avoid the radial
walls because the two C endpoint lifts lie outside J. Every point
retains the net angle bound H/8 to **each** first radial exit along Γ.
Number the crossings by radial order from bottom to top, beginning at
zero. The numbering need not follow time or turn number.

## 2. Simultaneously preserving passages between cells

Use a grid of B closed rectangular tiles covering the rectangle, with
disjoint interiors and shared edges allowed. Include a tile in a mask
when it is met, even just on its boundary. A pair of disjoint tiles E,F
can serve as gates. Count every subarc between the gates with one
endpoint on each and interior disjoint from their union, in either
direction. Call this a passage between the gates. For this signature
record E,F and the set of tiles hit by the **open** passage. Also
record the closed mask of each whole crossing as a separate signature.

**Claim.** There is a consecutive block of at least
floor(N/(13 B³)) crossings in radial order realizing exactly the same
signatures. This concerns existence, without equality of multiplicities.

For the whole crossings, a tile hits an interval of indices: a segment
in the tile between two hits must meet every intermediate crossing by
strip separation. So there are at most 2B+1 runs of identical masks.

Fix E,F. Only finitely many passages occur: their parameter interiors
are disjoint on each crossing, and the positive distance between the
gates and uniform continuity bound the number. Their interiors are
pairwise disjoint, though adjacent passages on one crossing can share
a gate endpoint. Collapse the two closed rectangular disks to distinct
points in the sphere. The quotient is a sphere: inside disjoint slightly
larger homothetic rectangles one can collapse each inner rectangle by
a radial map linear along the remaining radial intervals and fixed on
the outer boundary. The passages become internally disjoint simple
edges between the two points. They have cyclic order, cut to a linear
order at the face containing infinity. This follows by Jordan separation
for two edges and insertion of each further edge inside one face.

For any other tile G, the part outside E and F is connected, since it
contains the open tile and differs from it only on the boundary. It
avoids the two poles. The edges it meets form a cyclic interval:
otherwise two missed edges separate two of its hits. Gate tiles
themselves have no open hits. Thus cutting the list gives at most
2B+1 runs with identical open masks, even if a hit is a tangency.

**Why the indices in one run form an interval.** Take two of its
passages on crossings i and k, i<k. Their endpoints are distinct.
In the original plane the bounded region between them away from the
two gates is a closed quadrilateral, with the other two sides on the
gate boundaries. To see this, remove the two gate interiors from the
sphere, leaving an annulus. Cutting along the two disjoint spanning arcs
gives two disks. Use the one missing infinity, corresponding to the
linear interval between the edges in the cut order. It lies in the
original grid rectangle by convexity and the Jordan boundary theorem.

For i<j<k every path across this disk from the i side to the k side
hits crossing j by separation in the original rectangle. Rectangle
duality gives a connected compact part of crossing j inside the disk
joining the two gate sides. Since j is an embedded interval, this
contains a genuine subarc; trim it between its last departure and
first arrival. Its interior misses both gates and both bounding
passages. Its edge is between the original two in the cut order, so
it is in the same run. This proves the assertion even when the list
of crossing numbers along a run is not monotone.

With at most B² gate pairs, the signatures are now represented by
at most M=(B²+1)(2B+1) integer intervals with their signature tags.
A tag can occur on several intervals. Divide the N indices into
2M+1 successive blocks of length floor(N/(2M+1)) and a remainder.
Some block misses every left and exclusive right interval endpoint,
so all signature memberships are constant there. Since 2M+1≤13B³,
the claim follows. This last counting step uses no bound on the
number of folds inside a tile.

## 3. What transfers to the actual curve

Choose any two points of one selected crossing in disjoint tiles.
Inside their intervening subarc trim to a passage between these gates.
On **every** other selected crossing there is a genuine passage with
endpoints in the same gates and the same open mask. In particular,
in both directions every point of the trimmed passage has a match
on the other passage within the angular and radial grid widths e and d.
Gate endpoints match by their own tiles. Polar projection changes
distances by at most d+be. Only the part after trimming is promised.

For example, if the original untrimmed subarc stays within radial
error ε of a profile f of modulus ω, every point of the new passage
has error ≤ε+d+ω(e) on the same lifted chart (extend f to the chart
if necessary). If the original endpoint angles x,y satisfy x+e<l<r<y−e,
the new passage admits a genuine proper crossing of [l,r] by continuity.
Separate windows may use separate copies even if their original
parameters overlap. This does not manufacture an initial profile.

For fixed W=6π and a P by P grid with P=floor(N^(1/7)), the retained
block has Ω(N^(1/7)) disjoint crossings, angular error O(N^(−1/7))
and radial error O((b−a)N^(−1/7)). This applies separately on both
original flanks at the common center, with N at least of order R⁻²
in the [paired winding setting](paired-boundary-winding.md).
If longer passages are needed take m=floor(H^(1/11)), W=2πm,
m² angular and m radial divisions. Then N is of order H/m, B=m³,
and the retained size is Ω(m) with errors 2π/m and (b−a)/m.
For m≥2 put c=max(a,b exp(−√m)). Use m−1 equal log-radius intervals
from c to b and a core interval [a,c] only if a<c. Then B≤m³.
Points strictly above c have matches with radius ratio at most
exp(√m/(m−1)). For an endpoint at c this estimate requires choosing
the upper gate at the outset.

## 4. Application to the exceptional jump

Apply §3 of the net-exit note to one of the selected **whole**
crossings. Under square-freeness it gives either the connected
fourth-completion sweep there or genuine contacts π/4 apart with
radius ratio >√2. In the second case use their tiles as gates for
e<π/8. They are disjoint. Every other selected crossing now has an
actual passage joining the two approximate witnesses, matching the
trimmed connecting trace including its folds at grid resolution.
The endpoint angle difference is within 2e of π/4. For original
larger and smaller radii u,v, the corresponding new endpoint radii
u',v' satisfy u'−√2 v' > −(1+√2)d on the linear grid.
This is stronger than independent contact recurrence, especially
when the original connecting trace stays in a narrow tube.

It still does not preserve visit order inside the passage, the strict
ratio margin, or relative precision deep in the core. A passage may
take a long angular detour between the two gates. Neither the existence
of a protected contact box nor a forced intersection with the completion
sweep follows yet. C4 and ROOT remain open.
