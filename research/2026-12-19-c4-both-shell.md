# Exact radial scales for the two-prediction jump

**Conditional paper argument.** See [the formal scope](2026-12-19-c4-radial-proof.md)
for the part checked in Lean.

This is a paper argument combining [jump-record](2026-12-19-c4-jump-record.md) with a planar
crossing. The exact running-radius refinement was also obtained
independently by the scale researcher.

## Hypotheses and conclusion

Use the two exterior parent levels of [side-jump](2026-12-19-c4-side-jump.md) §5, in a common
arbitrarily small real chart at a shared tip. In the short ordered
diagonal coordinates a<b, write A=γ(a), B=γ(b) and

    G=A+(1+i)(B−A)/2,       H=A+(1−i)(B−A)/2.

Use the binary test of jump-record, namely the indicator of

    (h,j)=(−1,0)   and   s−r=0,

with each pair read in the appropriate exterior or interior
chart. A contact is active when the two side readings of this
indicator differ. Each active contact has one actual prediction Z,
with parameter g strictly before a or strictly after b. The other
prediction Y is either exterior or interior. In the interior case
the positive arc A→B closed by BA has index one at Y. All these
facts, including relative closedness and separation of the types on
the genuine open triangle, are from jump-record. Square exclusion
rules out simultaneous contacts.

Require connected parent tails at both levels in that chart tending
to the common tip, so on their diagonal projections the indicator
takes the two different values and these projections avoid the
active set. It is enough to have the small compact continuations in
the last paragraph of the gauge construction below.

For every sufficiently small positive d there is an active hit
with the following properties, written for an earlier g (reverse
parameter order for a later g):

    g<a<b,      max_{g≤t≤b}|γ(t)−B| = d,
    |Z−B|=|Z−A|=|A−B|/√2.

At this hit the function |γ(t)−B| does not have both a local
minimum at g and a local maximum at a. In particular there are
arbitrarily small perturbations of at most one of g,a to u,v,
respectively, such that

    u<v<b,       max_{u≤t≤b}|γ(t)−B| = d,
    |γ(v)−B| > √2 |γ(u)−B|.

If Y is interior, take W=γ(w) on A→B beyond Y from Z by
jump-record. Then g<a<w<b, and the same perturbation, made
sufficiently small, gives simultaneously

    u<v<w<b,       |γ(u)−W| > √2 |γ(u)−B|.

Indeed |Z−W|>|Z−Y|=|A−B| already holds strictly. This conclusion
uses one denominator chord, with the two strict retreats measured
from its opposite ends. The actual hit Z and W are kept separate
from the perturbed marks, which are not asserted to be predictions.
The exterior alternative does not yet yield W.

## A gauge fixed near contacts

Take a closed small triangle l≤a≤b≤r, inside a slightly larger
chart in which all actual predictions have unique nearby real
parameters. Work on its open interior. The closed active set
relative to a<b has continuous real g, since the actual prediction
is locally specified by its type. Add the diagonal and put g(a,a)=a.
This gives a closed subset of the compact triangle and a continuous
function there by inverse continuity. Use a continuous real extension
g̃ into the larger parameter interval. On the whole triangle put

    Q₋(a,b)= max_{min(a,g̃)≤t≤b}|γ(t)−B|,
    Q₊(a,b)= max_{a≤t≤max(b,g̃)}|γ(t)−A|.

Both are continuous by linear reparametrization on a fixed interval.
Both vanish on the diagonal and dominate |A−B|. Interpolate between
them by a continuous weight off the diagonal, equal to the minus
choice for g̃≤a and the plus choice for g̃≥b (linear between).
Call the result Q. It is continuous also at the diagonal by the
two bounds. In particular it is positive off the diagonal.

At every earlier active hit there is an entire open rectangle about
(a,b) on which Q depends only on b. Indeed g<a and
|γ(g)−B|<|γ(a)−B|. Fix a short interval about g ending strictly
before a on which every radius is strictly smaller than this latter
radius, with margin. Nearby pairs still include the *fixed* parameter
a in their full running interval, have g̃ inside that short interval,
and have the same strict comparison about their moving center. Thus
the moving lower limit can be replaced by the fixed right end of the
short interval. The later case gives dependence only on a.

The exact level Q=d contains a compact connected set joining the
two opposite bit regions. Here are details, since Q need not be
monotone on slices. Choose a point on each parent tail off the
diagonal. Join these two points by a fixed straight path in the
open triangle, with strictly positive minimum Q. For any d below
this minimum choose a witness on each tail so close to the common
tip that their straight join lies strictly below d. On each side
join its witness to its fixed point by a path in the open region
with the appropriate bit, possible by connectedness of the tail
and local constancy off the relatively closed active set. Interpolate
linearly between these two paths at corresponding times. The
resulting rectangle lies in the open triangle, and the scalar Q−d
has opposite strict signs on the two straight edges. The planar
crossing lemma gives a compact connected subset of the zero set
reaching both other edges. Its image is the required connected set.

One may alternatively start with nested compact connected parent
stages reaching the specified witnesses and a fixed genuine anchor,
on which the chart conditions are known only sufficiently near
collapse. Trim each late stage from its small witness to a fixed
small positive leg length ε, staying below ε, by compact clopen
separation. The finite partitions of [paired-level](2026-12-15-c4-paired-level.md) §5 keep the
whole trimmed set inside the prescribed parameter chart, taking
ε small enough. Long-gap type and rounded level are locally
constant on this small collar. The two far endpoints in the
rectangle argument now vary, but lie in a compact subtriangle of
positive gap by uniform continuity, so their straight joins have
a common positive lower bound for Q. The same proof applies.

## Transfer on the exact level

Suppose every active hit on Q=d in the open triangle had both
specified local radial extrema, with reflected conventions at
later hits. Off active hits on this level keep the ordinary bit.
At an earlier active hit choose its bit from the side of the
inward radial disk about B, as follows. Near Z the curve avoids
the open disk of radius |Z−B| about B by the local minimum and
inverse continuity. Its intersection with a sufficiently small
open ball about Z is nonempty, connected and off the curve, hence
lies on one Jordan side. Take the chart bit for that side. The
other prediction stays strictly on its own side locally.

On the fixed-b slice this assigned bit is locally constant near the
hit. The potentially contacting prediction for any nearby a′ has
radius |γ(a′)−B|/√2 at most |Z−B| by the local maximum. If it
hits Γ it must have the same radius, and its disk side agrees by
restricting the ball. At nonhits it lies on the chosen side by
closure and openness. All nearby hits of this prediction are of
the same active type by relative local constancy on the contact
set. The same slice argument applies at later hits with a fixed.

To see joint local constancy **relative to Q=d**, start at an
earlier hit and follow the maximal closed interval of earlier
active points at its fixed b on the level containing a. Its right
endpoint t is strictly below b because Q vanishes on the diagonal.
It is an earlier active point by relative closedness. The interval,
possibly a singleton, is covered by open rectangles where Q depends
only on the second coordinate and where there are no later active
points. By compactness their union contains a thin open rectangle
about the whole interval, still with those properties: on each
horizontal slice Q is locally constant throughout, hence constant.
Take a* just beyond t inside the rectangle which is not active,
possible by maximality and absence of later hits. Shrink the
vertical width so that the bit along the fixed a* is the same
off-active value. For every point of Q=d sufficiently close to
(a,b) the entire horizontal join to that fixed a* stays in Q=d.
The assigned bit is locally constant along this join by the slice
argument, so equals the fixed value. This proves joint constancy
there. For a later hit use vertical slices toward the diagonal.

This constructs a locally constant bit on the level, impossible
on its connected crossing. Hence an active hit with a failed
extremum exists. The final perturbation preserves Q's stated
full running radius because at g the radius is strictly below
the radius at a; moving that lower endpoint slightly cannot
alter the maximum. When perturbing a alone neither endpoint
of the running interval moves.

## Scope

Replacing the binary test by any single h threshold in jump-record
gives the earlier strict retreat at every exact full running radius.
Likewise the j threshold gives the later one. No second-prediction
index is asserted for these single-coordinate versions. One may
also use |A−B| itself as the gauge for an open (not exact) shell,
since on a connected horizontal interval of earlier active hits
with the local extrema the radius is constant. Follow to a nonactive
point just beyond the interval inside the open shell and transfer
horizontally as above. An analogous argument works for later hits.
