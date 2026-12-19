# A record obstruction for diagonal jumps

**Conditional paper argument.** See [the formal scope](2026-12-19-c4-radial-proof.md)
for the part checked in Lean.

Use the small ordered diagonal chart of [side-jump](2026-12-19-c4-side-jump.md) §5, with A=γ(a), B=γ(b),
G=A+α(B−A), a<b and h,h′,j,j′ as there. No condition on reverse
triangles or on H is assumed. Work on a small open interval J about a
putative common tip. Choose it so that all actual predictions have
unique real lifts inside a slightly larger interval I, and suppose

    |γ(v)−γ(w)| ≤ √2 |γ(u)−γ(w)|    (u<v<w in I).       (L)

Thus inward radial retreat *from a later center* has factor at most
√2. This is only a one-sided three-point estimate. Then the exterior
h is constant on all strictly exterior predictions over J.

Indeed extend h by h′ on the interior. At actual predictions with g>a
the two readings coincide, so closed pasting gives local constancy off
the relatively closed set g<a. At such an earlier hit fix b and put
r=|G−B|=|A−B|/√2. For every u<a in I, (L) gives |γ(u)−B|≥r.
For every a′ near a, (L) on (g,a′,b) gives |γ(a′)−B|≤√2 r.
Thus all G(a′,b) lie in the closed disk of radius r about B. Inside
a small open ball about G the curve lies outside the corresponding
open disk, by inverse continuity. The intersection of the ball with
that open disk is connected and nonempty and hence lies either in
the interior or in the exterior. The same closed side contains the
closed-disk portion of the ball by taking radial limits.

At each earlier hit define the selected reading to be the chart of
this inward disk side. It is independent of ball size by nesting.
For nearby earlier hits at the fixed b the radius must be the same
by the two inequalities just proved, and their inward disk sides
must agree by restricting their balls to this first ball. For nearby
nonhits this chart agrees with the existing reading. Since every
nearby actual contact is still earlier, the selected reading is
locally constant on the a slice, hence constant there. Denote this
constant by h₀(b).

To check local constancy in b no moving disk choice is required.
At a given b take a just before b at the first entry into a sufficiently
small closed disk centered at B, traversing the incoming parameter arc
from the left endpoint of the working interval I. Here take I closed,
or work with its closure inside the available lift chart. By injectivity
and compactness a belongs to J and all earlier points of I are at
least |A−B| away from B. There is no earlier hit at this pair, because
its required distance is |A−B|/√2. The same holds locally by relative
closedness. The pasted reading at this fixed a stays constant as b
moves slightly. Consequently h₀ is constant throughout J.

The reflected bound |γ(u)−γ(v)|≤√2 |γ(u)−γ(w)| gives the same conclusion
for j by fixing a and using a last exit before the later arc leaves
the disk for good. Either single estimate excludes the two opposite
levels at a common tip, since both exterior readings differ there.

In particular, in every neighborhood of a common tip both three-point
ratios exceed √2 strictly somewhere (possibly at different triples).
The proof also localizes the failure: some earlier hit in that
neighborhood has no simultaneous local radial minimum at G and local
radial maximum at A about B. Otherwise the disk-side choice works
locally without (L), since the same-radius identity follows from those
two local extrema. Reversing gives a later hit with the analogous
failure. No constant excess over √2 is claimed.

## A connected length gain without the record hypothesis

Use a compact connected space T of pairs of parent diagonals, first
with exterior readings (h,j)=(−1,0) and second (0,1). Interpolate in
the open short real parameter triangle, continuously over T. The
right prediction H=A+β(B−A) has readings (r,s) or (r′,s′) as in
side-jump §6, with both interior readings zero on each of the given
parents (H is the genuine middle point D and both acute indices
vanish). Only the two original parents require these statements.

For either prediction, its exterior ordered pair of readings at
a contact equals the interior pair plus

    (−[contact earlier than a], [contact later than b]).

For H this follows from the identical gap correction in the swap
formula since the changed eighth-turn offsets cancel. Away from
contacts take the sector bit defined by

    (h,j)=(−1,0) AND s−r=0,

using the corresponding interior readings whenever applicable.
At middle hits of either prediction use their common values. The two
ends have bits 1 and 0. Assume no simultaneous contact. At a contact
compare the bits using respectively the two charts there; call it
active if they differ. Activity and both chart bits are locally
constant on the compact contact set since the other prediction is
strictly off the curve. The active hits are outside hits, and each
is of one of four types specified by the actual prediction, the
sign of the other prediction, and further clopen labels specifying
which end is outside and the direction of the bit change.

More precisely, use the signed distance positive inside as scalar
residual for whichever prediction is actual. On each clopen type
weight its scalar degree by (exterior bit minus interior bit).
The weighted total on each interpolation interval is 1: isolate
disjoint neighborhoods of the finitely many clopen types on the
compact interval, take a finite disjoint union of intervals covering just the active roots there
with noncontact endpoints, and telescope the bit changes over
these intervals. On the remaining parts the bit pastes continuously.
This includes intervals wholly made of roots. Compactness gives
local constancy of each clopen fiber degree over T by the same
isolating intervals with endpoints kept off zero. As in side-jump
§3 some connected component of active hits projects onto all T
(otherwise a finite clopen refinement would have zero total).
Its type and all the displayed chart data are fixed.

If the other prediction is exterior we obtain the exterior triangle,
positive order for G actual, reverse order for H actual. Otherwise
the arc A→B closed by BA has index exactly one about the interior
prediction. In fact for G interior its angular change along the open
arc is

    ψ(B,G)−ψ(A,G)+g(A,B) = 1/4+j′−h′,

whereas along the straight A→B it is 1/4. For H the open change
is 3/4+s′−r′, the straight change −1/4. Thus the indices equal
j′−h′ and 1+s′−r′ respectively. At an active H contact with G
interior the bit requires (h′,j′)=(−1,0). At an active G contact
with H interior it requires s′−r′=0. This proves the assertion
without any exclusion of reverse triangles elsewhere.

Write Z for the actual outside prediction, Y for the interior one.
On the connected compact set just selected, test the bearing

    (γ(a+t(b−a))−Y)/(Y−Z),      0≤t≤1,

against the positive real ray. The closing straight segment avoids
this ray, since the segment is on the perpendicular bisector of
ZY. Each fiber thus has signed ray degree one by the above index
(using imaginary part localized to positive real part). All roots
are interior and avoid zero uniformly by compactness. A second
clopen projection gives one compact connected space of actual
W on the open arc A→B covering this entire selected component,
with W=Y+λ(Y−Z), λ>0. Hence

    |ZW|=(1+λ)|AB|,   |WA|=|WB|>|ZA|=|ZB|=|AB|/√2.

In particular the longer chord has an endpoint outside (a,b) and
the other strictly between them. On any compact stage the length
factor exceeds one uniformly; it need not do so in the limit.

## Arbitrarily thin radial shells

Assume that both opposite exterior levels occur arbitrarily near one tip,
each along connected parent sets spanning all sufficiently small *positive*
values of the gauge below inside a fixed small chart. For example it
suffices for each level to have a connected tail there with the tip in
its closure. Mere sequences without connectedness need not supply this
additional hypothesis. Set

    R(a,b)=max { |γ(z)−B| : a≤z≤b }.

This is continuous by parametrizing the moving interval linearly and
taking a maximum on the unit interval. Fix a compact interval of b
values containing the tip in its interior, itself strictly inside the
working open chart. For any sufficiently small 0<d<D consider the
open shell d<R(a,b)<D over that interval of b. Both parents occur
in this shell by the hypothesis, after choosing the b interval and
parent tails compatibly. The shell in each a slice is a nonempty open
interval, with distinct end values d and D, by continuity and monotonicity.
Indeed a uniform short backward gap within the chart has chord length
bounded below by compactness and injectivity, and R→0 at the diagonal.

There is an actual earlier hit g<a in **each** such shell where the
radial maximum condition at A or minimum condition at G about B fails.
One can even require h′=0 there when the two parent readings are −1
and 0. Otherwise take the binary test h≥0 or h′≥0. It pastes except
at earlier hits with h′=0. On these exceptional hits use the local
disk choice of the first section, valid by the two local extrema.
This gives constancy of the bit on each open a slice.

No slice can consist entirely of exceptional hits. Otherwise each a
in it would be a local maximum of the real function |γ(a)−B|. Such
a continuous function is constant on an interval: if two values
differ, an intermediate level at the boundary of the higher open
superlevel has arbitrarily close strictly larger values. The constant
would be at most d by taking the end limit with R=d. But adding
points at radius at most d to the terminal subarc with maximum d
cannot increase that maximum to D. This contradiction supplies a
nonexceptional a on every slice. Holding it fixed on nearby slices
gives local constancy of the bit in b, since the shell is open and
the exceptional contact set is relatively closed. Constancy over
the interval of b contradicts the opposite parent readings.

In particular the strict retreat |γ(v)−γ(w)|>√2 |γ(u)−γ(w)|
occurs in every such shell with w=b and v=a or arbitrarily close
to a, and u=g or arbitrarily close to g. Perturb the failing extremum
alone and keep the other parameter fixed. The shell restriction is
on R(v,w), not on the longer parameter interval [u,w]. Reflection
gives the companion assertion with j, later hits and running maximum
from the earlier center. By shrinking the shells about a fixed
positive radius one gets an actual hit at that radius by compactness,
without claiming persistence of the strict failure there.

Thus even a scale-dependent bound by √2 on a sequence of open shells
of arbitrarily small positive widths suffices for the corresponding
one-sided exclusion. A bound strictly larger than √2 with limit √2
does not give the non-strict inequality used here.
