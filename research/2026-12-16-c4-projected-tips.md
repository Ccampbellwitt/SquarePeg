# Two exterior families must share a limiting point

Assume square exclusion. Take two connected sets of genuine direct
triangles with P exterior and C,D,B in positive order, as in
[the exact selector](2026-12-16-c4-exact-selector.md). Use bounded
continuous real lifts c<d<b<c+1 on each, available as explained in
[the acute calculation](2026-12-16-c4-acute-exposure.md).
Suppose each has two sequences of witnesses of one of these types,
with its own real numbers a,h.

    Type       first limit of (c,d,b)       second limit
    C          (a,a+1,a+1)                  (h+1,h+1,h+1)
    B          (a,a,a)                      (h,h,h+1)
    D          (a,a,a+1)                    (h,h+1,h+1)

If the genuine relative closures of the two families are disjoint,
then **one limiting point of the first is a limiting point of the
second**. Here genuine relative closure allows every positive-size
limit. Neither family has to be a path and each may have other ends.
The conclusion includes coincident tips within a family. It does
not give a shared pair of actual vertices at positive length.

## Projecting ordered pairs

Use the strip of lifted pairs (s,t) with 0<t−s<1. The four
projections of interest are

    X=(c,d),     Y=(d,b),     Z=(c,b),     Z*=(b,c+1).

X and Y always have disjoint relative closures even when taken
from one family, and so do Z and Z*. Indeed an ordered side U,V
predicts U+i(V−U) and V+i(V−U). At X these are P and B.
At Y they are C and P. Reversing an ordered diagonal exchanges
the exterior and the actual completion. An interior point of
the strip fixes distinct actual marks, hence a nonzero leg.
The other two points follow continuously from those marks
and the chosen projection. The limiting missing point remains
exterior by square exclusion. Thus equal projections of the
same kind from different families are excluded as well, by
disjointness of the genuine relative closures. All these
statements allow arbitrary integer translates of either pair.

## Boundary access in the projected strips

For one permitted comparison take the two relative closures E,F
in the open strip. Each is bounded and connected. For any choice
of the stated translates, if the two traces have no common boundary
endpoint among those prescribed, there exist disjoint paths with
exactly the prescribed ends in the closed strip. The paths can
depend on the comparison. They need not consist of triangles.
In particular we must address additional boundary accumulation,
which prevents a direct appeal to crossing for approximate ends.

Use horizontal coordinate s and vertical coordinate y=t−s. At
either boundary line there is the following smallness property.
For each ε>0 some closed collar relative to the open strip has
a finite relatively clopen partition of each image closure in it
into pieces of horizontal diameter <ε. Indeed a small gap to either
boundary forces small physical distance between the two projected
marks, hence uniformly small legs for the triples. Use the finite
clopen partition in [the finite barriers](2026-12-15-c4-paired-level.md) §5 on the actual triples, then
pull back to the strip. The third actual mark is a continuous
function of the given two, including in the relative closures.
Lift the short parameter arcs of the first mark to real intervals,
splitting by translate, of which only finitely many are needed by
boundedness. This gives the stated partition.

Take bounded open neighborhoods U,V of E,F with disjoint relative
closures in the open strip. Choose them narrow enough that at each
of a sequence of collar depths δ_n decreasing strictly to zero,
the parts of U and V in each closed collar have connected subsets
of horizontal diameter <2^(−n). More explicitly, use the preceding
partitions at diameters <2^(−n−1) and depths δ_n<1/4. The pieces
are relatively closed in the open strip, so give them pairwise
disjoint open neighborhoods of horizontal diameter <2^(−n).
Require U in each closed collar to be in the union of its prescribed
neighborhoods, and likewise V. These open requirements on U,V
intersect to open sets because the collars are locally finite in
the open strip. Retain only the component containing E or F. The
resulting open connected sets are path connected.

For each horizontal seam of height δ_n or 1−δ_n, take the two
compact disjoint traces of the relative closures of U,V. Their
union in the line has finitely many monochromatic runs. Group
points of one color whenever there is no point of the other
between them. Distinct nonempty traces have positive separation,
so only finitely many color alternations fit. Add the closed
interval hull of each run to its own color. Such links miss the
opposite open set and its links, also on different seams.

For each prescribed endpoint independently take paths in its color's
open set from a fixed point of that color to successive witnesses
tending to that endpoint. Ignore finitely many initial seams so the
fixed point lies outside the collars. For every fixed seam on the
chosen side, the path eventually has a last hit of the seam, and
the remaining tail is in the corresponding closed collar. By a
diagonal subsequence the run of this last hit stabilizes at each
seam. Now concatenate an initial path to the first stabilized run,
then for each n the segment of one sufficiently late path between
its last hits of seams n and n+1, joining the prescribed endpoints
in the stabilized runs by horizontal links. The last hits occur
in the stated order by continuity. The chosen segments tend
uniformly to the prescribed endpoint. They lie in collar n, have
horizontal distance <2^(−n) from their own witness by the connected
tail property, and we may take that witness within 2^(−n) of the
endpoint. The joining links between these segments also shrink
to the endpoint, since both ends do. Thus the concatenation extends
continuously there. It is disjoint from every construction for the
other color inside the strip.

Joining the two paths in each color at the fixed point gives
the asserted pair. The constructions for distinct ends of a
single color need not be disjoint.

## End order

Orient each crossing from gap zero to gap one. Allow path reversal
and integer translation separately on each projection. Use the
following notation for the horizontal coordinates of its ends.

    F    lower a    to upper h
    R    lower h+1  to upper a
    T    lower h    to lower a

Substituting the limits gives the table below. The unused fourth
kind is a return along the upper boundary.

    Type       X       Y       Z       Z*
    C          R       T       R       F
    B          T       F       F       R
    D          F       R       upper   T

Disjoint bridges cannot have strictly opposite orders on the two
lines. A disjoint bridge cannot start strictly inside the interval
of a lower return, and two disjoint lower returns cannot strictly
interlace. These crossing facts use [StripPair](../SquarePeg/StripPair.lean)
and [StripReturns](../SquarePeg/StripReturns.lean). The proof for
returns applies a half-plane test to the quotient
(P(x)−Q(y))/(P(x)−Q(1)) for the two paths, assuming disjointness.
The Lean convention uses real part for gap and imaginary part for
horizontal coordinate. `Apart` allows common boundary endpoints by
asking for the paths only when the two pairs of ends are disjoint.

Comparing F and R within any one family gives a−1≤h≤a. For two
B→C-long witnesses of the same family, with all three parameters
tending to a and h respectively, X and Y instead give lower
returns with the same ends. A unit translate would interlace
if |h−a|>1, so |h−a|≤1.

Now assume the two families in the table have no shared tip
modulo one. Call the pair F₁,R₂ or R₁,F₂ an opposed comparison,
and F₁,F₂ or R₁,R₂ a parallel one. The available comparisons
are as follows, with the acute family placed first in a mixed pair.

    Types    opposed     parallel    other pairs
    C,C      Z,Z*        X,X         Y,Y
    B,B      Z,Z*        Y,Y         X,X
    D,D      X,Y         X,X         Z*,Z*
    C,B      Z,Z         —           X,X and Y,Y and Y,X
    C,D      X,X         X,Y         Y,X and Y,Y
    B,D      Y,Y         Y,X         X,X and X,Y

One opposed comparison suffices to choose an integer translate
of the second family's parameters such that

    h₂ < a₁,       h₁ < a₂.

For F₁,R₂ translate by floor(a₁−h₂). The translated values
satisfy h₂<a₁<h₂+1, so bridge order gives h₁≤a₂ with equality
excluded. For R₁,F₂ translate by floor(h₁−a₂)+1 instead and
compare in the reverse order. Retain this one translation
throughout, allowing shifts by one to align individual projections.

* For equal types a parallel comparison gives the same ordering
  of the a's and h's. Relabel so a₁<a₂. Then h₁<h₂<a₁<a₂,
  forbidden by the two lower returns.
* For C,B the first two additional pairs forbid h₁ strictly
  between h₂ and a₂ and a₂ strictly between h₁ and a₁.
  The same strict interlacing follows, forbidden by the last pair.
* For an acute type against D, the two additional pairs forbid
  either a₂ or h₂ strictly between h₁ and a₁. The two overlap
  inequalities now give h₂<h₁ and a₁<a₂, contradicting the
  parallel comparison.

[TipOrder](../SquarePeg/TipOrder.lean) and
[SharedTip](../SquarePeg/SharedTip.lean) check this deduction
from the pairwise access conditions through equality on the
periodic curve. The open-strip access proof and the choice of
the families are paper arguments.

## Consequences for the exact selector

In the D-only case of the exact selector, the two forced levels
−1 and 0 have different q, respectively 0 and −1. The genuine
closures stay disjoint by continuity of q and the two limits
at each level have type D. Thus these families have a common
limiting point. Previously the support calculation gave a common
D away from the four candidate tips, without relating the tips.

For the C and B contributions at t=0 with (p,q)≠(0,0), the
[acute floor comparison](2026-12-16-c4-acute-exposure.md) supplies
types C and B. Different labels separate the closures. If p≠0
agrees, the indices at B of C→D closed by DC are p and zero
respectively, again separating them. For p=0 and identical q≠0,
suppose the genuine closures met. Their union would be connected.
Pair the lower B limit with the upper C limit. Both have B→C
long, with U_C approaching zero and one respectively. The hits
of PB in C→D have nonzero degree y=q, and every such hit lies
strictly inside the hull since P does. Split the hits by floor
relative to one support away from the two tips. At each witness
all hits have only one floor since C→D is short. The two floors
differ. This contradicts local constancy of the degree in each
floor on that connected union. Thus the common-tip theorem
applies here as well. With (p,q)=(0,0) the same end patterns
must be established independently before using the table.

Turn supplied the access argument and the comparison table.
The final proof uses a single integer comparison in place of
a case split on the lengths between tips. The restrictions
control limiting positions only. C4 remains open.
