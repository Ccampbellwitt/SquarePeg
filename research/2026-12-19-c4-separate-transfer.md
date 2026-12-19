# Short comparisons without a common carrier or a preassigned connected tail

**Conditional paper argument.** See [the formal scope](2026-12-19-c4-radial-proof.md)
for the part checked in Lean.

Use the ordered pair strip (u,v), 0<v−u<1, and its horizontal
coordinate u and gap v−u. Use the actual positive exterior parents of
[side-jump](2026-12-19-c4-side-jump.md), neutral labels p=q=x=y=t=0, with c<d<b<c+1. Consider
two B→C-long witness sequences at rounded U levels L₀≤0 and L₁≥1
respectively. Each comes with compact connected genuine stages
containing the witnesses and reaching a fixed positive leg size.
The stages need not be connected to one another across the two
sequences. Take subsequences so that the three lifted parameters
on each converge to its corresponding real tip, a and h. Neither
the two locations nor the two real lifts have to coincide.

## 1. Replacing a connected-tail hypothesis by short-sector paths

We first explain this for the diagonals (c,b) at either sequence.
They lie in the open sector G exterior with H actual. Fix a short
strip 0<b−c<δ, below the cutoffs of side-jump. For a common lifted
tip one can also require all paths below to be in any prescribed
open chart there, using an open triangle with strict a<b in
the notation of [both-shell](2026-12-19-c4-both-shell.md). Likewise for separate tips take a
chart at each, using a common short strip for comparisons between
the charts. The chart for a single end can be arbitrarily small,
but is fixed during selection.

In each late compact stage trim from that witness to a fixed leg
size ε, staying at size ≤ε. This is the component of the witness
in the closed sublevel: it meets the level by compact clopen
separation, since the full stage also has larger sizes. Choose
ε positive and small, independent of the stage. The entire trim
can be required to have B→C long, b−c<δ, and all three parameters
in any specified real neighborhood of that tip. Indeed the long
gap is locally constant in the collar by inverse continuity.
The finite relatively clopen small-triangle partition of [paired-level](2026-12-15-c4-paired-level.md)
§5 controls the circular parameter diameters on any connected trim.
Choose them smaller than a fixed fraction of the prescribed chart
width. Continuity of the real lifts puts each parameter in one
translate of the corresponding short interval, and the witness
fixes that translate. All bounds can be taken with slack. This
reasoning also controls the third parameter when projecting only
two, and it applies to (c,d) or (d,b). The rounded level is constant
on each connected trim by uniform closeness to integers on the
small collar.

At the ε ends of all trims the projected points are in a compact
subset of the required open sector **inside the chart**. To check,
take limits in the bounded chart. Positions remain a genuine right
triangle of fixed leg size, hence pair gaps cannot vanish. The
missing point is still strictly exterior, since equality would be
a square. The slack excludes every artificial outer boundary.
Only finitely many open-sector components are needed to cover
this compactum, since the open sector is locally path connected.
The connected trim stays in one such component together with its
level-ε end. Taking an infinite subsequence puts *all* witnesses
of that sequence in the same component. For simultaneous rows,
pass successively to subsequences for the finitely many projected
sectors. This uses no actual connection in the genuine collar.

For the exact scale applications take instead the two open
off-active bit regions of both-shell, with contact coordinates
assigned there as in [jump-record](2026-12-19-c4-jump-record.md). In the short chart the given
parent points are off active contacts and have different bits:
H is the actual middle mark, G exterior. Compact limits of the
fixed-size endpoints are still such points by the argument above.
Each trim stays in one open bit component. Hence the same proof
supplies all local paths of both-shell and [side-nested](2026-12-19-c4-side-nested.md) §3, from
one fixed witness on either side to arbitrarily small witnesses.
In particular the positive minimum of Q on the fixed straight
comparison can be used unchanged at all stages. The subsequent
supported-component and radial arguments are unchanged. If desired,
use the intersection with the open G exterior sector throughout
this local selection. The arguments requiring additional **global**
avoiding connections in side-nested §§2,4 still require them or
a replacement such as §2 below.

For distinct real tips the fixed straight comparison and all the
shrinking comparisons can instead be made in the open short strip
by linear interpolation of the two ordered pairs. The gap is the
linear interpolation of the two positive gaps, so it tends uniformly
to zero on the shrinking comparisons; the horizontal range tends
to the interval between the two tips. No diameter shrinkage along
that interval is claimed. At a local hit the prediction lies
uniformly close in position and therefore in circular parameter to
the tested pair, and it has a unique nearby real lift by translation.
Thus the order and rounding computations use the same small collar
even across a chart seam. The off-active construction applies in
this strip too. For clarity one may choose a bounded horizontal
window with slack containing both endpoint charts and their joins,
use the short strip intersected with that window, and take a slightly
larger window for all real predicted-parameter lifts and for the
extension defining Q. The diagonal interval is now bounded, and
all compactness and uniform continuity arguments apply there.
The polygonal slides of both-shell and side-nested toward the
diagonal stay inside the strip: increase the first coordinate or
decrease the second, keeping the window restriction on both
coordinates. The open set is convex. This yields exact scales
without claiming localization at either specified tip.

## 2. Two independent diagonal crossings suffice for a second end

Assume each original sequence also comes with witnesses in the
same respective compact stages with g(C,B) approaching one, i.e.
of C→D-long or D→B-long type. Use fixed bounded lifts for these
additional witnesses, passing to convergent subsequences. This is
automatic on a connected genuine parent union in the given lifts
by [acute-exposure](2026-12-16-c4-acute-exposure.md). For varying compact stages the globally bounded
lift differs by an integer constant on each, bounded using its
first specified endpoint.

Let p_n be the short diagonal comparison from the level-L₀ parent
to the level-L₁ parent at stage n, after the selection of §1.
Take as global return comparison q_n the straight interpolation
between the two additional witnesses' (c,b) pairs, in the same
order. Uniformly along q_n the gap tends to one. On either
individual parent stage the corresponding ends of p_n and q_n
can be joined in G exterior in the full open strip, by connectedness
and openness. These two paths need not lie in the same exterior
component. They are the two sides of the comparison rectangle.

Select trigger I of side-jump §5 (earlier G, h′=0); II is treated
independently (later G, j′=0). On p_n the signed scalar degree on
that trigger is +1 (respectively −1). For G actual, with direct
triangle (C′,D′,B′)=(B,G,A), restrict in the full strip to positive
order and K_B=0 (respectively K_C=0). These are globally clopen
conditions on genuine contacts. The other prediction H never
hits the boundary at those contacts. Both triggers lie inside
their respective restrictions.

Take a nested compact convex exhaustion of the strip containing
through stage n the first n rectangles' paths, as well as the
local same-side connections for p₁ through p_n, in its interior.
Let Z_n be the compact restricted G contact set there. Weight
clopens by the degree on the designated trigger portion of p₁.
As in side-nested §§1–2 this agrees with the corresponding degree
on each p_j, j≤n: append the local same-side connections in the
G exterior sector and homotope inside the convex short strip and
the compact domain. The local trigger restriction remains clopen
there. These weights are compatible under restriction, by the use
of p₁. Thus there are nested supported components K_n⊂Z_n.

For each j≤n every clopen of nonzero weight meets the trigger
on p_j. It must also meet the opposite local long-gap type on p_j
or the restricted contacts on q_j. Indeed the unrestricted-in-type
scalar degrees on p_j and q_j agree on this clopen, by homotopy
in the compact domain after adding the two exterior connections.
No positive short contact beyond the two outside positions exists.
The specified test sets are compact, so K_n itself meets both
requirements by support. The sign of H is fixed throughout
the connected union, without a prior choice of sign.

Consequently there is a single nested genuine family with one
sequence of the selected trigger type and a second sequence of
a different long-gap type, after a subsequence. Its leg lengths
can be arbitrarily small, and its changes of gap force macroscopic
scales. For the precise lifts, with (a,b) now the tested pair,
take c′=b−1, b′=a, and d′ in between. The possible limits are

    earlier G at short gap    (x−1,x,x),
    later G at short gap      (x−1,x−1,x),
    either at gap near one    (y,y,y).

Here x belongs to the closed interval of first-witness tips,
possibly with different values for earlier and later hits, and
y belongs to the closed interval of additional horizontal limits.
All are bounded. In particular the upper-boundary alternative
is a genuine B′→C′-long end on this same family.

All three actual arc indices vanish on the resulting family.
For example at trigger I, K_B=0. Between (x−1,x,x) and (y,y,y)
the two remaining coordinates c′ and d′ cover in the limit the
intervals with endpoints x−1,y and x,y. Their union contains
[x−1,x]. Choose a global support mark distinct from the two limiting
physical tips. It is attained by at least one of those coordinates
on sufficiently late connected stages, killing a second index.
Use the zero sum of actual indices. For trigger II use d′,b′
instead. If the other end is the opposite short type, for I use
c′ and d′ between (x−1,x,x) and (w−1,w−1,w): the intervals
[x−1,w−1] and [x,w−1], understood unordered, contain [x−1,x]
in union. For II use d′ and b′ in the same fashion.

Thus a comparison between the two original families does not
require their being in the same global exterior sector if either
of the two different second-end types suffices. In particular,
if a path does exist in the open complement of the entire
restricted G contact class between the two sides, the q_j
comparison is unnecessary: homotopy to that avoiding path makes
the degree zero on each global clopen, forcing the opposite
short type. For a fixed comparison this works already on a compact
domain containing the avoiding path. For the nested version include
all avoiding paths through n when selecting the domain, or use
one avoiding path and the same-side connections.

## 3. Getting the two crossings from aggregate signed charge

Use the signed conventions and finite cut set of acute-exposure.
On the clopen neutral labels p=q=x=y=t=0 put

    A_L=I_C(L−1)−I_B(L),
    A⁺=Σ_{L≥1} A_L,       A⁻=Σ_{L≤0} A_L.

Only finitely many terms of the full-space degrees or of their
restrictions to compact truncated clopens can be nonzero, since
all the relevant translated cuts lie on a fixed compact set,
independent of the small cutoff. As shown in acute-exposure, A_L
measures the charge of a B→C-long end with common U level L.

Suppose both A⁺ and A⁻ are nonzero. Then either one nested
genuine family joins B→C-long levels on the two sides of this
threshold, or there are two independent crossings as in §2. To
prove this, truncate the neutral genuine parent space by leg size
at least ε_n decreasing to zero, below the common cutoff for all
the translated targets. Weight clopens by the localized sum A⁺.
The weights are compatible as in side-nested §1.

Every clopen with nonzero weight must meet both the designated
collapse class at the small cutoff (B→C long with common rounded
level ≥1) and its complement there. Here is a scalar justification
for the sum, to avoid assuming bounded integer levels on the entire
singular space. At a fixed stage and cutoff face choose a finite
upper index bound including all relevant cuts, and also all common
rounded levels occurring on that face, possible by compactness.
Use the uniform short-gap pattern and take cutoffs small enough
for the three limiting integral patterns to be distinguished
by rounding, even when the absolute integer values are large.
For each retained L the boundary indicator of the C test minus
that of the B test equals exactly the L-class indicator there.
For a clopen disjoint from the designated class on the face,
each such difference is zero pointwise, so the scalar tests
are homotopic there through tests with the same strict boundary
sign, giving zero weight.

For a clopen meeting only the designated class on the face, the
indicator sum is identically one there. To see why its localized
weight still vanishes, on that face the C and B tests at identical
thresholds have identical sign since B→C is long. Pair these terms
by shifting the sum. The two unpaired tests are the C test at
1/3 and the B test above the maximum rounded level, with constant
positive and negative signs respectively on the face. Each therefore
has zero degree. The same argument works for an empty face. These
comparisons are on the genuine zero space with localized scalar
homotopies, exactly as in acute-exposure. For A⁻ use a finite lower
bound and the same argument, now with the unpaired B test at 1/3
negative and the unpaired C test below all levels positive.

The supported-component selection gives a connected nested family
approaching the designated high class and a different class.
Each lift U is bounded on this connected family (the compact full
phase cut bounds all translates that the family can cross), so
the two classes can be fixed after passing to subsequences.
Apply the same reasoning separately to A⁻. If either second
class is B→C long, it belongs to the opposite side of the threshold,
and one has the first conclusion. Otherwise both families have a
C→D-long or D→B-long second end, exactly the additional witnesses
of §2. A common connection of the two short parents in the full
sector was not assumed.

For example these two nonzero aggregates are forced in the pure
neutral case in which all contributions to the signed orbit balance
outside the neutral acute labels vanish at each state. The neutral
charge A_L occurs at state (L−1,0). A noncore orbit has only one
state on that line by the formula for O_r in acute-exposure, so its
charge vanishes by the signed balance. On the core, A₀ and A₁
are opposite, and each is odd by the alternating-pair selector.
Thus A⁺=A₁ and A⁻=A₀ are nonzero in this case. Merely knowing
two individual levels have charge, without controlling the other
terms or these aggregates, does not justify that inference.

## 4. The same global family at all small radial scales

The connected global family selected in §2 for I can also be used
for the earlier-hit exact-radius conclusion of both-shell with the
single h threshold. The same holds independently for II with j
and later hits. The claim concerns the selected connected union,
not each compact stage separately, and imposes no sign on H.

Indeed fix the local straight comparison p₁ of §2, its two
off-trigger paths to the approaching witnesses from §1, and the
full running gauge Q for the single trigger. Use the bounded
short-window setup of §1. For every d below the positive minimum
of Q on p₁, both-shell gives the compact crossing at Q=d between
the two side paths. Apply the last, global, version of the
rerouting proof of side-nested §4 (with §3's zero-interval
argument). Explicitly choose the stage so large that its domain
contains the entire closed comparison rectangle image and all
required coordinate slides on this level, with slack; the slides
stay off the diagonal by compactness and uniform smallness of Q
there. Include the side paths as well. Use the intersection of
that supported component with the local earlier class I, or later
class II. Within the open chart, among zeros of the restricted
prediction the trigger class is clopen, and any connected zero
interval touching this intersection lies inside it. These are
the only contact facts needed by the rerouting. If all its hits
on Q=d have both radial extrema, the piecewise horizontal (or
vertical) and off-component rerouting makes every encounter of
this intersection with the new path a weak one-sign zero.
As in side-nested §3, isolate the compact preimage by finitely
many intervals with noncontact endpoints, subdividing at those
ends. The remaining trigger contacts miss the supported component.
A clopen neighborhood avoiding these remaining compact contacts
then has zero trigger degree on all subclopens, a contradiction
since this degree agrees with the weight of §2 by short-strip
homotopy. This works for every d in the stated interval, using
the same supported chain throughout.

If only the low and high short sequences are supplied, without
a global path or second-end crossings, the argument still gives
a single global connected family on each trigger with the same
exact-scale conclusion. In §2 simply omit q_n and the global
homotopy to it. All compatibility and trigger-intersection
arguments still hold. What is lost is the forcing of a second
long-gap type and hence the support inference killing all three
actual indices. The stronger interior alternative involving W
requires the separate two-bit calculation; it does not follow
from this single-coordinate weight.

## 5. Two predictions with two separate crossings

The same method yields a version retaining the two-prediction
weight of jump-record. Here assume the specified original short
levels are exactly 0,1. In §1 choose local connecting paths in
the intersection of G exterior with the complement of the set

    H actual, H outside the positive A→B arc.

This open set still contains all original diagonals and their
positive-size limits. It avoids the active set in the short strip.
The corresponding global connections in §2 can likewise be taken
in this open set from each endpoint to the upper-gap witness of
its own parent stage. The latter uses no common sector for the
two different parents.

Give short comparison contacts the signed scalar degree weight
times exterior bit minus interior bit, with the two-prediction
test of jump-record. Its total is one. On the full strip retain
two disjoint clopen parts of the prediction contact sets:

* G actual, positive order of (B,G,A).
* H actual, reversed order of (A,H,B).

All short active contacts belong to these parts. On a compact
domain the two are disjoint by square exclusion. On the first
short comparison select one of the two parts and one fixed choice
of earlier or later position, missing sign, and bit readings
with nonzero total weighted degree. There are finitely many such
classes, clopen on the short comparison. Use **this one local
class** in the weights, restricting the global compact sets to
the corresponding prediction, cyclic order and missing sign.
This makes the local comparability argument of §2 immediate:
the chosen short class is locally constant along short contact
homotopies by the two-prediction chart computation. The rerouting
of §4 uses the full two-prediction gauge and, on the selected
global component, only the chosen local class. It therefore
retains the exact full running radii and strict retreat for
that single class.

On a global clopen, the unweighted scalar degree on p_j agrees
with its degree on q_j by the two global connections. For this
comparison one must remember that, for a fixed position (earlier
or later), the other local bits may a priori change on different
visits of a component. In particular one cannot simply deduce a
different long gap from the nonzero degree on a subdivided class.

There is a convenient fix if the selected missing sign is
interior. On those global zeros the interior formulas at the
missing mark and the formulas at the actual mark are exact
locally constant integers, using ψ and the same direction offsets
without rounding. Restrict globally by their fixed values at the
selected short class, selecting a nonzero contributing tuple first
(finitely many values occur on the compact first comparison).
For each short position the exterior correction at the actual
mark is then fixed. Thus the degree on that whole position is
nonzero on each nonzero clopen, and §2 forces a second different
long-gap type on the same supported family. As before this can be
the other short position or the gap-one comparison. Indeed for
H actual, G interior, the weight is even the same at both short
positions since either correction adds one to s−r. Hence in that
case one may use the weight on their union if its total is nonzero,
forcing the gap-one comparison.

The interior angular formulas in jump-record apply throughout
the selected interior family: the positive A→B arc closed by BA
has index one at the interior prediction, since the formula for
that index on the fixed real order a<b<a+1 is global (the
calculation uses ψ and the chord direction, not smallness).
Consequently a mark W on that actual open arc beyond the interior
prediction from the actual outside mark is available throughout,
on a nested connected lift as in side-nested. This does not force
the W gap to change at a gap-one end, since A→B itself then
becomes long.

For G actual with H exterior one can still force the second
long gap. Indeed the two formulas for r,s in side-jump §6 give
on the short positive G contacts

    s−r=−p.

Here the two unrounded quantities differ by g(C,B)−1−p,
where (C,D,B) are the relabeled triangle (B,G,A) and P=H.
Both rounded values are uniformly close to their unrounded
versions, and g(C,B) is uniformly near one. This computation
uses neither vanishing of the individual readings nor absence
of reverse triangles. Thus one restricts globally by p=0
and by the fixed actual readings h′,j′. The exterior corrections
at G are then fixed by earlier versus later, so once more
the selected position is the entire relevant local class.
The argument of §2 applies.

Finally suppose H is actual with G exterior. Restrict globally
by r′,s′ and keep the chosen short position and active h,j
readings in the local weight. Then on every comparison through
stage n a supported component also meets either the gap-one
comparison or the complement of that local class among the
restricted short contacts. This is exactly the degree comparison
of §2, since the local coefficient on the class is fixed and
nonzero. Along a subsequence either a second long-gap type
occurs, or the same short position occurs with different h,j
values. In the latter case these are genuine changes of both
integer levels by the same nonzero amount: the difference of
the unrounded readings equals

    χ(G,B)−χ(G,A)+3/4 − g(A,B)

by swap, in the original strip notation. The first three terms
give an integer fixed globally (the rays from G to A,B turn
through a positive quarter turn), and g(A,B) is small on the
local comparisons. Thus j−h is fixed. Both readings lift actual
parameter ratios and are bounded on the connected union by
the compact phase cut argument, so limiting levels can be
fixed after taking a subsequence. The conclusion in this final
case concerns a reverse-order triangle, not the original
positive-order neutral pair.

In the last, same-position alternative G must meet every outward
normal ray at any global support mark S away from the two limiting
tips. Indeed on the positive parameter order A,B,H the geometric
triangle is clockwise. The three opposite arc indices at A,B,H
are respectively r′, −s′, 1+s′−r′ by the same swap and angle
calculations as in jump-record. Their sum is one. Fix a vertex
V with nonzero index. It cannot reach a global support, by the
half-plane test. The unrounded h is a real lift of the parameter
ratio B/G. Replacing B by V adds a continuous oriented parameter
gap or its negative. Its limit is the same at the two sequences
because they have the same local order. Thus the corrected lift
still has two different integer limits.

Suppose G misses such an outward ray based at S. On the plane
slit along that closed ray take a continuous argument of X−S
in turns. On the closed exterior off S subtract χ(X,S) and a
constant half-turn, with the sign chosen so this gives a real lift
of the exterior parameter there. Both G and V lie in its domain.
The difference of the resulting two readings agrees with the
ratio lift up to a constant integer by connectedness, yet tends to
zero at both sequences since the limiting tips are off the slit.
This contradiction proves the assertion. The meeting point lies
strictly beyond the supporting line because G is strictly exterior.
In particular all three arc indices about G vanish, by evaluating
at such a reading and using local constancy.
