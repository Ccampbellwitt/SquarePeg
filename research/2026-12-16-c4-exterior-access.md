# Reading the missing-side lift as an ordered crossing

Use the notation of [the signed phase calculation](2026-12-16-c4-exterior-vector.md). In turns let E(D,X) lift
bearing(D−X)/α(X) for D on Γ and X in the closed exterior with
X≠D. Indeed the open exterior computation of §2 applies and
the lift extends locally across every allowed boundary point
by a local argument chart. Small product chart neighborhoods
have connected intersection with the open exterior, so the
extensions are unambiguous. On T the formula for a lift simplifies to

    r_C = E(D,P) − E(D,C) + 1/8.

In fact (D−P)/(D−C)=1−i. This choice does not involve a
chord-gap convention or the choice of a long arc at collapse.

Near total collapse choose a path L from C to P in a shrinking
neighborhood, with its open part in the open exterior. For example
use the straight segment in local Schoenflies cylinder coordinates
with the short angular lift. Then

    nearest integer to r_C = ind(L followed by PC, D),

where PC is straight. Indeed along L the argument change of X−D
in turns equals E(D,P)−E(D,C) plus the small change in α(X).
The segment PC contributes exactly 1/8. The change in α has
absolute value below 1/2 uniformly close to the collapse set.

Consequently for the genuine component of §3 selected for C,
one of the two collapse sequences has nonzero such index
(eventually constant). On that sequence fix any remote curve
mark Y outside a ball containing the shrinking loop. Travel
along the unique subarc D to Y avoiding C. The arc cannot meet
the exterior leg and its initial and final indices differ by
that nonzero integer. It must meet the open segment PC. The
algebraic crossing multiplicity has absolute value the absolute
index. This follows by approximation by a transverse polygonal path
relative to its endpoints, keeping it disjoint from L by
compactness. The crossing count is equivalently planar degree
on the product of the arc interval and segment interval.
The same proof applies to any connector PC homotopic rel ends
off D to the straight one and staying in the shrinking ball.

In particular a component with a nonzero integer end cannot
approach that end through configurations admitting small exterior
access to C from P with the straight-side homotopy class off D.
This does not exclude nonzero index. Even near collapse, the
open segment PC can meet an intervening branch of the curve.

One can force opposite parity of the two limiting integers by taking
all half-levels together in §3 of the signed phase calculation. Use the scalar
cos(π r_C) instead of r_C−h. Its zero set is compact, and on each
of the finitely many half-levels it is an invertible local coordinate
on the phase cut. Hence the total degree modulo two is odd. Every
odd clopen restriction has both signs on its small cutoff face, by
the same constant-homotopy argument as for a single level. Nested
selection gives opposite limiting parities, since all lifts on a
connected set meeting a half-level are bounded by compactness of
the full cut. Thus the signed ordered crossing above can be taken
odd. The reflected lift r_B = E(D,P)−E(D,B)−1/8 has the corresponding
interpretation for PB. This does not assert both odd at one end.

## Exact recovery from the first hit

Let X be the first point of Γ on PC starting at P, allowing X=C.
Take A to be the unique directed arc of Γ from C to X avoiding D,
in whichever sense is required, constant if C=X. Write τ for its
signed change of parameter in turns. Then at sufficiently small
configurations

    n = ind(A followed by XC, D) − nearestInteger(τ).

Indeed the path A followed by XP is in the closed exterior off D.
The change of E(D,·) from C to P along this path is the actual
argument change about D minus the lifted α change. Closing by
PC adds 1/8 turn of argument and leaves the same index as
closing A by XC. On XP the α change tends uniformly to zero by
continuity on a compact collar, since the whole segment has
vanishing diameter. The endpoints of A are close in the circular
parameter, hence τ tends uniformly to the integers. Taking the
nearest integer proves the formula. It uses neither transversality
nor prior control of the number of later contacts.

Thus if n is odd then X is strictly before C. The five-position
isotopy type with P,C,D,B,X fixed determines the first term.
The choice of long gap among C,D,B,X determines the second,
since it records whether A runs over that gap and if so in
which direction. In particular the two parity ends cannot
share both data. The first hit
may jump, and the long gap among the enlarged marks may change.

## Why the first hit and marked isotopy alone do not suffice

The example below does not impose square exclusion elsewhere
or assert membership in one genuine component.

Use coordinates P=(0,0), C=(1,0), D=(1,1), B=(0,1). Take the
positive polygon from C through D,B, then through

    (.4,.6), (.4,−.5), (.6,−.5), (.6,.4)

and back to C. Its only contacts on the open segment PC are
X=(.4,0), Y=(.6,0), both transverse and in that order from
P. In particular the open segment PX is exterior. Build two
attachments to the horizontal top edge of a large rectangle
lying below the polygon at height −h, h>2. In the following
lists an omitted bottom edge means travel along the whole
remaining boundary of the rectangle, from the left attachment
point to the right one, heading left at the start. The
rectangle has top endpoints far to the left and right of all
listed positions.

* For type I replace the edge at height −.5 by

      (.4,−.5), (.4,−h), [bottom omitted], (.6,−h), (.6,−.5).

* For type II replace the part of the slant from B from
  (.15,.85) to (.25,.75) by

      (.15,.85), (.15,.70), (−.5,.70), (−.5,−h),
      [bottom omitted], (−.3,−h), (−.3,.62), (.25,.62), (.25,.75).

Both paths are simple. In type II the top and bottom of the
horizontal corridor stay below the slant while their abscissa
is nonnegative, and the stem stays to the left of the whole
polygon. The new pieces meet the original polygon only at
the attachment ends. Neither attachment changes the open PC
contacts. P stays exterior, as seen by moving left in type I, or down to (0,−1) and then right in type II.
In particular X is the first hit even in the sense of
an actual transversal entry from the exterior.

Realize both types infinitely often on the same closed Jordan
curve. Start with the positive boundary of [0,1]×[−1,0].
For j≥1 use the above attachment of alternating types in
physical coordinates

    (2^(−j), H_j) + λ_j (x,y),
    H_j=2^(−j−4),   λ_j=2^(−3j−6),   h=H_j/λ_j.

Replace precisely the open top interval between the two stem
feet by the long way around that tooth. All illustrations of
a bottom omission above are thus understood to travel also
around the other teeth. The supporting strips of the teeth,
from abscissa 2^(−j)−λ_j through 2^(−j)+2λ_j, are disjoint.
The replacements are disjoint simple arcs above the top
except for their ends. Parametrize each on its deleted interval.
Diameters tend to zero, proving continuity even at the
accumulation point. The resulting map of the original boundary
is injective and positively oriented (the bottom edge and its
local interior are unchanged). P in each copy is exterior
by the same escape routes followed by a vertical ray in an
empty strip between teeth.

Both subsequences have exactly the same normalized marked
isotopy type, even fixing all of P,C,D,B,X,Y pointwise in
the plane. In fact in each normalized copy the replaced
base segment and the replacement arc through the remote
boundary bound a closed Jordan disk disjoint from the other
marked points and the rest of the base polygon except at the
two joining ends. This disk is the added corridor and trunk
with the other teeth. The base segment is unmarked. Sliding
the replacement arc across this empty disk straightens it
relative to the marks. To see the ambient isotopy explicitly,
enlarge the disk slightly across both boundary arcs keeping
the joining points fixed on its boundary, avoiding all other
marks and the retained polygon except at these ends. Near the
ends there is room by the polygonal angles. Along the two open
arcs use Jordan collars tapered to zero at the ends. In this
larger disk the arcs are crosscuts with common ends. A boundary
fixing disk homeomorphism taking one crosscut to the other
is obtained by extending the corresponding maps on the two
halves by Schoenflies. Alexander's trick gives the isotopy.

In both types the boundary marks C,D,B have only the gap
B to C long. The true hits on PC and their order on both PC
and the curve are identical. But traveling from D via B to
a fixed remote point on the bottom edge crosses open PC once
in type I and zero times in type II. By the access formula
their terminal integers have opposite parity. Among the four
boundary marks C,D,B,X the long gap is X to C in type I and
B to X in type II, just as the first-hit formula requires.

## Why connected tails give more than this model

In the square-exclusion argument one can retain a connected
set of arbitrarily small genuine configurations with an extra
ordered PC contact. Use the opposite-parity nested selection
above. On all sufficiently small genuine triangles, the lift
r_C stays within 1/4 of an integer, one of the three parameter
gaps is uniquely long, and its midpoint Y stays uniformly far
from the shrinking loop by uniform continuity of the inverse
parametrization. Use a uniformly short Schoenflies connector as
above. All these conditions hold for side length at most some
fixed ε>0. Choose the latter so small that a chosen half-level
member of the nested connected set has larger side length.

In each sufficiently late compact connected member take the odd
cutoff witness. The closed crossing lemma for side length gives
a compact connected subset from that cutoff to ε, staying below
or at ε. Thus the parity is odd on the whole subset, and the
long gap is fixed by connectedness. On each such subset test X
on the arc D to Y avoiding C against the open segment PC. All
endpoints are disjoint from the opposite tested arc because P is
exterior, C avoided, and D and Y are off PC. These equations
therefore give a compact marked set. Its fiber degree modulo
two is odd at every parent by the access calculation. By the
usual clopen argument some component projects onto the entire
parent subset. Otherwise one can partition it into finitely many
clopens each missing a fiber. Their localized degrees, locally constant
on the connected base, would all vanish.

Finally choose decreasing positive sizes ε_j tending to zero
from ε. For each lifted continuum reaching below ε_j trim it
to a compact connected crossing of [ε_j, ε], and successively
trim to the shorter ranges [ε_i, ε], i<j. The ambient marked
spaces with size in each fixed range are compact by the same
exclusions. A diagonal Hausdorff subsequence gives nested
connected limits. Their union has genuine contacts at every
size in (0, ε]. The order of all four marks is constant there
since PC contains neither D nor B and C is excluded. This
selection does not in general assert a continuous choice of
the first hit. The alternating tooth construction tests only
the topological labels at the ends, not this continuation.
