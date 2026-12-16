# Positive cyclic order in the exterior phase count

Assume square exclusion for the positive Jordan parametrization of
[the signed phase calculation](2026-12-16-c4-exterior-vector.md). The weighted finite-grid proof in [the side-winding proof](2026-12-16-c4-side-odd-elementary.md)
gives a stronger conclusion with a choice of angular lifts. The
argument below is on paper. No computation is required.

## 1. The cuts

For X in the closed exterior and Y on the curve, X≠Y, choose a lift
χ(X,Y) in turns of bearing(Y−X)/α(X). Here α is the exterior circle
parameter. Such a lift exists by [the exterior access calculation](2026-12-16-c4-exterior-access.md). On
distinct boundary points it obeys

    χ(Y,X)=χ(X,Y)+1/2−g(X,Y),

since the difference from this formula is a constant integer and
exchanging twice makes twice the integer zero. Write g for the
positive forward parameter gap. The construction is coherent over
an isotopy obtained by ambient homeomorphisms, transporting the
Schoenflies chart and lifting continuously from the initial time.
All formulas below are unchanged by the global additive constant.

Use the genuine exterior triples of the signed phase calculation, with P missing,

    B=P+i(C−P),               D=C+i(C−P).

Require the **positive cyclic order C,D,B** on Γ. Define

    L_C=χ(P,C)−χ(D,B)−g(C,D)+1/2,
    L_B=L_C+g(C,B)+1,
    L_D=χ(P,B)−χ(C,D)+g(C,D).

These are lifts of α(A)/α(P) for A=C,B,D respectively, since
B−D=−(C−P) and B−P=D−C. At h=1/3, count solutions of the two
complex equations and one angular test

    L_A = n+h,       n odd,

summing separately over A=C,B,D and adding the three counts
modulo two. Then **the sum is odd**. Thus one choice of A and
one odd n supply an odd localized degree with the specified
positive order. This is a statement about the extra integer
selection. The unselected sum over both orders is even.

The order and integer restrictions are clopen on the compact
cut roots. Even during an ambient isotopy allowing squares, the
closed-exterior cut roots are compact away from total collapse
because the phase would tend to one there. The only possible
losses are ordinary square roots with P on the boundary. The
next two sections prove the assertion by counting those losses.

## 2. A balanced finite graph on each square

At a square on the curve label its four vertices in positive
geometric order as V_j with j modulo four. Root j means taking
P,C,D,B at j,j+1,j+2,j+3. Use the data

    g_j=g(V_j,V_(j+1)),     a_j=χ(V_j,V_(j+1)),
    t_j=a_j−a_(j+1)+1/4−g_j,       N=Σ g_j.

The t_j are integers, and Σ t_j=1−N. Make a directed graph with
an arrow j→k precisely when deletion of j leaves positive order
of the other three vertices and the corresponding floor of L_A
is odd, A=V_k. On each allowed chart the arrow indicators to
C,D,B respectively are, modulo two,

    f_C(j)=t_j+t_(j+1),
    f_D(j)=t_(j−1)+t_j+floor(g_j+g_(j+1)),
    f_B(j)=t_j+t_(j+1)+N.

Indeed L_C=g_j+t_j+t_(j+1). Substitute the swap identity for
χ(V_j,V_(j−1)) to get L_D=g_j+g_(j+1)+t_(j−1)+t_j.
For the last identity use g(C,B)=g_(j+1)+g_(j+2) by positive
order after deletion and 0<g_(j+3)<1. All flags are locally
constant on distinct squares throughout the isotopy.

Every vertex has **even total incidence**, counting incoming
and outgoing arrows together. This is verified as follows.

* In positive order N=1. Put u_j=t_j+t_(j+1) modulo two.
  Then u_(j+2)=u_j and the three indicators are
  u_j, u_(j−1), 1+u_j. Both outgoing and incoming counts have
  parity 1+u_(j−1).
* In reverse order no deletion is positive.
* All other orders are cyclic relabelings of parameter order
  0,2,1,3. Here N=2, the allowed roots are 1 and 2, and the
  floors of g_j+g_(j+1) at these roots are 1 and 0 respectively.
  With x=t₁+t₂ and y=t₂+t₃ modulo two, the three indicators
  at root 1 are x,y,x and at root 2 are y,x,y, since Σ t_j=−1.
  Vertices 0 and 3 receive two equal indicators each. The
  two allowed roots also have matching incoming and outgoing
  parities, y and x respectively.

## 3. The weighted boundary identity

Use the isotopy of the side-winding proof starting at a sufficiently
near-circular noncircular axis-aligned ellipse in its linear
circle parametrization. Extend α there by the corresponding
normalized radial coordinate in the circle frame. There are
no exterior cut roots at the initial ellipse for h=1/3 if it
is close enough to circular. Otherwise take a sequence converging
to the circle. Compactness rules out collapse by the fixed phase,
and any three genuine marks on the circle inscribed in the
tested square determine its circumcircle. Thus the limiting P
lies on the same circle and the possible gaps are 1/4,1/2,3/4,
a contradiction.

For each arrow j→k consider the gap g(V_j,V_k). On squares away
from the cut walls, weight each unrooted square by the parity
of the number of arrows with gap >h, **plus** the parity of the
number of backwards arrows in a linear listing of the four
parameters in their given cyclic order. The latter parity does
not depend on which parameter is listed first, since cycling
the list changes it by the incidence count at the moved vertex.
The weight is invariant under geometric cyclic relabeling and
vanishes on squares with all four parameters in an arc shorter
than min(h,1−h). In that case a gap exceeds h exactly for a
backwards arrow in the short-arc listing.

At the initial ellipse there is just one square orbit, simple
by the ellipse calculation of the side-winding proof. Its t_j are
zero by continuity from the circle. In detail the square
orbit approaches the corresponding circle square and the
χ values for its consecutive sides then coincide, as is seen
using the explicit standard circle chord formula. Thus only
the four B arrows occur. Each gap is near 3/4 and their
backwards count is three, giving weight one. At the terminal
curve there are no noncollapsed squares.

Apply the finite grid argument of the side-winding proof with
all ordered gap walls g(V_j,V_k)=h. The walls of a reversed
pair are disjoint since h≠1/2, and the other distinct walls
intersect in codimension at least two. The same generic
equivariant perturbation and cyclic quotient segment count
therefore give odd parity of the selected crossings. To make
the discrete labels precise on the perturbed grid, on a compact
truncation away from collapse use locally constant extensions
of the order and t_j by rounding their defining expressions
near the square zero set. They remain unchanged on a sufficiently
small neighborhood of each true zero and commute with cyclic
relabeling. The weighted count still vanishes near the artificial
boundary by the incidence calculation. Each selected face orbit
has exactly one representative with the tail of its arrow at
root 0. Its contribution is precisely the localized degree
of that rooted square cut.

Finally transfer these rooted cut degrees to the exterior
equations of §1. In moving exterior collar coordinates for P,
include the closed exterior depth as an additional nonnegative
variable. For each A use the two complex equations of §1 and
the ordinary angular cut α(A)/α(P)=exp(2πih), keeping only the
indicated positive order and odd lift floor at its roots.
The total space also has the isotopy time variable. All selected
roots are compact, with a large exterior cutoff empty by the
leg bound, and the restrictions are clopen even on the boundary.
By the mod-two boundary formula the terminal degree equals
the initial degree plus the cut degree on the zero exterior-depth
face. The latter residuals are equivalent by an invertible
complex-linear transformation to the two square equations of
the finite grid, and the cut there is the rooted gap just
counted. There are no corner roots. Summation proves §1.

## 4. What follows on the actual curve

Apply the nested selection and moving-probe proof of the signed phase calculation
§§3 and 5, using the particular L_A and the level n+h instead of a
half-level. Only finitely many translates of h occur, by compactness
of the full phase cut. One connected family of genuine triples of
**positive order** has two distinct integer limits of that lift.
For every continuous choice of an interior probe on the compactified
marked space, the corresponding angular ratio for this A covers
every nonidentity value on that same family. In particular the open
segments PA cover Ω. The cyclic order conclusion is for C,D,B on Γ.
This argument does not determine whether the selected label A
is acute or is D. Nor does the signed vector alone force the
positive-order selection without the extra angular cuts.

## 5. A selector by actual crossed sides

There is a second selector with a geometric interpretation. At a
positive-order triple set

    x=χ(P,B)−χ(P,D)−χ(C,B)+χ(C,D),
    y=χ(P,D)−χ(P,C)−χ(B,D)+χ(B,C).

They are integers. To see this and their meaning when P is strictly
exterior, take the positive arc D to B (avoiding C) and close it
by the segment BD. Then x is its index at P minus its index at C.
Indeed the angular changes on the arc are the two differences
displayed, since the bases are fixed. The closing segment makes
equal angular changes about P and C by the square geometry. For
y use the positive arc C to D (avoiding B) closed by DC and the
index difference at P and B. Consequently x modulo two counts
intersections of the open segment PC with the arc D to B, and y
modulo two those of PB with the arc C to D. The corresponding
integer intersection degrees agree with x and y up to sign. This
uses the ordinary boundary formula for degree of the difference
of the arc and segment on their parameter rectangle. The closing
segments themselves are disjoint from the tested segments.
At a boundary square P may lie on a tested arc. Define x,y there
by the χ formulas throughout, **without** counting that endpoint.
The formulas extend continuously from the exterior as real
expressions. Integrality on boundary squares follows directly
from the four directions in each expression. In particular both
integer labels are clopen on the roots through the isotopy.

Let N_A denote the mod-two degree of the cut R_A=exp(2πi/3) on
the positive C,D,B order, without selecting a lift. Use a bracket
to specify a clopen condition, or a mod-two weight on such
conditions. Then

    N_C[y] + N_D[x] + N_B[1+y] = 1                       (1)

and for every integer t,

    N_C[x+y=t] + N_B[x+y=t] + N_D[x+y=−1−t] = 0.         (2)

In (1) the weights are reduced modulo two. Neither formula
uses any assumed upper bound on the labels.

For the proof let φ be any function on the integers with values
modulo two. Replace the three arrow indicators of §2 by

    f_C=y+φ(x+y),     f_D=x+φ(−1−x−y),     f_B=1+f_C.

Keep the same allowed positive deletions. To check incidence,
write b_j=χ(V_j,V_(j+2)) and p_j=g(V_j,V_(j+2)).
For every allowed j the swap identity gives

    x_j=a_(j−1)+1/2−g_(j−1)−b_j−b_(j+1)+a_(j+1),
    y_j=b_j+b_(j+1)−a_j−a_(j+2)−g_(j+1).

If j and j+1 are both allowed, insert b_(j+2)=b_j+1/2−p_j
and u=floor(g_j+g_(j+1)). One obtains

    x_(j+1)+y_j=−u,       x_j+y_(j+1)=1−N+u.

In positive order consecutive states therefore transform by
(x,y)↦(−y,−x). The state repeats after two steps. Each vertex
has outgoing parity 1+f_D(j), and incoming parity the same,
since the two adjacent states agree and f_C+f_B=1 there.
In the mixed order 0,2,1,3 the transition from 1 to 2 is
(x,y)↦(−1−y,−x). Consequently f_D(2)=f_B(1) and f_C(2)=f_D(1).
These equations balance incidence at the disallowed roots 0
and 3. They balance it also at 1 and 2 since f_C+f_B=1.
The reverse order has no allowed roots.

At the initial ellipse all x=y=0 by continuity from the circle.
Either all C arrows or all B arrows are present, and either all
D arrows or none. Either choice of acute arrows contributes one to the
weight of §3 in each case, while the D arrows contribute zero
because their backward count is two and all four gaps exceed h.
Thus the finite grid and exterior transfer of §3 apply verbatim.
Take φ=0 for (1). Adding the equation for φ equal to the
indicator of t proves (2).

## 6. Consequences on one or two positive-order components

If any localized N_C or N_B at fixed x,y is odd, the genuine
family and probe conclusions of §4 hold with an acute label.
Otherwise (1) forces an odd D count with x odd. Only finitely
many x,y occur on any cut, so retain one pair with odd D count.
By (2) there is a second pair with the same sum x+y and even x
having odd D count. The two pairs have opposite y parities too.
They belong to different connected components in the genuine
space. If the common sum is even one family has both x,y odd.
If it is odd there is one family with x odd and another with y
odd. All the following statements apply on the selected families
themselves.

An odd x supplies a marked contact X on open PC, lying strictly
in the arc D to B. On every compact connected parent subset a
compact connected set of such marked contacts covers that subset.
Indeed the mod-two fiber degree is one on every parent. A clopen
part of the compact incidence space has locally constant degree
by isolating the selected roots at any given fiber. If no
component were onto, compact quasicomponent separation and
disjointization would split the space into finitely many clopens
each missing a fiber, impossible. The same holds with y and the
open PB segment on the arc C to D. When both are odd the two
marks may be required simultaneously by the degree product,
and they are distinct since the open segments are disjoint.
These compact connected marked subsets may be retained on a
nested exhaustion of each selected family. Use the descending
clopen refinement and diagonal Hausdorff argument of the signed phase calculation
§3 on the marked preimages of the nested compact connected
parents, with weight the common fiber degree. The degree is
preserved on restriction, and an odd piece is onto every parent.
Thus one connected set of marked genuine configurations covers
the nested union in each case. No continuous single-valued
selection is asserted.

Finally consider any one of the selected D families in the
absence of a nonzero change for either acute lift on its two
collapse sequences. Use the coherent lifts

    r_D=L_D,      r_C=L_D−g(C,D),      r_B=L_D+g(D,B).

At collapse they have one of the integer patterns of §3 of
the signed phase calculation. Since the acute limits are unchanged and the
D limit crosses a fixed level n+h, their vectors in C,D,B order
must be exactly

    (n,n,n+1),           (n,n+1,n+1).

Here n need not be odd in the selector (1). In particular the
long gap changes from D to B at the first end to C to D at the
second. Both g(C,D) and g(D,B) cover the full open unit interval.
The angle changes for D relative to C and relative to B are
then also nonzero. By the probe argument the very same genuine
family covers the whole interior separately by the three open
segments DC, DB, DP and by the minor circular arcs DC and DB.
The different coverage assertions need not have the same parent
at a given probe. If either acute lift changes, that family
already gives the corresponding acute probe conclusion.

An attempt to require x or y odd in every alternative by taking
only arrows at such labels cannot have nonzero initial weight
in this grid proof, since the ellipse has x=y=0 everywhere.
The diagonal swap also cannot directly pair two positive-order
charts. In the mixed order the opposite of each allowed root
is disallowed. None of the parity arguments forces a square.

## 7. A fifth contact in the D alternative

Continue with the x-odd family in §6 and require the marked
contact X on PC in the arc D to B. Retain the two D-only
limiting vectors from §6. After lifting over the nested parent
continua as there and passing to subsequences at the two ends,
the **same** family with X marked has one of these properties.

* The open segments PX cover Ω, in particular giving acute
  side coverage on PC.
* The long gap changes from D to X at the first end to C to D
  at the second, and the open segments DX cover Ω.

Indeed r_X=r_D+g(D,X) lifts the appropriate phase. At the
C-to-D-long end it tends to n+1. At the other end it tends
either to n or to n+1, since X lies strictly between P and C
in the plane and therefore converges to the same point as the
other marks at collapse. The two cases give respectively the
nonzero lift change for X relative to P, or for D relative to X.
Apply the probe argument on the compactification with all
marks retained. The reflected statement for a y-odd family uses
Y on PB between C and D in parameter order and
r_Y=r_D−g(Y,D).

There is a further actual mark on the x-odd family. In the frame
P=0, C=1, B=i, D=1+i, X lies on the real interval (0,1).
The segments DX and BC cross transversely once. The parameter
order is C,D,X,B, so the actual closed arcs D to X and B to C
are disjoint. Consequently the following intersection degrees
sum to one modulo two.

* The arc D to X against the open segment BC.
* The arc B to C against the open segment DX.

To verify this, close each arc by its own reversed segment.
The two closed loops have total intersection number zero
modulo two, for instance by translating one far away. In the
product of their two parameter circles all intersection roots
avoid the four parameter seams because the arcs are disjoint and
no endpoint of either segment lies on the other segment.
Excision gives the stated sum after removing the unique
segment-segment intersection. The two degrees are locally
constant on the marked family. Select the odd one and call
the resulting additional mark Z. The same nested clopen
selection as in §6 gives a connected lift with Z over the
entire exhaustion. All five actual marks are distinct, and
the selected parameter order is fixed.

If Z is on DX, it belongs to the arc B to C, which shrinks
in parameter at both chosen ends. Thus r_Z=r_B+g(B,Z) has
limit n+1 at both, giving coverage of Ω by open DZ. If Z is
on BC, it belongs to the arc D to X. Use r_Z=r_D+g(D,Z).
Its limit is n+1 at the C-to-D-long end and either n or n+1
at the first end. If the latter, the open segments DZ cover
Ω and are strictly shorter than the original side length,
since Z is strictly inside BC. If the former, the two open
segments BZ and ZC each cover Ω on this same family, possibly
at different configurations for a given probe.

All previous conclusions on the parents survive these lifts
because the projections onto the nested continua are onto.
Probe corrections on each enlarged space use the same
Schoenflies argument as in the signed phase calculation §5. The result
does not ensure that X is the first additional contact from
P. It does not give a uniform contraction for iteration or
an actual contact at P.
