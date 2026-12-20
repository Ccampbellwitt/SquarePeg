# Two interlaced triangles with a common right vertex

**Verified conditional result.** Take one positive Jordan
parametrization with the first family, barrier, second family and
angle data below. In the first triangle's direct similarity frame
there are actual vertices, in positive order,

    D=0,  B=1,  R,  C=i,  S=iR.

For the same D the first missing corner is P=1+i and the second
is P′=(1+i)R. Both lie in the interior in the intended application.
There is a choice with |R|=1 and two **different actual** points
strictly between P and P′, one on open R→C and one on open C→R.
The segment connecting the two missing corners need not be a
diagonal of either square. No conclusion identifies a missing
corner with a point of the curve.

More generally one fixed pair of integer labels realizes every
side ratio |DR|/|DB| in [1/√2,√2], even a continuously varying
target in that interval. On one whole closed half of the interval,
cut at 1, the two additional contacts hold for every member on
these labels. There are two complementary kinds of protection.

* Inside any open interval on that half, a smaller nontrivial
  closed interval is covered by **one compact set** of fully
  marked configurations. Every continuous positive gauge has
  its own uniform positive floor on that set.
* At **each** interior ratio, either arbitrarily small genuine
  pairs occur at that exact ratio, or a compact connected family
  of pairs covers a neighborhood of the ratio. At ratio 1
  the first alternative retains both additional contacts. The
  second crosses 1 in both directions, with the contacts guaranteed
  on the favorable half.

The first conclusion does not say that one component covers the
interval. The second does not assert a connected selection of the
two additional marks, nor a sign change of the fourth vertex.

## Inputs and the application to distinct tips

[Frame](../SquarePeg/EncounterFrame.lean) takes a compact metric
parameter space with continuous bounded triples b≤c₀≤d≤b+1.
Write Γ for the continuous period-one map, injective on intervals
of length less than one. Here B=Γ(b), C=Γ(c₀), D=Γ(d), with
C−D=i(B−D) even in the closure. The live subset b<d<b+1 is
preconnected. On it b<c₀<d. Work with

    r = b+t(c₀−b),     0≤t≤1,     R = Γ(r).

1. [Ends](../SquarePeg/EncounterCutoff.lean) takes two closure
   points with b=c₀ and a subset H of the open strip u<v<u+1.
   The [barrier](../SquarePeg/EncounterBarrier.lean) assumption
   says that for every compact trace disjoint from H two disjoint
   open sets cover the part of that trace in the strip, with the
   two limiting projections (d,b+1) in the respective open sets.
   Points of the trace on the walls need no color.
2. [Second](../SquarePeg/EncounterSecond.lean) requires relative
   closedness of H and an actual s∈(r,d) whenever (d,r+1)∈H,
   with Γ(s)−D=i(R−D). Retain s≥c₀. There is at most one
   such parameter. Returning to the first frame makes S=iR.
3. [Calibrated](../SquarePeg/EncounterCharts.lean) takes **pointwise**
   continuous lifts in turns on each retained encounter. In this
   frame α reads arg(Z/P) on B→C from −1/8 to 1/8. The lifts
   β,δ read arg(Z/P−1), arg(Z/P′−1) on the real cover with
   increment 1 per period. Both run from −3/8 to 3/8 on their
   own middle arcs B→C and R→S. Each denominator is nonzero
   and the missing points avoid the actual curve. These are
   endpoint values, with unrestricted returns between them.

In the [joined setting](2026-12-20-c4-joined.md) with a<c<a+1
the live parents come from G(c), using its genuine relative
closure. Its limits X(c), Y(c) give the two projections at
the top c and bottom c+1. The shifted DB projection of F(a+1)
and its genuine relative closure give H, with both ends at a+1.
The [strip argument](2026-12-20-c4-placement.md#1-no-clopen-separation)
supplies the two open colors by winding. The indicated middle
arc indices at D and the two interior points give the angle data.
These constructions on a square-free curve remain **paper inputs**.
The equal-tip case lacks the strict strip comparison.

## How the Lean implication works

**The passage.** The [scalar slice lemma](../SquarePeg/EncounterSlice.lean)
uses a circle-valued map pasted across a scalar level. A closed
two-color split of the middle level must have one color meeting
every slice over a preconnected base. In the barrier application,
use the physical cutoff

    2 diam Γ([c₀,d]) − |R−D|.

It is positive at t=1 and at every retained incidence since S is
on C→D. At a collapsed input, a live projected pair would require
c₀=d, making the cutoff strictly negative. This handles the case
where the middle arc approaches a full turn. With the cutoff in
place, a putative separation gives a scalar level whose compact
projected closure misses H. Its two colors contradict the slice
lemma. The lower order s≤c₀ can only overlap the retained order
at t=0. Thus [upper_spans](../SquarePeg/EncounterUpper.lean)
prevents relative clopen separation of the two ends. It requires
no compact crossing component in the live space.

**The scale test.** Put z=R/P and w=C/P′=1/(2z). Use A=α(R),
B₁=β(R), C₁=δ(C), arguments of z, z−1, w−1. The
[continuation lemma](../SquarePeg/EncounterLift.lean) gives joint
continuity from the individually calibrated lifts. Their values
at the two ends, in eighths of a turn, are (−1,−3,3) and
(1,3,−3). In particular [three tests](../SquarePeg/EncounterAxis.lean)
give real z in (0,1/2), (1/2,1), (1,∞) on possibly different
proper pairs, using C₁=0, B₁=A+C₁ and B₁=0 respectively.

Any integer B₁ requires |z|>1. Any integer C₁ requires |z|<1/2.
On the band 1/2≤|z|≤1 where B₁,C₁ have the same sign, the two
boundary levels of |z| cannot be separated by a clopen. Indeed
a separation would let a [continuous interpolation](../SquarePeg/EncounterSwitch.lean)
switch between B₁ on the small side and −C₁ on the large side
without crossing zero. Both are negative at t=0 and positive at
t=1, impossible. The pair of floors is locally constant on this
closed band. By [localization](../SquarePeg/EncounterLabel.lean)
some pair retains the obstruction. The resulting
[scale match](../SquarePeg/EncounterScale.lean) follows by
testing the difference with a continuous target there.

**The contacts.** On this band Re(z−1), Re(w−1)<0, giving
|B₁+C₁|>1/2. The two real readings of arg((Z−P)/(Z−P′))
at R,C have difference B₁+C₁. If B₁>0 and |R|≤1, failure of
a strictly intermediate half-integer would put the R reading
in the upper half of a turn cut at half-integers and C in the
lower half. Hence the imaginary parts of (Z−P) conjugate(Z−P′)
at R,C would be nonnegative and nonpositive respectively. The
[identities](../SquarePeg/EncounterSigns.lean) give

    1 ≤ Re R + Im R ≤ |R|² ≤ 1.

Equality implies R=1 or i. Strict order excludes both. For B₁<0
and |R|≥1 the inequalities reverse. The same strict half-integer
on both traversals gives [two contacts](../SquarePeg/EncounterTraversal.lean),
transported to the [original curve](../SquarePeg/EncounterPhysical.lean)
before [combining the conclusions](../SquarePeg/EncounterJoint.lean).
This proof uses no regularity or isolation of the hits.

**Protection.** Record s, the two hit parameters and both open
segment fractions as [real marks](../SquarePeg/EncounterMarks.lean).
The equations are closed and the inequalities open. The marked
space on fixed sheets is locally compact and second countable.
Its compact exhaustion projects to a countable closed cover of
the favorable half. [Baire](../SquarePeg/EncounterWindow.lean)
gives the [compact subinterval assertion](../SquarePeg/EncounterProtected.lean).
Positive gauges include |DB|, the distance of the two hits from
each other and both fractions' distances to the endpoints. Each
is evaluated on the marked set itself. The interval covered
may be smaller than the image of the compact set.

The [exact alternative](../SquarePeg/EncounterContinuation.lean)
uses a different argument. Let f be the relative side length and
g=|DB| on the selected pair of sheets. All [positive superlevels
of g](../SquarePeg/EncounterSize.lean) are compact. If g is
bounded below by a positive number on f=t, choose a smaller
positive cutoff d₀. On g=d₀ compactness gives a whole interval
around t missed by f. Within g≥d₀ the portions below and above
that interval cannot be separated by a clopen. Such a partition
would [extend by the sign of f−t](../SquarePeg/EncounterCore.lean)
on g≤d₀ and separate the original ends. Compact component
separation now gives a [connected crossing](../SquarePeg/EncounterCross.lean).
Thus failure of the crossing gives small pairs at equality,
without a limiting change of ratio.

## Review and remaining gap

Euclid supplied the ordered passage and the two placement tests.
Degree and Connector checked the passage. Degree and Scale checked
the two-sheet refinement and Euclid responded. The lead supplied
the strict common half-integer test, independently checked by
Degree and Euclid, and the two protection arguments. Degree also
derived the [signed real-level order](2026-12-20-c4-level.md),
checked by Euclid. Scale classified possible collapses there.
Turn refined Degree's joined midpoint comparison by a support
gap. Cusp examined the one-turn geometry. All seven roles ran.
The [placement and exceptional-sheet test](2026-12-20-c4-placement.md)
and the Jordan and degree applications remain paper arguments.

A square needs both missing predictions matched to the right
configuration. Here the pairs share D and have different acute
endpoints. Both missing vertices are interior and neither of
the intermediate marks is a missing vertex. The next target is
to force a joint metric constraint using the two complementary
arcs, including when equal-scale pairs collapse. C4 and ROOT
remain open.
