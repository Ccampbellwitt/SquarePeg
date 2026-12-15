# C4 · Strict nested tests at a moving terminal vertex

**Paper results under square exclusion.** We use the
[actual sign count](2026-12-15-c4-actual-sign-parity.md),
[linked classes](2026-12-15-c4-linked-diagonal-classes.md) and
[nested endpoint degree](2026-12-15-c4-nested-acute-endpoints.md).
The two selections below are separate. C4 and ROOT remain open.

## 1. What is forced

On the fixed Jordan embedding γ use a short lift, a terminal parameter
v, a positive gap h and the following notation.

    α=(1+i)/2, β=(1−i)/2, B=γ(v−h), C=γ(v)
    G(v,h)=ρ(βB+αC),       H(v,h)=ρ(αB+βC).

The **first argument is now the terminal parameter**. The two marked
points in ρ are A* and Q*, respectively. Take ρ positive on the left.
On an increasing diagonal the sign of a G contact is the sign of H,
and conversely. There is no simultaneous zero at a positive gap.

A strict G test means a compact positive gap interval with opposite
strict G signs at its ends and one strict H sign throughout. We can
also prescribe labels of all G roots there. Use the reversed roles
for an H test. Lists of tests below have **disjoint, strictly ordered**
gap intervals at the same terminal. They persist throughout a
nondegenerate closed interval of terminals with fixed test intervals.
All assertions about arbitrarily close tests allow an arbitrarily
small upper bound on all gaps.

* **Two fixed classes.** Keep the positive orientation and the nested
  classes I,J of the first result of #230. G has order ABC in I and H
  has order BQC in J. At their common limiting position z, for every
  fixed sufficiently late parent pair, both lists

      G in I then H in J,       H in J then G in I

  occur arbitrarily close, in order of **increasing** gap. Both use
  terminal sharing. Their intervals of terminals can differ.
  If the J contact occurs at z at every sufficiently small gap,
  there is a **single** terminal interval with H, G and then any
  prescribed finite number of H tests, all in the specified classes.
  The extra H tests can be required to have successively larger legs,
  larger also than both first legs by any fixed factor. In general
  gap order alone does not give leg order.

* **Actual signs.** With the separate selection of #229, choose the
  orientation as in §5. At its limit p both signs of a strict G test
  occur arbitrarily close, keeping ABC and the chosen winding vector.
  In every sufficiently small incoming chart about p we get at least
  one of the following possibilities.

  1. A strict G and a strict H test with opposite missing signs at the
     same terminal.
  2. Three strict tests G,H,G or H,G,H at the same terminal.
  3. For all sufficiently small h>0,

         G(p,h) ≤ 0 ≤ H(p,h).

     Both inequalities are simultaneously strict at arbitrarily
     small gaps. Arbitrarily near p there are terminal intervals
     with the list H+,G+ and others with G−,H−. These lists record
     the actual missing signs. The second contact in H+,G+ can
     retain the chosen ABC label.

  The third conclusion holds under local absence of the first two.
  If they are also absent for common initial endpoints, §7 forces
  the same weak reversal on both arms at p.
  Signs in this selection refer to the left domain of the chosen
  orientation, possibly the exterior. In particular this alternative
  forces a specific reversal of the usual sides of **both** diagonal
  completions along one whole germ. It gives no bound on turns.

On each interval a single compact connected family of simultaneous
genuine triangles covers the terminal interval. Start with that
interval as base and apply [continuum projection](../SquarePeg/RootProjection.lean)
successively to the strict tests, reversing the two sample points if
needed. The next equation uses the terminal of the same base point.
All legs and separations of initial parameters have positive minima
on this family. All vertices on the curve can be confined to any
prescribed neighborhood of the limiting parameter by inverse
continuity. Protection is per compact family. No uniform estimate
survives the quantifier over neighborhoods.

## 2. Transfer from the bottom to a vertical side

Work on a closed rectangle of terminals and positive gaps. Let Y be
one scalar residual. Suppose a clopen selection of its zeros misses
the top. At the bottom suppose a clopen part of this selection
has odd scalar degree, its terminal projection is in the interior,
and is disjoint from the projections of the remaining selected
bottom zeros. All selections on this closed slab are compact.

Isolate the indicated bottom part by finitely many disjoint closed
intervals with nonzero endpoint values containing only these zeros
among **all** bottom zeros. Indeed it is compact and separated from
all other zeros there. Cover by finitely many open intervals with
closures avoiding the others and the ends, then merge touching
closures. At least one interval has opposite endpoint signs by
additivity and the scalar degree formula. Restrict the whole
rectangle horizontally to that interval. The fine localization
was needed only on the bottom.

In the restricted rectangle take an open neighborhood M of the
selected zeros with closure disjoint from the other zeros and the
top. On **one** of the two terminal sides there is a strict change
of Y along a closed interval entirely in M. This is
[marked_wall](../SquarePeg/MarkedWall.lean), after affine rescaling
and possible negation of Y. In particular, all zeros on this test
have the prescribed mark. We may require a single missing sign
throughout by first selecting an odd sign part and taking M inside
that strict sign set.

Here is the proof behind the Lean step. Clip and rescale Y on a
sufficiently small symmetric band to a function f in [0,1]. No
point of the open band meets the frontier of M or the part of the
bottom outside M. The bottom corners take values 0 and 1. By
[band choice](../SquarePeg/BandChoice.lean) and the
[contractible lift](../SquarePeg/BandLift.lean), one connected
component of the open band has a continuous extension of f from that
component, binary elsewhere, distinguishing the bottom corners.
It must meet the bottom, so is contained in M. The extension is
constant on top. One vertical side therefore runs between 0 and 1.
An [open crossing](../SquarePeg/OpenCrossing.lean) on this side
between the two levels contains an interval running from 1/4 to
3/4 inside the chosen component. This proves a **strict** test.
A component with a nonconstant projection alone would not give the
sign change.

We also use a one-dimensional trimming observation. On a compact
interval where Y takes opposite endpoint signs, zeros can be
isolated in finitely many disjoint subintervals of constant strict
missing sign, using square exclusion and the same compact separation.
Some subinterval still has opposite endpoint signs. If needed it
can be shortened away from the original endpoints by continuity.
This works for intervals of zeros and for infinitely many zeros.

## 3. Retain the larger test on that same terminal

Fix parent classes X (larger) and Y (smaller), one of each kind.
Use the ordered count D of #230. The direction of its inequality is
immaterial modulo two by the zero total scalar degrees. Suppose
that at some admissible gap d the selected X projection misses a
closed interval N about the proposed terminal. At the bottom
gap a<d suppose there is a smaller subcollection Y' localized
strictly inside N with D(X,Y') odd. We use a sufficiently small a
for the fixed labels and subdivisions. Do **not** continue Y' above
its own threshold.

For a parent Y root at (v,h) in N × [a,d], mark it by the mod-two
degree in g of the selected X roots at this terminal in h<g<d.
There is no root at the lower end by square exclusion or at the
upper end by the hole. Thus the mark is locally constant by
excision, and is zero at h=d. Use d below the thresholds for both
parents. The degree of the marked part of Y' at a is odd, by
[the wedge computation, §§2 and 6](2026-12-15-c4-nested-acute-endpoints.md#2-starting-degree-and-the-effect-of-unequal-gaps).
Specifically, at g=a the ordering is the ordering of terminal
parameters. At g=d the separated product has zero degree since Y'
has zero total degree. The remaining equality face counts just
the displayed mark, by projection to the smaller variable. This
uses the full Y' with both signs before splitting its marked part.

At fixed a the terminal determines the whole Y triangle, including
its middle parameter and all class labels. Different selected
bottom parts thus have disjoint compact projections, even when
the H middle parameter is Q rather than either acute parameter.
Apply §2 to the parent selection with mark one. On the resulting
vertical Y test let h₀ be its **largest zero**. Its mark gives a
strict X test above h₀ by isolating the odd scalar degree and
trimming. Shorten the upper end of the Y test to lie strictly
below that X test, keeping it above h₀ with its original strict
sign. This step allows a whole interval of Y zeros. Both tests
persist on a terminal neighborhood by continuity and compact
clopen isolation. No choice of continuous roots was made.

## 4. Every linked limit, including a pinned terminal

Use any nested sequence of odd child pairs converging to z as in
#230. Fix the parent labels and a desired terminal neighborhood
and gap bound. To get **H then G**, first choose a much finer odd
pair inside the neighborhood. Keep its G selection fixed. The
H marginal of the ordered count on further H middle cuts takes
both values. It has a transition q in that small closed H bin by
density and connectedness. By [before_terminal](../SquarePeg/AcuteTests.lean)
at q there is an arbitrarily small admissible d with no G of
order ABC. At that d choose N about q by compactness. Two finer
H cuts strictly in N with different marginal values yield Y'
with odd D. Its terminal projection lies strictly inside N for
small enough a, since the right vertex is between the acute
endpoints. Section 3 applies.

Call a position supported if every neighborhood contains both
bins of some odd descendant pair. The preceding proof of H then G
works at every supported position. Every transition of either
marginal is supported. Indeed take two cuts arbitrarily close
with different counts and subdivide both classes to a common fine
stage. By additivity an odd child pair occurs with the restricted
middle bin between the cuts. Its other bin intersects that bin by
the separation argument of #230 and has arbitrarily small mesh.

For **G then H** take a fine odd pair as before and a transition
p of its G marginal, keeping this pair's H selection fixed. If
arbitrarily small gaps miss that H selection at p, choose d first
and then G cuts in its hole, exactly as above. Otherwise the
following argument applies at p. It also proves the assertion in
§1 about a pin of J at z, using z itself as p in that case.

**The pin.** Translate γ(p) to zero and write x(t)=γ(p−t) in the
translated coordinates. Every sufficiently small t>0 has

    α x(t) = x(T(t)),     0 < T(t) < t

in the selected H class. The inverse parametrization gives
continuity and injectivity of T. It is increasing since it tends
to zero at zero. In particular the image subarc is oriented toward
zero in order of decreasing t.

In an arbitrarily small fixed positive gap block one can arrange
oriented image secants of both determinant signs against **every**
nonzero direction. Indeed take eight successive parameters from
the pin iteration. The displacements on the image between neighbors
starting at indices 0,2,4,6 are a nonzero vector multiplied by
1, i/2, −1/4, −i/8. Use the block containing these parameters,
enlarged slightly within the pin interval. This is
[terminal_pin_block](../SquarePeg/TerminalPinBlock.lean).

Keep the earlier parameter p−t in that block and vary the
terminal v. The predicted H point becomes

    α x(t) + β (γ(v)−γ(p)),

where the difference is translation invariant. For **every**
sufficiently close v other than p, the H residual has both strict
signs on the block. Otherwise take a sequence of nonzero
translations tending to zero, one fixed forbidden sign and a
limiting unit direction. An oriented secant with determinant
positive against that direction forces a translated point on
the open left side by the [strip argument in §4](2026-12-15-c4-four-roles.md#4-ruling-out-every-pinned-pair).
Negative determinant gives the other side by reversing orientation.
The argument uses a compact subarc and the secants can be interior
to the enlarged block. By compactness all nearby roots on the
block retain the class, order and missing sign of the pin. The
gaps in this test are t+v−p, not t. After choosing the terminal,
the resulting strict test persists with **fixed gaps** on a
smaller neighborhood.

Choose any finite number of such blocks first, disjoint and
separated in physical leg by the desired factor. The next smaller
block can be chosen below the positive minimum on the preceding
one by uniform continuity. Leave strict margins and restrict the
terminal neighborhood for all blocks together. Now obtain H then
G in this neighborhood with gaps and legs smaller than all blocks
by the required margins, using support at p. Its terminal interval
contains a point different from p. At that point attach all the
outer H tests and shrink the interval once more. This proves both
orders there. It uses no relation between parameter gap and chord
length on an arbitrary returning arc.

In particular if there is no strict alternating triple in the two
parent classes, no supported position has even **one** strict
parent test in range. Otherwise put both smaller tests below it
with the appropriate order. The supported set is closed (relative
to the chart) and nowhere dense in this case. For closedness use
the neighborhood definition, and for empty interior use the strict
pairs arbitrarily near every supported position.

## 5. Recovering signs without identifying the two selections

Start again with [#229](2026-12-15-c4-actual-sign-parity.md).
If necessary reverse the parameter to put its order in the form
ABC. This does not move any physical vertices. The earlier and
later acutes are then B,C, and A*=βB+αC as in §1. Use the new
left domain as positive, swapping both sign names if reversed.
Carry along the original labels by the same reversal, without
recomputing any support lists. By [#230 §4](2026-12-15-c4-linked-diagonal-classes.md#4-a-second-choice-retaining-opposite-actual-signs)
the scalar G degrees at a small positive gap are odd for each
sign in the nested bins. Using v instead of the start is an affine
change of coordinate at fixed gap.

Keep a fixed late parent. At p, the limit of these bins, use
[the terminal minimum](../SquarePeg/TerminalGerm.lean) to find an
arbitrarily small upper gap missing G of order ABC. Choose a closed
terminal neighborhood in this hole. A fine nested bin gives odd
degree for each sign at a sufficiently small bottom gap with all
its terminals inside the neighborhood. Apply §2 separately to the
two parent sign selections. This gives arbitrarily small strict
G+ and G− tests arbitrarily near p. Neither their terminals nor
their intervals are identified.

For the rest of the proof assume neither of the first two
alternatives in §1 occurs in a fixed small chart about p. Here
**all** right vertex orders are allowed. At terminals dense in
any open subinterval there are H<0 samples at arbitrarily short
prescribed upper scales, in the sense that for each bound the
set of terminals with such a sample is dense. The same holds for
G>0 separately. Use the [two-disk construction](2026-12-15-c4-shared-vertices.md)
in the respective domain. The diagonal prediction differs from a
full-shift endpoint by the chord length divided by √2 while the
clearance ratio tends to one. The exterior version works as well.
We use density only after fixing strict open conditions.

At **any** G+ test, H is nonnegative at every larger gap in the
chart. If it were negative somewhere later, retain that sample
and the test on an open terminal interval and take a terminal
there with a negative H sample before the test. Trimming both H
changes gives H,G,H with separated intervals. Dually at any H−
test, G is nonpositive at every larger gap. Thus the G+ tests
approaching p imply H(p,h)≥0 for all small h>0.

## 6. Excluding equality on a whole germ

We first show that H(p,h) is not identically zero on any punctured
initial interval. Write E for the incoming germ relative to γ(p),
parametrized **outwards** by x(t) as in §4, and F for the outgoing
germ. An exact pin maps E by α onto either E or F as germs.
Indeed the inverse parametrization along the image is continuous
and injective, hence strictly monotone in a small lift from p.
Choose G+ terminals tending to p with test gaps tending to zero,
different from p by openness. Write their nonzero displacement
vectors as Tₙ and take a limiting unit direction e. On any fixed
compact subarc of αE the translates by βTₙ stay in the closed left
domain for all large n, by the larger-gap inequality of §5.
Consequently every secant S of the image, **oriented along γ**,
has det(S,βe)≥0 by the strip argument.

If αE covers E, the induced positive parameter map sends t to a
strictly smaller parameter after shrinking. It has no positive
fixed point. If it increased every small parameter, its inverse
could be iterated toward zero, multiplying a nonzero radius by
√2 indefinitely. This contradicts boundedness. The block in §4
now contradicts the determinant bound.

If αE covers F, write D for a secant in **outward** order on E.
The image orientation is now outward, so

    0 ≤ det(αD, βe) = −(D · e)/2.

This is impossible. On a subsequence the terminals belong to E
or to αE. In the first case E has points in directions tending
to e, in the second to the direction of (1−i)e. Both have positive
dot product with e. Subtract a sufficiently small earlier point
of E to get a strictly positive secant. See
[pin_outgoing_secant](../SquarePeg/TerminalPinBlock.lean).
This also explains why a pin with the other linear order cannot
simply be treated as a contracting self-map.

There are therefore arbitrarily small d with H(p,d)>0. For each
such d take a nearby G− test below d, preserving H(v,d)>0.
There is a strict H test above it, and it must be H− since a
positive one would give the first alternative. We have obtained
H− tests arbitrarily near p at arbitrarily small scales. By §5,
G(p,h)≤0 for all small h. It too cannot vanish on a whole germ.
Repeat the pin proof with βE translated by αTₙ from the H−
terminals, now staying in the closed right domain. A self-map
has the conjugate four secants. For the image on F the required
inequality is

    0 ≥ det(βD, αe) = (D · e)/2,

contradicted by the same proof using e or (1+i)e.

The relatively open sets G<0 and H>0 cover every small punctured
gap interval at p by square exclusion. Both are nonempty, so
they overlap by connectedness. At each such fixed gap both wrong
signs persist throughout a terminal neighborhood. Finally take a
G+ test near p and a terminal with a smaller negative H sample.
The intervening strict H test has to be positive. This gives
H+,G+. Starting with H− and a smaller positive G sample gives
G−,H−. In either construction the original upper gap bound was
arbitrary. This proves the third alternative.

## 7. Both endpoint directions at a change of label

There is an additional restriction if the first two alternatives
are absent also with a common **initial** parameter, still with
all orders allowed. Then in the third case **every sufficiently
short increasing chord incident to p** has G≤0≤H. The conclusion
now applies to the outgoing arm too. In an isolated change of
label it holds even on all nearby chords straddling p. The
[first-hit argument](2026-12-15-c4-straddling-diagonals.md)
rules out that isolated case.

Take a small open interval about p and the triangle of increasing
chords (u,v) in it. Use a continuous lift θ of the argument of
G(v,v−u)+iH(v,v−u) measured in quarter turns. This exists by
contractibility and square exclusion. A chord with G>0>H has
label j when

    4j−1 < θ < 4j.

There are such chords inside every subinterval. More precisely,
given an open interval of terminals and a sufficiently small
upper bound on the gap, take a terminal with both a G>0 sample
and an H<0 sample below the bound. The two requirements are
open dense separately by §5, with endpoints inside the chart.
If there is no simultaneous sample between those two, the path
of directions avoids the open fourth quadrant. In the remaining
closed arc it must cross both levels 1 and 2 modulo four, since
the G>0 sample is strictly before 1 and the H<0 sample strictly
after 2 in that arc. This gives opposite strict tests. As usual
one trims to small disjoint bands around the indicated levels so
the other coordinate has fixed strict sign.

On the entire row of the initial endpoint and the entire column
of the terminal endpoint of a chord of label j we have

    4j−3 ≤ θ ≤ 4j+2.

Leaving this closed strip would cross three consecutive integer
levels, giving an alternating triple on that fiber. For example
on the increasing side take successive passages through small
bands around 4j, 4j+1, 4j+2. Reversing the path if necessary gives
the tests in increasing gap order. Comparing two labelled chords
via the earlier start and the later end shows that the labels
differ by at most one. For different labels j and j+1 the common
chord used in the comparison has

    4j+1 ≤ θ ≤ 4j+2,

hence G≤0≤H. The same holds using **either** start with the
other end whenever those parameters are strictly increasing.

To see that two labels must actually approach p, fix d with
G(p,d)<0<H(p,d) inside the chart, supplied by §6. For v near p
the angle at this gap stays in (4k+1,4k+2) for a fixed k. In a
nearby terminal interval with H+,G+ below d choose a labelled
sample at an even smaller gap as above. Its label is k or k+1 by
the column bound. From k+1 the passage to the angle at d would
give strict tests G− and H− at that same terminal, contradicting
absence of opposite pairs. Thus its label is k. Likewise a
terminal interval with G−,H− gives label k+1. Taking these
intervals and gaps arbitrarily close to p and zero respectively
gives **whole chords** of both labels shrinking to p.

For precision let L and R consist of positions with arbitrarily
small whole chords of label k and k+1 respectively in every
neighborhood. These relatively closed sets cover the parameter
interval by density and the two-label bound. Both contain p.
Every increasing chord between L and R, in either order, obeys
the weak inequalities by the preceding comparison and continuity.
This includes all incident chords at p. If p is isolated in L ∩ R,
each sufficiently short punctured side has just one label by
connectedness. The labels on the sides must differ. Indeed every
strictly labelled chord has both endpoints in open sets of starts
and ends of that label. Each of those open sets lies in the
corresponding closed set L or R, since a different arbitrarily
short labelled chord there would contradict the row or column
bound at a shared endpoint. Thus the sequences of both labels
shrinking to p force both labels on the punctured sides. This
proves the straddling assertion in this case. With accumulating
changes we only have the stated comparison between sets.

## 8. Limits of these implications

A reversed pair of sides by itself is possible on a Jordan germ.
For example take incoming and outgoing points of radius r at angles
c log r and c log r + π, where c log √2 = π. Join their outer
ends on the circle to obtain a Jordan curve. Approaching zero along
the incoming arm, the left domain is on its clockwise side, as
seen by untwisting the disk via the orientation-preserving radial
rotation by −c log r. Relative to the incoming direction at the new
radius r/√2, the two predicted corners βx and αx have offsets
3π/4 and 5π/4 respectively. Thus G<0<H on this terminal germ.
This example tests only the sign inference. It is not asserted
to be square-free or to realize the degree selections.

Even the two nesting orders can approach one position without
overlapping in a residual model. On a positive gap strip take

    G(v,h)=h(v+3h)(v−h),     H(v,h)=h(v+2h)(v−2h).

The four simple roots alternate in v and the ordered count is odd.
At negative terminals the smaller test is G, at positive terminals
it is H. There is no common zero. This is a model of the scalar
counts only. It does not satisfy the full geometry required here.

To finish C4, a common terminal still needs the same **initial**
endpoint for complementary triangles, or another protected
fourth-contact argument. A change of nesting between different
terminal intervals cannot be interpolated without proving
connectedness of the relevant incidence set away from collapse.
The linked and actual-sign selections above cannot be conflated.
The degree, Jordan separation, disk and translation arguments in
this note are paper-level. The marked rectangle and the indicated
secant results are verified separately in Lean.
