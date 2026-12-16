# C4 · Two opposite signs and a third test at one acute endpoint

**Paper theorem under square exclusion.** At any limit of the
[actual-sign selection](2026-12-15-c4-actual-sign-parity.md) the
two strict tests of G with opposite missing signs can be made at
**one and the same acute endpoint**, with a strict test of H
between them. The common endpoint may vary in a nontrivial interval.
All three tests use increasing diagonals and the same choice of
initial or terminal sharing. This sharpens the alternatives in
[the moving-anchor argument](2026-12-15-c4-moving-acute-anchors.md)
and [the label argument](2026-12-15-c4-record-labels.md).
The proof uses no estimate on radial returns.

A separate result used here holds without square exclusion. On any
open parameter arc of a Jordan curve, **any two increasing diagonals
with their left prediction strictly left can be joined by a finite
chain of such diagonals**, each step keeping one endpoint fixed in
its role. Steps can jump over other diagonals. This conclusion does
not say the set of diagonals is connected in the plane of parameters.

## 1. Precise conclusions

Use a short real parameter chart on an oriented period-one Jordan
curve γ. Write ρ for signed distance positive in the left domain.
For an increasing diagonal x<y put

    B=γ(x),     C=γ(y),     α=(1+i)/2,     β=(1−i)/2,
    A*=B+α(C−B),            Q*=B+β(C−B),
    G=ρ(A*),                H=ρ(Q*).

With a common **start** fix x and vary the gap y−x. With a common
**end** fix y and vary the same gap. A strict G+ test is a compact
interval of positive gaps with opposite strict signs of G at its
ends and H>0 throughout. For G− require H<0. Interchange G and H
for the other two tests. Signs always refer to the **missing** point.

Take the order, full winding vector, support bins and limit p of
[#229](2026-12-15-c4-actual-sign-parity.md). Reverse the parameter
first if needed to use ABC, with B the middle parameter of the
selected triples. After reversal use the new left side, negate all
three oriented winding numbers and keep the same physical supporting
disks. Both sign names have then exchanged, preserving the assertion
about the two odd degrees.

In **every** neighborhood of p, with **any** positive upper bound
on the gaps, there are three disjoint, strictly ordered test intervals
and a nondegenerate compact interval of common endpoints, either all
starts or all ends. Throughout it the tests in increasing gap order are

    G+, H of one fixed sign, G−     or     G−, H of one fixed sign, G+.

One compact connected family of triples of genuine triangles covers
the common interval. Within each tuple the other acute endpoints
are pairwise different. All vertices can be confined to the given
neighborhood. The leg lengths and the distances between the three
other acute endpoints have positive lower bounds on this compact
family. We allow all parameter orders for the actual right vertices
of these final tests. The original ABC selection and its labels
are used to force the tests, with no claim that they are retained.

## 2. A slit forces strict samples on every nearby fiber

Translate a pivot q to the origin. Use E(u)=γ(q−u), F(v)=γ(q+v)
in translated coordinates, with u,v nonnegative and u+v>0. Suppose
that on **both incident axes** G has a prescribed weak sign for
all sufficiently small positive parameters. Work in a small oriented
Jordan chart. Define the outgoing integer d by the change of argument
about zero from F to αF through the prescribed closed half of the
chart punctured at zero. The change is 45°+360°d. For the incoming
integer j use E to βE in that same half, with change −45°+360°j.
Both are constant along their punctured axes by continuity in the
chart. There is no sign hypothesis here on H.

If **either integer is nonzero**, then in every sufficiently small
box the following conclusions hold.

* Each sufficiently small u>0 has some v>0 in the box with the
  **strict opposite** G sign.
* Each sufficiently small v>0 has some u>0 in the box with the
  strict opposite G sign.

The smallness thresholds can depend on the box. To check the claim
for d, use the earlier slit of [the two-slit calculation, §3](2026-12-16-c4-two-slits.md#3-a-fixed-outer-cut-and-the-readings-at-the-opposite-axis).
Only the one prediction is used. Here are the details in a form
that applies to weak inequalities. On the relative weak sign set
push A* a positive height into the prescribed side in the chart,
giving W. Use so little displacement that |W−A*|<|C−B|/100.
Write P(t) for γ from a fixed earlier cut to B, in increasing
order rescaled to the unit interval. The integer N is the change
of argument of

    (P(t)−W)/(P(t)−C)

after subtracting the difference of the principal endpoint angles,
in full turns. The outer ratio is close to 1 by making the box
small after fixing the cut. At B the ratio is within 1/100 of α.
Everywhere both factors are nonzero, by the push and injectivity.
A common sufficiently small positive push works near any point of
the weak set, and varying the push down to any smaller **positive**
height preserves the integer. Thus N is unambiguous and locally
constant on this set, even at boundary contacts.

One may use a continuous push on the whole punctured set. In a
compact chart rectangle about the predictions, bound the change
of the inverse chart uniformly by |C−B|/100 using successively
smaller heights on dyadic distance ranges. Concretely on
2⁻ⁿ⁻¹≤|C−B|≤2⁻ⁿ choose a height bound valid also for all smaller
heights, with strict error less than 2⁻ⁿ⁻¹/100 and room to the
edge of the chart. At shared endpoints take the smaller of the
two bounds and interpolate linearly on each range.

At u=0, N=d. Indeed join C to W in the chart through its prescribed
open half, staying in the disk missing the remote cut. The slit
misses that path, including its endpoints. Following the ratio as
the test point moves from C to W gives the same lift at B as the
prescribed change of argument, including the short push. At v=0
we have N=0. Choose one last exit of E at radius r before the remote
cut, so the whole slit has modulus at least r. Such exits approach
zero by compactness and injectivity. Here C=0 and |W|<r since
|A*|=r/√2. The ratio stays in the open right half-plane, giving
zero, and the entire punctured axis has that integer by connectedness.

For a fixed small v₀>0 all points (u,v₀) of the weak sign set
with sufficiently small u have reading d. If the whole segment
from (u,0) to (u,v₀) were in that set, its reading would be zero
throughout. This excludes every such segment when d≠0. Fixing u₀
gives the other assertion. For j use the later slit based at C,
reversing the parameter and using β on the reversed diagonal.
The prescribed physical side is unchanged. This proves both claims.

**When G≤0 on both axes, at least one integer must be nonzero.**
Use the [first-hit cap lifts](2026-12-16-c4-long-crossing.md#1-lifted-caps-and-repeated-directions)
with fᵣ<eᵣ<fᵣ+360, for outgoing and incoming first-hit angles.
Put s=r/√2. The right cap lift based at F has interval
[eₛ−360,fₛ], and the lift based at E has interval [eₛ,fₛ+360].
In particular

    fᵣ+45+360d ≤ fₛ,        eₛ ≤ eᵣ−45+360j.

The change of base matters in the second inequality. Only the
paths αF and βE in the closed right domain are needed. The cap
argument compares the corresponding first-hit paths in the closed
caps, allowing equality and returns of the rest of the curve. If
both integers vanished then e−f would decrease by at least 90°
at each step, impossible in four steps.

## 3. Chains of positive chords

Work on any open parameter interval of length at most one. Use
only increasing pairs in that interval. The chords with G>0 include
a whole chord in every open subinterval. Indeed the [two-disk
construction](2026-12-15-c4-shared-vertices.md#short-forward-chords-with-nearly-maximal-interior-clearance)
gives chord length h with the full left shift of B having clearance
(1−o(1))h in the left domain, and A* is at distance h/√2 from
that shift. The exterior version applies in the negative orientation.

Suppose two positive chords cannot be joined by the chain in §1.
Color the chords by whether they can be reached from the first one.
For each color the set of starts and the set of ends are open, by
continuity with the other endpoint fixed. The two sets of starts
are disjoint and so are the two sets of ends. The closures of the
start sets cover the interval and intersect at some q. **Whole**
positive chords of each color approach q. Indeed in any neighborhood
take an open interval of starts of the desired color and then a
whole positive chord inside it. Thus q is also in both closures
of end sets. No positive chord can be incident to q, by openness
and disjointness of each pair of endpoint sets. We have G≤0 on
both axes there.

Section 2 gives positive straddling chords for **all** sufficiently
near incoming starts and for **all** sufficiently near outgoing
ends. On the first punctured interval the start color is constant
by connectedness. On the second the end color is constant for the
same reason. Apply §2 once more in a box fitting inside these two
intervals to get a single straddling chord, so both colors agree.
Every sufficiently short chord near q has an incoming start or
an outgoing end, also when one endpoint is q. This contradicts
the accumulation of whole positive chords of the other color.
This proves the chain assertion without using square exclusion.

## 4. Forcing both signs of G

Now assume square exclusion. Suppose on a chart about p there
is no common start or common end admitting strict G tests with
both missing signs. Lift the argument of G+iH in quarter turns
to a continuous θ on the open triangle of increasing chords.
This is possible by convexity and square exclusion.

Each positive chord has a unique integer label n with

    4n−1 < θ < 4n+1.

Two positive chords sharing their start cannot have different
labels. A continuous sweep of the other parameter would strictly
cross 4n+1 and 4n+3 for the smaller label n. Trim to disjoint
small bands about these levels to obtain G+ and G−. Explicitly,
from the lower value take the first hit of the upper edge of
each band and the last hit of its lower edge before that. The
two edges have opposite strict G signs and the whole band has
one strict H sign. This works for a plateau at an axis level.
The same argument applies to chords sharing an end. Section 3
therefore gives just **one** label. Normalize it to zero.
On the whole triangle −3≤θ≤3 by continuity, since going strictly
past either endpoint gives a new positive label.

Call a chord high if θ>1, low if θ<−1. They are exactly the
two possibilities for G<0 in this strip. Their open sets of
starts are disjoint. A row meeting both would strictly cross −1
and 1, again giving both forbidden tests. Their open sets of ends
are disjoint for the same reason.

Both high and low **whole chords** approach p. Use the first two
paragraphs of [the moving-anchor argument, §5](2026-12-15-c4-moving-acute-anchors.md#5-recovering-signs-without-identifying-the-two-selections).
The two odd actual-sign degrees at the selected positive gap,
the terminal hole for order ABC and the marked rectangle give
separate strict G+ and G− tests arbitrarily close to p at
arbitrarily small gaps. This step precedes any assumption about
other tests there. At the negative-G sample of the G+ test the
angle must be in (1,2) or (−3,−2). The second is impossible
on a strict G+ test because the angle starts in (0,1) at the
positive-G sample and stays in (0,2) as H remains positive. Likewise a strict G− test goes
from the interval (−1,0) to (−2,−1), or vice versa. Thus the
claimed high and low samples tend to p in both endpoints.

By openness and projection disjointness, no chord incident to p
can be high or low. Thus G≥0 on both axes. The outgoing
correction d in §2 is nonzero by [transport between support cuts](2026-12-16-c4-slit-barrier.md#4-applying-transport-to-the-nested-bins).
Here every row obeys θ≤1 throughout or θ≥−1 throughout.
In brief, after removing the two outer levels separately, the
respective bounds transport one sign degree to zero between
nearby cuts with a common bound. A nested support endpoint at p
is already impossible. If d=0 and p is interior, split a fine
odd bin at p. The [ordinary cut](2026-12-16-c4-ordinary-cut.md#4-retaining-the-three-labels)
gives zero total degree on each piece for the selected vector,
so both sign degrees vanish on each piece. Additivity contradicts
oddness. This uses the original #229 vector and supporting disks
even in the reversed parametrization.

With d≠0, §2 now gives negative-G straddling chords on every
sufficiently near incoming start and outgoing end. Repeat the
last paragraph of §3 with high and low as the two colors. The
single color obtained contradicts the shrinking chords of both
types. This proves the existence of the two strict G tests.

## 5. Three tests on one connected family

The G intervals are disjoint because their H signs differ. On the
gap interval between them H changes strict sign. Isolate H zeros
in finitely many disjoint subintervals of one strict G sign each,
using compactness and the absence of a simultaneous zero. At least
one retains opposite endpoint signs for H. It can be chosen strictly
between the two G intervals, by their strict H margins. This is the
intermediate test. The endpoints used throughout are either all
starts or all ends. Shrink the chart at the outset to meet any
requested bounds on gaps and neighborhoods, using uniform continuity
of γ and its inverse for the genuine right vertices.

All strict bounds persist on a compact nondegenerate interval of
the common parameter after shrinking about the chosen value. Apply
[continuum projection](../SquarePeg/RootProjection.lean) successively
to the three scalar equations on their fixed intervals, each time
retaining the whole preceding tuple as base. The resulting compact
connected family has the asserted projection. All its diagonals
stay noncollapsed and have different free endpoints by the positive,
strictly separated gap intervals and injectivity. Compactness gives
the positive minima claimed in §1.

**Scope.** [SlitIndex](../SquarePeg/SlitIndex.lean) proves the
continuous integer reading and passage from the displaced ratio
hypotheses. [OrdinaryCaps](../SquarePeg/OrdinaryCaps.lean) checks
the drift arithmetic. [ChordChains](../SquarePeg/ChordChains.lean)
and [EndpointColors](../SquarePeg/EndpointColors.lean) prove the
two-color obstruction and finite chain theorem given the indicated
density, openness and passage inputs. The Jordan applications,
support degree and selection arguments in this note are on paper.
The middle H test gives an opposite pair with one of the two G tests.
These triangles still have different full diagonals. A connected
family of tuples need not give a sign change on a connected set of
genuine single triangles. C4 and ROOT remain open.
