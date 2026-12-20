# Strict retreat at a tie between farthest points

## The implication checked by Lean

Use exactly the [two-limit hypotheses](2026-12-19-c4-joint-proof.md).
These include one calibrated periodic Jordan curve, square exclusion,
a preconnected family of exterior frames, two zero angle residuals,
constant opposite integer readings summing to zero, the two specified
real long-gap limits, and bounded c on each positive b+1−c slice.
See the complete type of [farthest_contacts](../SquarePeg/ClipJoint.lean).
The two real tips may differ. Establishing these inputs for an
arbitrary hypothetical counterexample is still open.

For each sufficiently short comparison strip the theorem supplies
one connected union K of increasing compact connected sets. It
retains the conclusions of [two_orders](../SquarePeg/RunJoint.lean).
In the new pair coordinates write

    x < a < b < x+1,     A=γ(a), B=γ(b),
    G=γ(x)=A+(1+i)(B−A)/2,     H=A+(1−i)(B−A)/2.

Here x=b+span−1 is fixed by the pair. G is actual throughout K.
H has a single strict side on K. The additional contacts below can
leave the short strip, subject to b−a<1.

For each row take the maximum distance from the specified center
on each of the two closed arcs.

| Center | Q, the arc through the other acute vertex | R, the complementary arc |
| --- | --- | --- |
| B | [x,b] | [b,x+1] |
| A | [a,x+1] | [x,a] |

Let E(t) be the maximum distance on the entire curve from γ(t).
For **each row separately**, on this same K, Lean gives the following.

1. At every prescribed ratio 0 < λ < √2 there is a genuine triangle
   with Q=λR. The one-row theorem even permits λ to vary continuously
   with the center parameter, with a positive lower bound and the
   stated strict upper bound pointwise.
2. Given a continuous real f with 0 < d ≤ f(t) ≤ E(t) for every t and
   some fixed d, one can require Q=f(t) and R=E(t), with t the actual
   center parameter in the chosen row. This includes every constant
   level through minimum eccentricity, hence through half of any
   fixed chord length.
3. In particular one can take Q=R=E(t). Each open arc contains an
   actual farthest point. The separation of the two farthest points
   and the distance from G to the center are both at least a positive
   constant depending only on the curve. The same constant works
   for both choices of center and all strip widths.

In all three assertions the triangle permits strict retreat. With B
fixed one can move at most one of x,a arbitrarily little, preserving
the displayed cyclic order and both maxima, so that

    |γ(a′)−B| > √2 |γ(x′)−B|.

With A fixed the moved pair is x,b, giving the corresponding strict
inequality from A. The nearby marks are actual points of the curve.
The equality for a right triangle applies to the original marks only.

See [Full.genuine, Full.ratios, Full.prescribed and Full.ties](../SquarePeg/ClipBoth.lean)
and the explicit [reversal](../SquarePeg/ClipBack.lean). The two
existential quantifiers allow different triangles. In particular
neither farthest point is asserted to be H.

## How the localized index forces strictness

A plain intermediate value argument gives ties but can land on
a local minimum at x paired with a local maximum at a. The proof
uses a nonzero localized index and the fixed center to prevent
this from happening at every contact on the level.

**Keep the support.** The [full-window construction](../SquarePeg/RunGlobal.lean)
retains more than a meeting with each short comparison. After
enlarging the short window to contain a prescribed compact set,
the larger full window can still be taken arbitrarily far out in
the exhaustion. A component carrying the pushed short index in
that window lies in K. Subtracting the global jump leaves this
weight unchanged on each clopen by the exterior connection.
[Reversal](../SquarePeg/ClipMirror.lean) transfers the support for
the complementary index. The full class is negated in that reading.

**Cut the index.** Consider the first row. In one convex filling
use a compact connected short comparison and an exterior return
comparison between the same ends. On a larger window extend the
real mark from the compact zero set to a continuous u. For the
test F=Q−λR formed with u and b, the short jump agrees with the
full jump restricted to F≤0 on the first comparison. There are no
charged ties on either comparison. Indeed the active zeros on the
short segment have x close to b, or x+1 close to b. One radius
is then small and the other is at least half a fixed chord length.
On the two links to the segment the prediction is exterior. See
[the collar estimates](../SquarePeg/ClipNarrow.lean) and
[the end comparisons](../SquarePeg/ClipEdges.lean).

Suppose that every pair of comparison points in one F=0
component gave equal potential values for jumps localized
sufficiently near the supported component. Allow the neighborhood
to depend on the pair. Compactness gives [one clopen neighborhood](../SquarePeg/ClipUniform.lean)
working for all pairs. Take a clopen inside it with nonzero pushed
weight. Extend the resulting integer values on the boundary part of
F=0 [component by component](../SquarePeg/ClipExtension.lean).
A second potential with this jump on F=0 realizes the cut on both
comparisons. The exterior return gives index zero, contradicting
the chosen weight. This [cutting argument](../SquarePeg/ClipWindow.lean)
allows tangencies, disconnected levels and intervals of zeros.
It uses neither transverse approximation nor a choice of first hit.

**Control the paths.** At a genuine tied contact Q ≥ |AB| =
√2 |GB| and R=Q/λ. Both maxima strictly exceed |GB|. Hence both
are locally independent of u, even with a moving b. This is where
the strict λ bound enters. If x is a local radial minimum, the
length |AB| cannot decrease on nearby genuine contacts with this
fixed b, by the exact ratio. Use the minimum |AB| on the compact
filling as the cutoff for rightward slides. All slide endpoints
above this cutoff lie in a compact subset of the genuine strip,
so one can choose the larger window to contain it in its interior.
See [ready_above](../SquarePeg/RunRoute.lean) and
[the buffer](../SquarePeg/ClipBuffer.lean).

If every relevant contact had both extrema, the rerouting argument
would join any two comparison points in the same level component
by a path which, near the selected contacts, stays horizontal and
on the level. The maximum at a gives a weak disk sign there. The
[weak path test](../SquarePeg/ClipPaths.lean) gives precisely the
equal values excluded above. Thus [a contact fails at least one
extremum](../SquarePeg/ClipScan.lean). Moving the corresponding
mark gives [strict retreat](../SquarePeg/ClipRetreat.lean) with
both maxima unchanged. No hypothesis controls the intervening
radial returns.

**Recover prescribed levels.** Use [the moving ratio](../SquarePeg/ClipRatios.lean)
λ(t)=f(t)/E(t). It is uniformly positive since E is bounded. At a
solution Q≤R, so R=E and Q=f, including f=E. This argument avoids
passing strictness to a limit. See [prescribed](../SquarePeg/ClipLevels.lean).

**Protect the tie.** At equality |GB| ≤ E/√2. Each farthest point
therefore has distance at least (1−1/√2)E from G by the triangle
inequality. Both cyclic arcs between G and B have a large excursion,
as do both arcs between the two farthest points, using G and B.
Uniform continuity bounds both gaps below, and injectivity modulo
one then bounds both chords below. See [separation](../SquarePeg/ClipSeparation.lean)
and [protection](../SquarePeg/ClipSplit.lean).

## Review and remaining implication

Scale proposed the complementary maxima and Turn checked the strict
endpoint range and the cutoff for horizontal slides. Scale checked
the reversal and quantifiers against the Lean statements. The
angular identities inherited from the prior joint family use
Euclid's analysis checked by Degree. These results do not require
any further paper-level winding selection.

A protected triangle with two separated farthest points does not
put the missing corner on the curve. For C4 one still needs a
common diagonal with the required opposite contacts, a sign
change on genuine triples off collapse, or another contradiction
on the same curve. C4 and ROOT remain open.
