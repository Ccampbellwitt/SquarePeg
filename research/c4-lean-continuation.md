# From Jordan charts to a square theorem with rough tips

**Scope.** These are Lean results on a fixed curve. The final theorem
needs a local geometric hypothesis. The implication for arbitrary
Jordan curves, called ROOT in the [roadmap](../docs/proof-roadmap.md),
remains open. All angles below are measured in turns except where
radians are indicated.

The [continuation on nested families](c4-nested-sweeps.md) gives
further square theorems for two graph arms, allowing repeated heights
under bounds on the ratios of height to outward abscissa.

## 1. What is proved

Let Γ be a continuous injection of the unit circle into the complex
plane and let γ(t) = Γ(exp(2πit)). At each parameter t allow either
of the following conditions.

1. Some nonzero linear projection is weakly increasing on a
   neighborhood of t. The projection can vary from point to point.
2. On a neighborhood of t each **closed** arm ending at t has a
   strictly increasing projection of its own, in traversal order.
   Choose separate orthogonal coordinates, with common scale, in
   which the incoming arm lies strictly above the tip and the
   outgoing arm strictly below it. If two vertical chords joining
   those open arms have identical upper and lower ordinates, the
   horizontal distance between them is at most their length.

Then Γ contains a square of positive side length.
[The theorem for circle embeddings](../SquarePeg/RoughTipSquare.lean)
is `RoughTipSquare.square_circle`. Its conclusion
`Exchange.HasCenteredSquare` exhibits a center and a nonzero vector
with both pairs of opposite quarter-rotated endpoints on the curve.
The [projection-only theorem](../SquarePeg/LocalProjectionSquare.lean)
has a shorter proof. Neither statement assumes finite length, a
regular tangent, a global projection, or a prior chart.

For a particularly simple instance of condition 2, write the two
arms as graphs f and g in a common outward coordinate x, with
f(0) = g(0) = 0 and f(x) > 0 > g(x) for x > 0. Any statistic of the
two heights that determines x suffices, for example strictly
increasing f−g or strictly monotone f+g. See
[`graphs_of_injective_statistic`](../SquarePeg/RecordTip.lean).
Nondecreasing width with a long flat interval need not pass this test.

**Example on paper.** Take f(x) = x²(2 + sin(1/x³)) and
g(x) = x²(−2 + sin(1/x³)), closed by a vertical segment at x = 1.
Both arms are disjoint graphs for x > 0 and their width is 4x².
The two corners at the segment have nonopposite one-sided traversal
tangents, hence local increasing projections. At the tip no projection
ax+by can be weakly increasing through both arms. For a ≠ 0 the
projected differences from the tip have the same strict sign on
both arms sufficiently near zero. For a = 0 and b ≠ 0 the derivative
of the height takes both signs arbitrarily close to zero. This
distinguishes the two hypotheses.

## 2. Getting the charts without a smooth approximation

For a continuous one-periodic γ, injective over every interval of
length less than one, [two anchors](../SquarePeg/AnchorTransport.lean)
transport reference arguments along parameter intervals. The
overlap calculation includes the shift of the argument on a full
period, as in the corrected
[construction](c4-two-anchors-and-crosscuts.md). This permits two
uses of the obstruction to extending a nonzero degree phase over
the plane in [RhoAlphaConstruction](../SquarePeg/RhoAlphaConstruction.lean).

* A nonzero integer dividing every off-curve winding must be ±1.
  Otherwise the transported roots of the relative bearings would
  give the forbidden extension. In particular the windings cannot
  all vanish.
* If two distinct nonzero windings m,n occurred, paste phases of
  degree mn on complementary winding regions. They agree on the
  curve. This also gives a forbidden extension. Thus there is just
  one nonzero winding and it is a sign.

[WindingClassification](../SquarePeg/WindingClassification.lean),
[AnchorGeometry](../SquarePeg/AnchorGeometry.lean) and
[AnchoredChart](../SquarePeg/AnchoredChart.lean) give both lifts
from any winding-one point. [JordanChart](../SquarePeg/JordanChart.lean)
identifies the sign with the real chord degree. Reversal supplies
the positive orientation on exactly the original range.
[WindingSeparation](../SquarePeg/WindingSeparation.lean) and
`JordanChart.separation` give two disjoint connected open sets
partitioning the complement, one bounded and one unbounded, each
having the curve for its whole frontier. This proof does not require
a parametrization of the complementary disks.

[SplitLobeAnchors](../SquarePeg/SplitLobeAnchors.lean) applies this
to the actual split-lobe polygon, with its original signed distance
and both predictions inside. The previous triangulation certificate
still holds independently. Extra contacts and the missing joining
family still prevent this example from supplying the parent
hypotheses.

## 3. Prescribing two diagonal means

Write the vertices in traversal order A,B,D,C, with parameters
a < b < d < c < a+1, and write F = B+C−A−D. A root of F has a
common diagonal midpoint. Fix s and 0 < β < 1 and set

    (a+d)/2 = s,           (b+c)/2 = s + β/2,
    b−a = βx,              d−b = (1−β)y,
    c−d = β(1−x),          a+1−c = (1−β)(1−y).

On the boundary of the closed unit (x,y) square, F runs around
the nonvanishing β-chord loop once with a sign. For the positively
oriented chart its circulation is −1 turn. The elementary winding
argument in [DiagonalMeans](../SquarePeg/DiagonalMeans.lean)
gives a root in the open box, for **every** prescribed pair of
means, in either orientation. This means four distinct vertices.
Collinearity is possible. [BoxWinding](../SquarePeg/BoxWinding.lean)
gives a compact connected set over a continuous path of means.

At β = 1/2, the shift s ↦ s+1/4 and (x,y) ↦ (y,1−x)
rotate the four vertices cyclically and negate F. The finite grid
argument in [MaskedFlux](../SquarePeg/MaskedFlux.lean) rules out a
nonvanishing alternating real test on this balanced root set.
Clopen separation then gives one compact connected set of roots
stable under cyclic rotation. All six distances have a common
positive floor by compactness. See [BalancedContinuum](../SquarePeg/BalancedContinuum.lean)
and [BalancedCoverage](../SquarePeg/BalancedCoverage.lean).
A zero of each of two real tests on this set need not be a joint
zero.

## 4. Continuing the obstruction away from balance

Here we need a conclusion even when the roots cannot be traced
along paths. Use a second complex function U, continuous and nonzero
on F = 0. To each small oriented cube assign the sum over its three
initial edges of the angular step of U times the winding of F on
the corresponding opposite face, with alternating signs. See
[TurnIndex](../SquarePeg/TurnIndex.lean) for the exact formula,
including the convention for zero values off the root set.

On a sufficiently fine grid in a homotopy, each small four-dimensional
cell either has vanishing face flux for F, or admits a single local
real argument for U. In the latter case the steps are exact
differences and the signed boundary sum cancels. Compactness makes
the mesh uniform. Internal walls cancel on summation, and F never
vanishes on the outer box walls. [TurnStokes](../SquarePeg/TurnStokes.lean)
proves the resulting homotopy identity.

At balance use a rotating frame in the box and multiply F by a
half-turn phase over one quarter, so the modified defect is
periodic and U changes sign. Initial flux −1 makes the index a
half-integer by [TurnParity](../SquarePeg/TurnParity.lean).
Four quarters therefore have index 2 modulo 4 for every sufficiently
fine mesh. [TurnCycle](../SquarePeg/TurnCycle.lean) and
[GapCycle](../SquarePeg/GapCycle.lean) continue this to any β in a
closed band [ℓ,1−ℓ] inside (0,1), alternating β with 1−β in
successive quarters. The test must be nonzero on the roots throughout
the band. We do not infer the existence of an embedded root loop or
assign an index to an arbitrary single component.

Here is the useful consequence. For any continuous spacing path
b(t) and any continuous unit direction w(t,q) on the ambient space of
times and quadruples, follow roots satisfying U(q) = |U(q)|w(t,q).
There is a **compact connected crossing** over the whole path. If
there were none, [CrossingMask](../SquarePeg/CrossingMask.lean)
would supply a continuous separator f, zero and one at the two ends
and binary on the desired ray locus. The blend

    (1−f) U − f w

cannot vanish at a root. At the far end it is −w, which contracts
through nonzero tests by shrinking the ambient quadruple to zero.
A constant test has index zero. This contradicts the index above.
[GapContinuation](../SquarePeg/GapContinuation.lean) proves this
argument, using [GapSlice](../SquarePeg/GapSlice.lean) to extend
alternating tests from the compact root band. For a direction
depending on spacing, [GlobalDirections](../SquarePeg/GlobalDirections.lean)
also gives one connected family across the open interval of spacings.

## 5. Which rotations and which angles

For an ordered quadruple let α₀,…,α₃ be the four real turns from one
directed side to the next using the chart. They sum to one. At a
root the pair

    (m,n) = (α₀+α₁−1/2, α₁+α₂−1/2)

is integral and cyclic relabeling sends it to (n,−m). The real code

    (m²−n²)(1+|mn|)+mn

changes sign and vanishes on this lattice precisely at (0,0).
[TurnLabels](../SquarePeg/TurnLabels.lean) and
[TurnFilter](../SquarePeg/TurnFilter.lean) prove these properties.
A continuous cutoff equals one on the zero pair and zero on all
other root labels. On the latter, replace the test by the code times
i w(0,0), shrinking both arguments of the target by the same cutoff.
Thus the target ray cannot occur there. [BandLocalization](../SquarePeg/BandLocalization.lean)
forces the crossing on the zero pair itself.

For angle selection the alternating complex test is

    Z = (|BD| |CA| − |AB| |DC|) + i ((α₀+α₂)/2 − 1/4).

A complex product identity in [MeanCorner](../SquarePeg/MeanCorner.lean)
excludes both poles ±i/4 on **all** ordered quadruples. Equality
at a pole would make a diagonal zero. At a root, Z = 0 gives a
square. On compact ordered sets the argument of Z minus either
pole has a continuous real lift. Slide B back toward A in parameter order. Before collision the poles are still avoided.
At collision the real part is strictly positive, so a uniform stop
just before collision supplies a single argument branch. Transport it
back and extend the resulting real function from the compact set.
See [OrderedDeformation](../SquarePeg/OrderedDeformation.lean),
[EndArgument](../SquarePeg/EndArgument.lean) and
[CornerShape](../SquarePeg/CornerShape.lean).

Assume the curve contains no square. Aim the moving field from Z
toward a pole. At a hit Z lies strictly between zero and that pole.
The zero labels make the opposite turns equal, giving a strict rhombus
with its turns in (0,1/2). The two poles give opposite signs of
|AD|²−|BC|². The direction −1 gives a rectangle with four actual
quarter turns and |AB| > |BD|. These are the crossings in
[PrincipalRays](../SquarePeg/PrincipalRays.lean).

## 6. The same physical length, on one connected set

The first side tends uniformly to zero as β tends to zero. It has
a positive floor at balance. Fix a smaller positive side r. The
target direction can itself depend on the tuple by a continuous
choice of interpolation time between the two lifted fields through
−1. [LevelCrossing](../SquarePeg/LevelCrossing.lean) shows that
the exact level |AB| = r has a compact connected crossing in this
interpolation parameter. Its proof uses separation on the level
and the intermediate value theorem in a thin neighborhood. This
avoids any continuous selection of configurations.

[`PrincipalSweep.square_or_three`](../SquarePeg/PrincipalSweep.lean)
gives **one** compact connected set at each such r with both
strict rhombi and the long-first rectangle. All members have zero
labels and common diagonal midpoint. Intermediate members may be
general parallelograms, even collinear. We have no connectedness
conclusion for the subspace of rhombi alone within this set.
[SideContinuum](../SquarePeg/SideContinuum.lean) gives an analogous
full circle of directions for a different shape test.

## 7. Excluding collapse on the curve in §1

Use just the long-first rectangle crossing. When β is small,
the shorter side is also small. Uniform separation of curve
parameters away from the diagonal shows that d−b must be near
zero or near one. Its continuous lift keeps a connected crossing
on one side of 1/2. In the latter case rotate the labels twice.
[ShortRectangleFamily](../SquarePeg/ShortRectangleFamily.lean)
therefore gives the following quantified consequence of square
exclusion.

> For each η > 0 there is δ > 0 such that for every ε > 0 a compact
> connected family of ordered long-first rectangles exists, each
> on a parameter arc of length less than η. One member has first
> side at least δ and another has first side less than ε.

On a weakly projected neighborhood both long edges must project
to points, by the midpoint equation and monotonicity. Continuity
fills the corresponding straight segments. Trimming both to the
length of the short edge gives a square, as proved in
[FlatRectangle](../SquarePeg/FlatRectangle.lean).

At a tip every rectangle in the patch strictly straddles the tip
because strict projection excludes a parallelogram in either closed
arm. Use the height of A minus the height of B as a continuous test.
By the midpoint identity this is also the height of C minus that
of D. It cannot be zero. Otherwise horizontal long sides and
vertical short sides would violate condition 2. First hits of height
levels measured out from the tip give arbitrarily near parameters
u < t < v. When a = u the test is positive, and when c = v it is
negative. This works even if three vertices are on one arm.
[RecordTip](../SquarePeg/RecordTip.lean) proves these facts.

In the closed half-size patch a weakly ordered limit rectangle
either remains strict, by square exclusion, or collapses completely
at t. [TipMargins](../SquarePeg/TipMargins.lean) gives uniform
margins at both size extremes. For a prescribed lower bound δ,
choose the records inside the margins of the large members. Then
choose ε so that members smaller than ε lie between the records.
Projection onto the first and last vertices and connectedness force
hits on both records. A nonzero continuous test cannot have opposite
signs there. This is [TipBarrier](../SquarePeg/TipBarrier.lean).

Finally take a finite cover by smaller patches before choosing η,
then δ, then the minimum of the finitely many ε bounds. A short
rectangle beginning in the middle interval of one patch is in
that patch and straddles its center. It cannot start at either
endpoint of that middle interval. Two closed arcs and connectedness
trap the entire chosen family there. [TipLocalization](../SquarePeg/TipLocalization.lean)
proves this step. [TipReversal](../SquarePeg/TipReversal.lean)
handles a reversed orientation. This contradicts the quantified
consequence above and proves §1.

## 8. Separate consequences for the C4 parent route

The following implications use the actual `UnitPair` hypotheses,
which are not assumed in §§1–7.

* [TwoArcWinding](../SquarePeg/TwoArcWinding.lean) bounds windings
  on genuinely simple two-arc loops. [EmbeddedPinch](../SquarePeg/EmbeddedPinch.lean)
  requires real closing contacts, the indicated arc order and a
  clear open chord. Dropping those hypotheses from an abstract
  winding predicate is unjustified.
* [PredictionCrossing](../SquarePeg/PredictionCrossing.lean),
  [ExteriorThreshold](../SquarePeg/ExteriorThreshold.lean) and
  [ExteriorBridge](../SquarePeg/ExteriorBridge.lean) force two
  contacts on the open prediction segment, on opposite parameter
  arcs at the same phase level. The intervening open segment is
  exterior. The complementary loops have common windings 1 and 0
  in some order.
* [DiskLabels](../SquarePeg/DiskLabels.lean) and
  [CutFamily](../SquarePeg/CutFamily.lean) give one shortest cut
  for each integer threshold in the gap. Their interiors are
  pairwise disjoint. Length is at most min(1, |R−i|). Each cut is
  hit in its interior by a genuine prediction from the same family.
* [CutLens](../SquarePeg/CutLens.lean), [CutFlatness](../SquarePeg/CutFlatness.lean)
  and [CutAngles](../SquarePeg/CutAngles.lean) yield the endpoint
  tests. Under square exclusion and approach to an endpoint, an
  eventual strip of relative half-width ε requires
  ε ≥ δ/(4(1+δ)) for cut length δ and ε ≥ 1/6 off the unit rim.
  A tangent suffices to exclude this approach, as does a cover
  by two cones of aperture 45° off the rim. The
  [application](../SquarePeg/CutApplication.lean) needs actual
  endpoint closure. Meeting a cut once gives no such conclusion.

## 9. One point for all shrinking scales

This consequence needs **no** local hypotheses. Assume a Jordan
curve has no square. There is a parametrization of the same curve
and a single parameter t with the following property. In every
interval (t−r,t+r), r > 0, there is δ > 0 such that for each ε > 0
one compact connected family of long-first rectangles lies entirely
on arcs inside the interval. It contains a member with first side
at least δ and another below ε. All four signed turns are 1/4.
In particular every first side in (0,δ] occurs in that interval.

The new input is a one-sided angle bound. At a boundary point X
of an open interior disk with center P, and for a different curve
point Y, the sight line from Y to a point on XP makes an acute angle
with the sight line from Y to P. This follows from the nearest-point
inequality |Y−P| ≥ |X−P|, including at X by distinctness. The
interior lift ψ along the radius keeps the real change strictly
between −1/4 and 1/4. At X use agreement with χ. The function
s ↦ s+ψ(γ(s),P) is continuous even across the contact. Comparing
the two changes for incoming and outgoing neighbors subtracts a
half turn by the gap identity. Consequently every sufficiently short
pair of consecutive chords at X has signed turn **below** any
prescribed positive number. This is a one-sided bound on the lift.
See [InteriorTurn](../SquarePeg/InteriorTurn.lean).

[InteriorContacts](../SquarePeg/InteriorContacts.lean) finds these
contacts in every open parameter interval by moving inside and
minimizing distance to the curve. Around each point take a smaller
interval bounded by two such contacts. For sufficiently short
rectangles with the stated turns, the B projection avoids both
endpoints, so a connected family meeting the interval stays there.
The other vertices stay in the original neighborhood by shortness.

If each point had some neighborhood failing the asserted property,
select a finite subcover by the smaller intervals. Choose a uniform
span cutoff, use [the family with all four turns](../SquarePeg/ShortRectangleFamily.lean)
to get δ, and minimize the finitely many forbidden small sizes
at that δ. The resulting family must lie inside one of those
neighborhoods, a contradiction. See
[`RectangleLocation.square_or_stationary`](../SquarePeg/RectangleLocation.lean)
and `exact_sizes`.

The quantifier order matters. The threshold depends on r. The family
can depend on ε. No fixed vertex must equal γ(t), and the theorem
leaves concentration at a single rough point possible.
