# Reflected chords and radial returns at a common right vertex

## What one ordered pair of triangles forces

**Lean implication from the [calibrated passage](2026-12-20-c4-encounter.md).**
Take its ends, barrier, second family, parameter hypotheses and
pointwise lifts. There are two genuine right isosceles triangles on
the same curve, with the same positive leg length and in the order

    D=0,   B=1,   R,   C=i,   S=iR,    |R|=1.

Use the first triangle's direct similarity frame throughout. Put
P=1+i, P′=PR. These missing corners are off the curve. Each open
arc between R and C meets the open straight segment PP′. Write
V for R→C and U for C→R. Put M(Z)=(Z−P)/(Z−P′). With the calibrated
lift of its argument in turns, subtract the value at C. The value
at R is a **nonzero integer** n. Use this one configuration for
all the following conclusions.

* There are 2|n|−1 disjoint pairs X on open V and Y on open U
  exchanged by reflection in the perpendicular bisector of RC.
  Their endpoints avoid all five data vertices.
* There are another 2|n|−1 disjoint pairs on the same open arcs
  exchanged by ordinary inversion in the circle Σ through R,C,P,P′.
  A pair from one collection cannot be a pair of the other.
  One endpoint may be shared. Inversion endpoints on U may be
  among D,B,S.
* On **each** arc, starting at C toward R, take 2|n|−1
  strictly ordered actual marks on Σ. Those at odd positions have
  radius strictly greater than √2 about D. Those at even
  positions have radius strictly less than √2. The arc can
  have arbitrarily many other visits. These chosen marks are
  fixed points of inversion and are distinct from its paired
  endpoints.

The triangle pair can be taken on fixed lifted sheets l. The
[fixed count](../SquarePeg/MirrorCount.lean) is l₁+l₂+1. Indeed
the two readings have floors l₁,l₂ and
fractional parts strictly between 0 and 1. Their sum is
integral by reflection. Their common strict sign excludes
zero. The [alternative](../SquarePeg/MirrorJoint.lean) retains
all these tests at arbitrarily small equal leg lengths, or gives
a compact connected family of genuine triangle pairs crossing
ratio one on the same sheets. All the tests hold at every unit
member there. This does not select a connected family of such
unit members.

## Why the pairing survives arbitrary returns

The full degree calculation is in the [paper argument](2026-12-20-c4-mirror.md).
Here is the shorter proof used for existence in Lean. Keep the
two lifted coordinates

    x = arg M in turns, from 0 at C,      y = log |M|.

The [lifted loop](../SquarePeg/MirrorReading.lean) misses all its
nonzero horizontal integer translates. Indeed equal coordinates
up to an integer give the same physical point by Möbius injectivity.
Then the traversal parameters are equal or the two ends of
one period, with **equal real** angles. At C and R the lifted
positions are A=(0,h) and E=(n,−h). Reflection T(Z)=iR conj Z
exchanges P,P′ and R,C. It preserves the argument modulo one
and negates the height. Equality h=0 would identify R and C.

The loop has [winding zero](../SquarePeg/MirrorDeck.lean) about
every point on any nonzero integer translate. The winding of the original
loop about an observer on the translate is constant by
connectedness. Move to the translated extreme in the direction
of the shift. The entire original loop lies to one side of the
observer, so the total change in argument is zero. This uses
only boundary data.

Test the difference between the lift of U and the image of the
lift of V under either map

    (x,y) ↦ (x+j,−y)      for −|n|<j<|n|,
    (x,y) ↦ (k−x,y)       for k=n+j.

The image endpoints and inverse image endpoints are nonzero
integer translates of A or E. This excludes boundary roots.
Without a root the [four boundary increments](../SquarePeg/MirrorAxes.lean)
sum to zero by lifting on the rectangle. Replace the increments
along V by negatives of those along U using the preceding
winding test. In the second test the resulting equality of
two increments is impossible by the opposite signs of the real
parts of two products of endpoint vectors. In the first, the auxiliary
square test on U against its translates gives a cancellation
of two increments along a route homotopic to the diagonal.
The remaining equality is impossible for the same product
reason. See [vertical](../SquarePeg/MirrorSheets.lean),
[horizontal](../SquarePeg/MirrorGlide.lean) and the
[sign test](../SquarePeg/MirrorRatio.lean).

The [first](../SquarePeg/MirrorPair.lean) and [second](../SquarePeg/MirrorInverse.lean)
tests return actual positions on opposite open arcs. In the first
the difference x(Y)−x(X) is j. In the second their sum is k.
Each point fixes its partner, and a pair fixes its label. This
proves [disjointness within each collection](../SquarePeg/MirrorCollections.lean).
If both tests gave the very same pair its heights would be equal
and its arguments congruent, impossible by distinctness.
The [freshness test](../SquarePeg/MirrorFresh.lean) uses the
strict position of V between B and S and the permutation by T
of the other vertices.

For the second test, M(Y)/M(C) is the conjugate of M(X)/M(C).
In the physical plane the [center](../SquarePeg/MirrorCenter.lean)
and [inversion identity](../SquarePeg/MirrorPhysical.lean) are

    O = (1/2, Re R / (2(1−Im R))),
    (Y−O) conj(X−O) = |C−O|² > 0.

The denominator is nonzero by R≠C and unit modulus. Comparing
the products after clearing the Möbius denominators proves the
identity using only the common power of C,P,P′ about O.
Thus X,Y are on one ray from O and cannot both be fixed.

## A separate test on that same circle

The [power identity](../SquarePeg/MirrorPower.lean) reads

    W(Z) = (Z−P) conj(Z−P′),
    Re((1−R) W(Z)) = (1−Re R)(|Z|²−2).

The coefficient 1−Re R is strictly positive
by |R|=1 and R≠1. At x(Z)=±k/2 the point is fixed under
conjugation of M/M(C), hence lies on Σ. Also W(Z) is a
real multiple of W(C) with sign (−1)^k. Consequently

    |Z|² = 2 − (−1)^k |W(Z)|/|W(C)|.

Use the [ordered selections](../SquarePeg/MirrorCut.lean) at
k/(2|n|) of the total turn, k=1,…,2|n|−1. They follow by
taking first crossings, and need no continuity of the selected
times. The [alternation](../SquarePeg/MirrorAlternating.lean)
gives at least |n| separate excursions beyond radius √2 on
each arc. In particular both arcs have at least 2|n|
distinct contacts each on the circle of radius √2 by the
intermediate value theorem, including the transitions from
and to the unit endpoints. This last count is a paper consequence.

For a fixed curve and a positive leg floor, square exclusion
gives a common positive distance from each missing point to
the curve by compactness of the actual triples. In these
normalized coordinates divide that floor on distance by the
curve diameter to get a lower bound δ>0. As |W(C)|≤1+√2,
the alternating squared radii differ from 2 by at least
δ²/(1+√2). No such uniform bound is available here at
collapsing scales.

## Scope and review

Euclid supplied the two lifted tests and the moving alternatives.
Connector independently checked the proof and Euclid responded.
The lead replaced the disk argument for the static tests by
the extremum proof, checked with Connector, and derived the
power and alternation tests. The lead also checked the two
pair equations and all 78 distinct sums in the
[finite incidence example](2026-12-20-c4-mirror.md#6-limitation-of-the-finite-incidence-data).
All seven roles participated. Degree investigated continuation
away from equal heights, Cusp the circle through D and the
two probes, Scale common tips and Turn the obstruction to
finding a third quarter pair at D.

Lean proves the static existence and order implications. The
odd degrees, their continuation, the moving alternatives and
the production of the calibrated inputs on a square-free curve
remain paper arguments. The finite example tests only the
specified incidences. The two collections do not force a
common midpoint of equal perpendicular chords by these tests. In particular,
a pair exchanged by inversion cannot supply an opposite side
parallel to RC and centered on the axis of T. Its line would
meet the axis at O with the points on opposite rays.
The next question is whether motion of the reflection axis
forces a length match and the required distance between the
midpoints on a single genuine family. C4 and ROOT remain open.
