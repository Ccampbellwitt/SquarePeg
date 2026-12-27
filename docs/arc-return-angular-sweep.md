# Connected chord families and angular sweep (December 27, 2026)

Status: geometric implications verified in Lean with two winding hypotheses; general conjecture open.

## What is established

Let O be an interior point, and r a positive lower bound on the distance from O to the boundary. Under square exclusion, assuming the two winding inputs, a compact connected family of strictly inward equal-distance corner placements realizes every turn from 180° through 270°. One of the two predicted corner images lies at distance at least √5 r from O, reaches distance at least (1+√2)r, and contains two points separated by at least r/√10. This implies a square if every such distant interior region has smaller diameter.

The common dilation argument forces two four-contact configurations under square exclusion, with dilation factors below and above 1. They share an essential family of bases, and the two distant radii have ratio strictly between 1/√2 and √2. The two actual contact witnesses can be disconnected in the space including dilation. No scale-1 solution follows merely by interpolation.

The slit-annulus example defeats the older boundary-ray and convex-hull tests at every interior center. Using actual interior membership and the numerical distance inequalities proves a separate sufficient obstruction.

## Proof files

- [Moving centers and angles](../SquarePeg/ArcReturnMoving.lean)
- [Polar identities](../SquarePeg/ArcReturnPolar.lean)
- [Motion and the diameter criterion](../SquarePeg/ArcReturnSpread.lean)
- [Simultaneous dilation](../SquarePeg/ArcReturnScaling.lean)
- [Slit geometry](../SquarePeg/ArcReturnSlit.lean)
- [Named theorem audit](../scripts/lean/ArcReturnChecks.lean)
- [Full research note collection](../research/2026-12-27-arc-return/README.md)

The supplement also preserves the preceding arc return, split-end, equal-distance and connected contact results. The degree argument on paper in [Proof.md](../research/2026-12-27-arc-return/Proof.md) strengthens the sweep to a single open component serving all centers, angles and positive ratios. [Visibility.md](../research/2026-12-27-arc-return/Visibility.md) gives the paper tangent-chord and short-return conditions. [Degree.md](../research/2026-12-27-arc-return/Degree.md) records a two-peak radial graph with nonzero winding and both scale tests at one origin and no exact hit on the two prescribed slices; the graph contains an explicit square at other angles. The motion criterion detects it at the same origin.

## Remaining goal

Exclude disjoint contact branches on one positive-scale family, or derive a contradiction from the forced motion and all-center constraints. The existing C4 protected midpoint route and its open global geometric obligation remain in force.
