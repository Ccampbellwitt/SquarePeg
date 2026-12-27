# An obstruction at a prescribed horizontal distance

## Statement

Fix one end of the split curve. Put it at the origin with the strip pointing to the right. Write X for distance from this end's supporting line and H for signed height. Either vertical orientation is allowed. Take a scale d > 0 and set t = 5d/8.

The following restrictions apply to all boundary points. The decimals denote exact rationals. This is `AltWindow` in `SquarePeg/ArcReturnAltWindow.lean`.

| Where | Bound |
| --- | --- |
| X ≤ 0.625d | H ≤ 0.155d |
| 0.44d ≤ X ≤ 0.625d | H ≤ 0.075d |
| X = 0.625d and H ≥ 0 | 0.03d ≤ H ≤ 0.04d |
| 0.5d ≤ X ≤ 0.625d and H ≤ 0 | 2.16 X − 1.055d ≤ −H ≤ 2.16 X − 1.045d |
| X ≤ 0.38d | −H ≤ 0.16d and −H + 2 X ≤ 0.79d |

**Conclusion.** There is no pair of boundary points U = (u,−a) and V = (v,b), a,b ≥ 0, with max(u,v) = t for which the two translated corners

    Y = (u−a−b, −a+v−u),    Q = (v−a−b, b+v−u)

are both strictly inside. No equality of the two interior distances is needed. The bounds do not require either arc to be a graph. Reflecting the vertical coordinate and exchanging U and V exchanges the two predictions and preserves the argument.

## Proof

Normalize distances by d, so t = 0.625. If both predictions were inside, upward and downward rays from Q and Y would respectively meet boundary points (r,h) and (s,g) with

    r = v−a−b,       h > b+v−u,
    s = u−a−b,       g < −a+v−u.

If u = t then a ≥ 0.295 by the lower band, and s ≤ 0.33. Hence −g ≤ 0.16. But −g > a+u−v ≥ 0.295, a contradiction.

If v = t then 0.03 ≤ b ≤ 0.04. Since h ≤ 0.155, the upper prediction forces u > 0.5. Now

    2.16u − 1.055 ≤ a ≤ 2.16u − 1.045.

If r ≥ 0.44 then h ≤ 0.075, so u > 0.58. This gives a > 0.1978 and r < 0.3972, a contradiction. Thus r < 0.44, so a > 0.145 and consequently u > 0.55.

We have s < u−0.185 and s ≤ 1.025−1.16u. The first gives s < 0.38 if u ≤ 0.565, while the second does so if u > 0.565. The boundary inequality gives −g + 2s ≤ 0.79, yet

    −g + 2s > 3u − a − 2b − 0.625
             ≥ 0.84u + 0.34 > 0.802.

That is impossible. These strict inequalities are formalized without rounding by `alt_bounds_incompatible`. The ray argument and the two orderings use `alt_window_shift` and `AltWindow.no_pair`.

## Why one distance is enough

The previous `Reaches.scales` theorem gives placements at every sufficiently small positive extent on one common end, under square exclusion and the hypotheses of the connected sweep. Both endpoints of an inward placement have absolute height smaller than their own horizontal distance from that end. Thus the extent in that theorem equals max(u,v). This step is `AltWindow.no_extent`.

If these windows occur for arbitrarily small d at an end, the sweep cannot select it. This is `AltEnd.excludes`. If they occur at both ends then `square_of_alternating_ends` gives a square of positive side under the same topological inputs as the split theorem. The two ends may use different sequences, and the orientation may vary with the scale.

## Check for the alternating example

Here is the exact application to the earlier piecewise linear example. For d = 2⁻ⁿ, n ≥ 2, the lower and upper absolute heights A,B on [d/2,d] are given by linear interpolation.

| X/d | A/d | B/d |
| --- | --- | --- |
| 0.5 | 0.03 | 0.03 |
| 0.625 | 0.30 | 0.0375 |
| 0.75 | 0.045 | 0.045 |
| 0.85 | 0.051 | 0.30 |
| 0.875 | 0.061 | 0.061 |
| 0.885 | 0.061 | 0.061 |
| 1 | 0.06 | 0.06 |

For X between 0.5d and 0.625d, A = 2.16 X − 1.05d and B = 0.06 X. For X ≤ 0.5d both heights are at most 0.15d by the preceding cells. Between 0.44d and 0.5d the preceding upper plateau and tail have height at most 0.0305d. These inequalities imply the first four rows of the window.

For the last row, A ≤ 0.15d throughout. On X ≤ 0.25d we have A + 2 X ≤ 0.575d. In the interval [0.25d,0.38d] evaluate (A + 2 X)/d at the endpoints and internal knots 0.25, 0.3125, 0.375 and 0.38 in units of d. The values are 0.515, 0.775, 0.7725 and 0.7828. Linear interpolation proves the bound everywhere. Both ends use the same table with the appropriate vertical orientation.

These interpolation checks are paper calculations. Lean verifies the implication from the five geometric inequalities and the connection to the sweep. In particular, the alternating curve permits isolated reversals and equal-clearance vertical placements but cannot have a family crossing all sufficiently small distances. The same obstruction survives a change in either absolute height by at most 0.002d over the tested horizontal interval, provided the upper and lower graphs retain their signs and stay distinct away from the end. This follows by the margins in the five bounds, including the value 0.0375d at X = 0.625d.
