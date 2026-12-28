# How actual interior membership detects the slit annulus

## What this example separates

Let Γ be the boundary of the region

    Ω = {z : 0.99 < |z| < 1,  1° < arg z < 359°},

using angles in [0°,360°). The two circular arcs and two radial segments form a Jordan curve. The square with unit-circle vertices at 45°, 135°, 225° and 315° is evident. The point here is to test two methods of proving existence. Every center in Ω permits the four boundary radii required by the earlier four-ray test. In contrast, the single center O = (−0.995,0) permits no boundary chord through it whose two predicted corners are both in Ω. An argument that keeps track of the actual interior can therefore settle this example even though the boundary radii alone do not.

## A sufficient condition with some freedom on the far side

Use complex coordinates with the outer disk centered at the origin. All decimal constants below are exact. Take an interior point O of a Jordan curve Γ. The following hypotheses suffice.

* The norm of O is 0.995 and Γ lies in the closed unit disk.
* A point of Γ at distance at most 1.5 from O has norm either 0.99 or 1.
* Every interior point P satisfies 0.99 < |P| < 1 and |O+P| ≥ 0.0163.

**Conclusion.** There is no boundary chord U,V containing O strictly between its endpoints for which both Y = U+i(V−U) and Q = V+i(V−U) lie strictly inside. Consequently Γ inscribes a square of positive side, by the through-chord theorem.

The slit annulus satisfies these hypotheses. Its radial sides have horizontal coordinate at least 0.99 cos(1°), so all their points are more than 1.5 from O. The distance from −O to the complement of the open wedge of angles within 1° of the positive real axis equals 0.995 sin(1°) > 0.017. One can check the strict inequality using sin x ≥ x−x³/6 for x = π/180 and 3.14 < π < 3.15.

## Proof of the obstruction

Suppose the predicted points are both inside. Rotate about the origin to write

    U = (x,−m),    V = (x+d,−m),    O = (x+s,−m),    0 < s < d.
    Y = (x,d−m),   Q = (x+d,d−m).

All four vertices lie in the closed unit disk, so the diagonal of length √2 d is at most 2. Thus d ≤ √2 < 1.5, and the two boundary endpoints must each be on one of the two prescribed circles.

If both were on the inner circle, their chord would be contained in the closed disk of radius 0.99, missing O. If they were on different circles, then

    |Y|² − |Q|² = |U|² − |V|²

would have absolute value 1−0.99², impossible for two points strictly between the circles. Hence both are on the outer circle, and x = −d/2.

Let δ = min(s,d−s) be the distance from O to the nearer endpoint. Then

    d²/4 + m² = 1,         (δ−d/2)² + m² = 0.995²,
    0.99² < d²/4 + (d−m)² < 1.

Subtracting gives

    δ(d−δ) = 0.009975,       0 < d(2m−d) < 0.0199.

The first identity implies d > 0.19 since δ(d−δ) ≤ d²/4. The second gives 2m > d, so 2m > √2 > 1.41 by d²+(2m)² = 4. If d were in [0.19,1.38], the concave quadratic d(1.41−d) would be at least the smaller of its two endpoint values, which is 0.0414. This contradicts the upper bound on d(2m−d). We conclude that d > 1.38 and 0 < 2m−d < 0.0145.

Since d−δ ≥ d/2 > 0.69, the identity for δ first gives δ < 0.015. Now d−δ > 1.365 gives δ < 0.0074. Let P be the corner obtained by translating the endpoint farther from O. Its displacement from −O has horizontal component ±δ and vertical component d−2m. Consequently

    |O+P|² < 0.0074² + 0.0145² = 0.00026501 < 0.0163².

This contradicts the interior distance bound, completing the proof.

## Why the four-ray inequalities still hold for every center

Here is a self-contained check of the comparison from the earlier Chord Families note. At an arbitrary interior point A, use the direction toward the origin as local angle zero. Take the four directions −67.5°, −22.5°, 22.5°, 67.5° and add a common offset of either −5° or +5°.

For either choice the two outer rays meet Γ within 0.05 of A. After 0.05 units, the squared norm along either ray is less than

    1 − 2(0.99)(0.05)(1/4) + 0.05² = 0.97775 < 0.99²,

since cos(72.5°) > 1/4. The two middle rays meet the unit circle at distances greater than 0.99 cos(27.5°) > 0.8. Of the four candidate middle hits from both offsets, any two subtend an angle of at least 10° at A. Their distance is at least 2(0.8) sin(5°) > 0.13, by the cosine rule. The missing arc of the unit circle has diameter less than 0.035. At most one candidate is lost, leaving one common offset with both middle hits on Γ. Those two distances exceed either weighted sum of the outer distances with coefficients 1 and √2.

This works at every A, including O. The distant hits can lie beyond an exterior gap. Their mere existence does not put a predicted corner inside. The through-chord comparison with the size of a square in the convex hull also fails at each A, since the radial chord through A has length 0.01 while the convex hull contains the square of side √2 identified above.

## Formal scope

SquarePeg/ArcReturnSlit.lean imports SquarePeg/ArcReturnThrough.lean. The declarations slit_antipode and slit_coordinates prove the numerical bound and the full coordinate contradiction. SlitBounds.no_pair rotates an arbitrary through-chord into this frame, verifies its coordinates and applies the obstruction. The theorem square_of_slit uses through_inward with the same explicit winding inputs as the preceding results. The identification of the example's Jordan interior, the elementary trigonometric estimates and the comparison for every center are paper calculations. No claim of priority is made.
