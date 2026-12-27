# Inscribed squares from two parallel supports and a dividing chord

## 1. The theorem

Let Γ be a Jordan curve in the closed strip between two distinct parallel supporting lines. Let X and Z be contact points on opposite supporting lines such that XZ is perpendicular to them. Suppose the two closed arcs between the contacts lie on opposite closed sides of the line through XZ. Additional contacts with this line are allowed. By a direct similarity take X = (0,0) and Z = (1,0).

At either end write x for distance from its supporting line and a for absolute height above or below the dividing line. Thus for a point with original coordinates (u,y), x is u or 1−u and a is |y|. The open arcs exclude X and Z. We call their portions near an end the two arms. In the local conditions a box of radius r means x < r and a < r.

**Theorem.** The curve inscribes a positive-size square if, independently at each end, at least one of the following holds.

1. There are points of the open arcs arbitrarily close to the end with a ≥ x.
2. For one open arc and one r > 0 there are no two points P,W in the box of radius r on that arc satisfying

       x(W) + a(P) < x(P),      a(W) > a(P).                       (R)

3. At arbitrarily small positive distances t there is no pair on either open arc satisfying (R) with x(P) = t and a(W) < t.
4. For some r > 0 there is no vertical pair with the following property. Rotate the plane by 180° at the right end so the chosen end is at the left. Let U = (t,−a) be on the lower open arc and V = (t,b) on the upper open arc, with a,b ≥ 0 and 0 < t < r. Write D = a+b > 0. Then 0 < t−D and on the slice x = t−D there are points of Γ strictly above b and strictly below −a.

For item 4 it suffices to exclude such pairs with the two translates (t−D,−a), (t−D,b) both inside and at equal distance from Γ. In this analytic version a vertical pair already implies the two strict boundary inequalities by the vertical ray argument in section 5.

The boundary-only statement corresponds to `square_of_geometric_ends`. The analytic variant is `square_of_split_tests`. The five tests on the first page of the PDF are readily checked consequences, proved in section 6 below. Neither the theorem nor these tests require a right-angle supporting wedge.

## 2. Setting up the topological argument

Let γ be a continuous one-to-one parametrization of Γ by the complex unit circle, with γ(1) = X and γ(−1) = Z. Traverse the lower arc first, then the upper arc. This is the positive orientation. For completeness, if a point (s,0) of the open chord is off Γ, the displacement from that point traverses the closed lower half-plane from negative to positive real values, then the closed upper half-plane back. Each argument increment is π. The index is +1. If the entire open chord is covered, its intersections with the two arcs form a disjoint relatively closed partition, so one arc contains the whole chord. That arc equals the chord by injectivity. About the midpoint shifted slightly toward the other arc, the chord contributes an argument increment tending to π. The other arc stays a positive distance from the midpoint and contributes an increment tending to π by the same half-plane argument. The integer index is therefore +1 for small shifts. The Jordan winding theorem now fixes the sign throughout the interior. One can place the two marked parameters at 1 and −1 by an orientation-preserving reparametrization.

Let ρ be distance to Γ inside, zero on Γ, and negative distance outside. This function is continuous. We use two topological inputs explicitly.

* By the [Jordan winding theorem, Theorem 1](https://www.math.ntnu.no/emner/TMA4175/2011v/continuousLogs2.pdf), the change of argument around an interior point in this orientation is 2π, from any start. The cited notes state the standard theorem without proof. In Lean this input is `Positive γ ρ`. It implies the boundary meets every ray from an interior point by the intermediate value theorem for an argument lift. In particular interior points have horizontal coordinate strictly between 0 and 1.
* Assume for contradiction that Γ inscribes no positive-size square. For distinct points U,V on Γ put

      Y = U + i(V−U),    Q = V + i(V−U),    H = ρ(Y) + iρ(Q).

  Then H is nonzero. By [Cole Hugelmeyer, Inscribed Squares and Relation Avoiding Paths, Lemma 1](https://arxiv.org/pdf/2301.01340), the direction H/|H| has odd degree on the cylinder of ordered distinct pairs. Reversing the sign of both components relative to the paper amounts to a rotation. Projection to the first parameter is a homotopy equivalence, and the loop z ↦ (z,−z) is a section. The degree on this half-turn loop is nonzero, so it cannot have a continuous real argument. This is the Lean input `wrap` under square exclusion.

The two external inputs are hypotheses in the formal theorem. The argument below uses the [connected level theorem in the repository](https://github.com/Ccampbellwitt/SquarePeg/blob/892366500f6756f55698ac64aad3c16e60ddf1f0/SquarePeg/PhaseLocalization.lean), `RelativePhase.spanning_level`.

For 1/2 < r < 1 take U = γ(z) and V = γ(w) with w = z exp(2πih) and 1/2 ≤ h ≤ r. Apply the connected level theorem at direction (1+i)/√2. We obtain a compact connected family meeting both endpoint gaps on which

    ρ(Y) = ρ(Q) > 0.                                             (I)

No continuous selection through the gaps is assumed. Any fixed positive ratio instead of 1 works through the initial coverage argument.

## 3. A common limiting end and full local coverage

No pair in the family can have either endpoint at X or Z. Here are the four exclusions.

| Marked endpoint | Other endpoint lies on | Prediction outside the open strip |
| --- | --- | --- |
| U = X | upper arc | Y has horizontal coordinate ≤ 0 |
| U = Z | lower arc | Y has horizontal coordinate ≥ 1 |
| V = X | lower arc | Q has horizontal coordinate ≤ 0 |
| V = Z | upper arc | Q has horizontal coordinate ≥ 1 |

These placements of the other endpoint follow from the range of h. At h = 1/2 the parameters are antipodes, hence on opposite open semicircles. Connectedness fixes their assignment throughout the family.

Let r tend to 1. After passing to a subsequence, the assignments are fixed and chosen witnesses at both extreme gaps converge. The half-turn limiting parameters are distinct. The two signed distances in (I) remain positive there, since if they vanish together the limit is a nondegenerate square. In particular the half-turn parameters stay off the cuts.

At the largest gaps the parameters coalesce. They are on opposite semicircles, so their common limit is 1 or −1. If z lies in the upper parameter semicircle and w in the lower then

    det(z,w) = sin(2πh) ≤ 0

prevents both real parts being negative, so the limit is 1. The opposite assignment forces −1. This selects one common end for the rest of the proof.

Put C(z) = Re z at the left end or −Re z at the right end. This function tends to 1 at the selected end and is injective on each open semicircle. Write m for the limit of the first half-turn parameter. Both limiting half-turn coordinates are at most |C(m)| < 1. For any parameter off the cuts with C-coordinate greater than |C(m)|, in a sufficiently late family the appropriate endpoint coordinate crosses that value. The endpoint must equal the prescribed parameter. Thus every sufficiently near open-arc point on either arm is used in some pair. The family may depend on the point. The homeomorphism from the parameter circle to Γ identifies these parameter neighborhoods with geometric neighborhoods.

Rotate the physical plane by 180° if the selected end is Z, placing it at the origin with the strip to its right. Now

    U = (u,−a),     V = (v,b),       a,b ≥ 0,      D = a+b,
    Y = (u−D,−a+v−u),             Q = (v−D,b+v−u).

Strict containment of Y,Q gives u,v > D. This contradicts item 1 at the selected end. When either endpoint approaches this end its partner must follow. Indeed, if u tends to zero then D tends to zero and Y approaches the supporting line along any convergent subsequence of pairs. Its limiting signed distance is nonnegative and cannot be positive. By (I) both predictions are on Γ at the limit. If the two starting vertices have different limits this gives a square, a contradiction. The case v tending to zero uses Q. This compactness argument also works when the supporting line has other contacts.

## 4. Reversals and their quantifiers

Choose a small T > 0 and a highest point V on the upper arm in the closed box x ≤ T, |y| ≤ T. The maximum exists by compactness. If it is zero, choose any nonendpoint upper point in the box, which exists by continuity. Take a matching U by section 3.

For Q the horizontal coordinate is at most T and the height b+v−u is strictly less than v ≤ T. If this height were at least b, move Q slightly upward in the interior, keeping it below T, then go left to the boundary. This exceeds the height record in the box. Hence v < u. In other words a record point cannot be at least as far from the support line as its partner. The analogous lower record forces u < v by reversing vertical signs and interchanging roles.

Now Y is below U. A horizontal ray leftward from Y meets the lower arc at W with

    x(W) < u−a−b,    a(W) = a+u−v > a,    a(W) ≤ u.

As T tends to zero, U follows V to the end and W follows U. This is (R) on the lower arm arbitrarily close to the end. The argument with the lower record gives (R) on the upper arm, contradicting item 2.

There is a second assertion with a different order of quantifiers. Every sufficiently small t > 0 occurs as max(u,v) on one of the connected families. This follows from the strictly positive limiting value at the half-turn and the zero limit at the largest gap. The Lean proof uses the maximum of both box sizes, which agrees with max(u,v) because u,v > D.

Suppose v = t ≥ u. Then b ≤ b+t−u < t. Move Q slightly upward while keeping its height below t and then go left to the boundary. The resulting W lies on the upper arm and satisfies

    x(W) < t−a−b ≤ t−b,     b < a(W) < t.

Take P = V. When u = t ≥ v, move Y slightly downward instead and take P = U. Thus (R) holds at every sufficiently small t on some arm, contradicting item 3. The arm may vary with t. These results appear together in `Reaches.obstructed`.

## 5. Vertical alignment and simultaneous strict widening

The following argument deals with alternating roles. For an arbitrarily small prescribed r > 0, choose d < 1 with d > |C(m)| such that whenever C exceeds d the horizontal distance is less than r. This follows by continuity at the unique parameter where C = 1. Take a lower and an upper record as in section 4 so close to the end that their parameter coordinates α,β both exceed d and are less than 1. The two records need not be at the same distance.

On a late connected family define the continuous scalar

    F = max( min(C(z)−α, u−v), min(C(w)−β, v−u) ).

At the half-turn both first entries of the minima are negative. At the largest gap both are positive and one of u−v and v−u is nonnegative. Thus F vanishes somewhere. One minimum is zero.

* If the first minimum is zero then u ≥ v and C(z) ≥ α. Equality C(z) = α would make U the chosen lower record by injectivity on its semicircle. This forces u < v by section 4. Consequently C(z) > α and the other entry of the minimum must vanish.
* If the second minimum is zero then v ≥ u and C(w) ≥ β. Equality C(w) = β is excluded by the upper record. Again the two horizontal distances are equal.

In either case u = v = t < r. The points lie on distinct open arcs, so D = a+b > 0. Equation (I) puts both translated points (t−D,−a), (t−D,b) strictly inside at equal distance from Γ. In particular t−D > 0. Take the vertical ray down from the former and up from the latter. The two boundary hits give the two strict inequalities of item 4 at the exact common horizontal coordinate. This contradicts item 4. Lean proves the continuous crossing in `Reaches.switch`, the equal-distance vertical placement in `Reaches.vertical` and the two boundary hits in `VerticalPair.widen`.

The same limiting family and end were used for all four contradictions. If each end passes at least one condition, the end selected in section 3 cannot exist. This proves the theorem.

## 6. Elementary tests from the PDF

* The wide-approach test is item 1.
* If absolute height is nondecreasing with horizontal distance on one arm near the end, (R) cannot hold there. Equal horizontal distances need no comparison.
* Suppose p x ≤ a ≤ q x on one arm near the end, with 0 ≤ p ≤ q and q(1−p) ≤ p. A pair in (R) would give a(W) ≤ q x(W) ≤ q(1−p)x(P) ≤ p x(P) ≤ a(P). Any finite positive limiting ratio a/x, with x positive near the end off the contact, allows such bounds by continuity of the inequality, which is strict at p = q > 0.
* More generally suppose a continuous function f on [0,r] has its minimum at zero. On each arm in the box, whenever a(W) > a(P), suppose f(x(W)) > f(x(P)). For an arbitrary small δ > 0 below r take a maximizer t > 0 of f on [0,δ]. If zero is a maximizer then f is constant there and one can take t = δ. A pair violating item 3 would strictly improve the maximum. This is `CommonProfile.clear`. If the two absolute heights are continuous local graphs ranking positions in the same weak order, take their sum. Equivalently the product of their differences at any two positions is nonnegative. This permits infinitely many oscillations.
* Suppose all sections sufficiently close to the supporting line consist of the two graph points, with absolute heights A(t),B(t). If their sum D(t) is nondecreasing with t, item 4 holds. Otherwise the forced earlier section at t−D(t) would have both A and B strictly larger, contrary to monotonicity of the sum. The same argument works whenever there is no small t with 0 < t−D(t) and both strict increases at that prescribed distance. The monotonicity of either individual height is unnecessary.

## 7. Examples and scope

### A curve with no supporting right-angle wedge anywhere

Set E = x(1−x) on 0 < x < 1. Use the upper and lower graphs

    y = √E (0.45 + 0.05 sin(1/E)),
    y = −E (0.48 + 0.04 cos(1/E)),

extended by zero at the two endpoints. The upper arm alone gives item 1 at both ends. At any other point P of either graph the scalar product (X−P)·(Z−P) = y²−E is strictly negative. Two vectors inside a common right-angle wedge cannot have negative scalar product. At each end the upper arm has limiting inward direction vertically up, while a subsequence on the lower arm has limiting unit direction with strictly negative vertical component. The same scalar-product obstruction applies to these limiting directions by closedness. This shows that the present conditions apply beyond the earlier three supporting quadrants. The first figure in the PDF illustrates the geometry schematically.

### Shared oscillations

Let t = min(x,1−x) and take the graphs ±h(t). For d = 2⁻ⁿ with n ≥ 1, set h(d) = d/10 and h(3d/4) = d/4. Interpolate linearly and set h(0) = 0. Then 0 < h(t) < t for t > 0. On either arm the points at 3d/4 and d give (R) at arbitrarily small scales. At t = 3d/4 neither arm has any earlier higher point. Item 3 holds. The four points at x = 3/8, 5/8 and y = ±1/8 give a square of side 1/4. See `Example.py`.

### Alternating peaks with vertical matches

Again put t = min(x,1−x). Take y = −A(t), B(t). On every [d/2,d] for d = 2⁻ⁿ and n ≥ 2 define A,B by linear interpolation of these rows, all scaled by d.

| t/d | A/d | B/d |
| --- | --- | --- |
| 0.5 | 0.03 | 0.03 |
| 0.625 | 0.30 | 0.0375 |
| 0.75 | 0.045 | 0.045 |
| 0.85 | 0.051 | 0.30 |
| 0.875 | 0.061 | 0.061 |
| 0.885 | 0.061 | 0.061 |
| 1 | 0.06 | 0.06 |

The rows at 0.5 and 1 ensure exact joins. Both heights vanish at zero by continuous extension and are positive and strictly below t elsewhere on these small intervals. At t = 1/4 both values equal 0.015. Interpolate to 1/8 at t = 3/8 and keep that height up to the midpoint. The two graphs define a Jordan curve, again with a square of side 1/4.

On each small affine piece, one fixed arm has height at most 0.11t at both ends and therefore throughout. In the preceding smaller cell it has a peak of height 0.15d at distance at most 0.425d. Since 0.425d < 0.89t and 0.11t < 0.15d < t, this gives the stronger reversal at every small t. Both arms also have (R) arbitrarily close to the end, for example by taking t = d and using each arm's preceding peak.

At t = d, D = 0.12d. The vertical side translates to 0.88d where A = B = 0.061d. The two predictions have heights ±0.06d. Their exact equal interior clearances are 0.001d because the horizontal plateaus extend 0.005d either way. All points off those plateaus are farther away horizontally. These identities are scale invariant. `Alternating.py` checks the piecewise linear bounds and 200 successive scales using rational arithmetic.

Thus the local reversals, exact simultaneous widening and even a sequence of equal-clearance vertical pairs can occur on a curve with a square. No continuous or connected family of such matches has been inferred from isolated placements. The outstanding difficulty within this route is to use additional information linking the placements across scales. Outside this class the proof also depends on a dividing chord that has not been shown to exist on an arbitrary Jordan curve.

## 8. A separate coverage result

For a fixed k > 0 call an ordered boundary pair admissible when both predictions are interior and ρ(Q) = k ρ(Y). Under square exclusion, suppose two distinct boundary points cannot occur in either role of any admissible pair. The open arcs between them then admit one common ordering in which every point of the first arc occurs as U with a partner on the second and every point of the second occurs as V with a partner on the first. This is `spans_either` in `SquarePeg/ArcReturnArcPairs.lean`. The ordering can depend on k.

For this result use the full gap interval [ε,1−ε] and direction (1+ik)/|1+ik|. Choose witnesses at the two extremes and pass to common subsequential limits as ε tends to zero. For any fixed marked parameter p different from both limits, the function Re(p/m)−Re(z/m), where m = z exp(iπh), has strictly opposite signs at the two extremes for sufficiently late families. At a zero, equality of real coordinates on the unit circle puts p at z or w. The two excluded points must therefore be the two limiting marks. Any finite set of other marks is covered by one late connected family. Each role stays in a fixed open arc by connectedness. Include a point of each arc, forcing opposite assignments. If both possible orders failed, include one witness to each failure as well. Either order then contradicts coverage. Supporting quadrants supply excluded points, whereas ordinary parallel supports alone need not. The main theorem uses the restricted gap and opposite-side geometry to obtain the exclusions it needs.
