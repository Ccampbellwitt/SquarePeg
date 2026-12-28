# Inscribed squares for a curve with four arms

27 December 2026 · Ccampbellwitt/SquarePeg · Research supplement

**Status.** This proves a sufficient condition for an inscribed square and a necessary condition for a hypothetical counterexample. The unrestricted conjecture and the repository's C4 objective remain open.

## 1. The result

Let a Jordan curve Γ enclose the origin. Choose perpendicular coordinate axes and a number R > 0. For a point Z = (x,y) write

    D(Z) = |x| + |y|,     m(Z) = min(|x|,|y|),     M(Z) = max(|x|,|y|).

Suppose every boundary point Z satisfies

    D(Z) ≥ R,       and       m(Z) ≤ R  or  M(Z) < 3R/2.

The last two alternatives are grouped together. **Then Γ contains the four distinct vertices of a square.**

The first condition puts the open diamond D < R inside the domain. The other condition allows the union of two infinite strips of half-width R and an open central square of side 3R. Each point can use a different part of this union. An arm may be absent or arbitrarily long, may turn back or fold, and need not be a graph. A translation and rotation of the coordinate frame are allowed. The square in the conclusion need not share the origin or the axes of the test.

![An exact four-arm example, with a square marked in orange](SquarePeg_Diamond_Cross.png)

The example uses R = 1. Its four marked vertices are the quarter-turn orbit of (1.40, 0.65). The script Figure.py checks the full polygon edges, simplicity, winding and marked square with rational arithmetic. The drawing illustrates the result. The proof below works for arbitrary continuous Jordan parametrizations satisfying the bounds.

## 2. What the argument forces without the outer bound

Write Ω for the bounded domain and ρ for signed distance, positive in Ω. For an ordered pair of distinct boundary points U,V put

    Y = U + i(V−U),        Q = V + i(V−U).

Multiplication by i rotates by a positive right angle. An inward triangle here means U,V,Y on Γ and Q in Ω. We do not require its edges to lie inside. If Q reaches Γ with U ≠ V, the cyclic list U,V,Q,Y gives the required square.

**General obstruction.** Suppose Γ has no square. For every choice of interior origin, axes and R > 0 with D ≥ R on Γ, at least one of the following must occur.

* **An outer third vertex.** There is an inward triangle with m(Y) > R and M(Y) ≥ 3R/2.
* **An axial vertex.** There is an inward triangle with all five conditions on the same placement

      m(V) = 0,       m(Q) ≥ R,       D(Q) ≥ 3R,
      M(Y) ≥ 2R,      m(Y) ≤ R.

In the second case V lies on one axis and Q is at least R from both axes. In particular the side |Q−V| is at least R. This lower bound concerns this forced triangle under square exclusion. It gives no bound on the size of a square in section 1. Lean names the alternatives `OuterApex` and `AxialReturn` and proves `outer_or_axial`.

Section 1 follows quickly. The outer bound excludes the first case. In the second, extend the ray from 0 through Q until a point Z of Γ farther along it is reached. Since Q is interior and the domain bounded, such a point exists. Then m(Z) > R and D(Z) > 3R, hence M(Z) > 3R/2. This also violates the outer bound. This is `square_of_padded_cross`.

There is a useful intermediate case. Even if parts of Γ go outside both strips and the central square, the same conclusion holds when no such part can supply Y in an inward triangle and every point Z of Γ satisfies m(Z) ≤ R or D(Z) ≤ 3R. The latter condition alone excludes the axial alternative. This deduction uses sections 1–2 and is not separately named in Lean.

## 3. How to change direction without a continuous choice

Parametrize Γ counterclockwise by γ with period one. We use two external facts.

* The total change of argument around any interior point is 2π. See the [Jordan winding theorem, Theorem 1](https://www.math.ntnu.no/emner/TMA4175/2011v/continuousLogs2.pdf).
* In the absence of squares the direction H of the complex number ρ(Y)+iρ(Q) has odd winding on a generator of the open cylinder of distinct ordered boundary pairs. See [Cole Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340). Changing the signs of both coordinates leaves the degree unchanged. The only required consequence is the absence of a continuous real argument on the loop at parameter separation 1/2.

The cylinder coordinates are the starting parameter z and the forward gap s ∈ (0,1) from U to V. On every closed band δ ≤ s ≤ 1−δ, with 0 < δ < 1/2, a compact connected set of inward triangles meets both ends. Indeed the repository's [spanning level theorem](https://github.com/Ccampbellwitt/SquarePeg/blob/737ddbccb62d22e94ab53fa213fbd56cfcb797c0/SquarePeg/PhaseLocalization.lean) applied to H gives such a set at H = i. This direction says exactly ρ(Y) = 0 and ρ(Q) > 0. See `contact_band`.

For each inward triangle allow a nonempty connected set of choices of a center P and requested angle θ. The centers must stay in a fixed compact subset of Ω, the angles in a compact subinterval of (0,2π), and the assignment must have a closed graph on the band. Lean uses a compact parameter set with continuous center and angle maps and a closed relation on the pair torus times the parameter space.

Over the connected contact set just obtained, the graph of allowed choices is compact and connected. If it split into two nonempty disjoint closed pieces, their projections would cover the connected base and would meet. The fiber over a common point would then be disconnected. This proves the assertion without choosing a continuous projection at a bend.

On the graph consider the actual change of argument of γ−P on the forward arc from U to V, minus θ. The turn depends continuously on its data and tends to 0 and 2π at the two ends of the cylinder, uniformly for the compact set of centers. For δ small enough the difference has both signs. The intermediate value theorem supplies an inward triangle with an allowed choice and the requested turn. See `connected_graph` and `connected_views`.

## 4. The choice of centers

Assume the first alternative in section 2 fails. Thus an inward triangle with M(Y) ≥ 3R/2 necessarily has m(Y) ≤ R.

Choose 0 ≤ λ < 1. We always request 225°. For Y = (x,y), use these rules.

* If M(Y) < 3R/2, take P = 0.
* If M(Y) > 3R/2, take P = (λx,0) when |x| < |y| and P = (0,λy) when |y| < |x|. On a tie allow both segments joining those projected points to 0.
* If M(Y) = 3R/2, permit every contraction between 0 and λ in the preceding rule.

All choices have D(P) ≤ λR on the inward triangles. Thus they lie in a compact subset of Ω. At switches the permitted intervals include the limiting positions from both sides. The graph is closed, with connected fibers. See Patches.lean and Extended.lean.

At the forced 225° contact the exact coordinates for some 0 < h < 1/2 are

    U = P + h(1+i)(Y−P),
    V = P − i(1−2h)(Y−P),
    Q = P + (1−h)(1−i)(Y−P).

One can derive this by writing the vectors from P to U,V with their specified angle and using Y = U+i(V−U). In particular h = √2 |P−U| / (2|P−Y|), with |P−Y| = √2 |P−U| + |P−V|. See `marks_from_turn`.

At P = 0 the equations imply D(U) = 2h M(Y) and D(V) = (1−2h)D(Y) ≤ 2(1−2h)M(Y). Consequently 3R ≤ 2D(U)+D(V) ≤ 2M(Y). This rules out the open central box, including the cases when m(Y) > R. It remains to check its boundary and the arms.

## 5. The strip calculation

Rotate by a multiple of 90° to write Y = (x,y), |x| ≤ y and P = (c,0) with c between 0 and x. We have |x| ≤ R and |c| < R. Put k = 1−2h and e = x−c. Then 0 < k < 1, |c|+|e| = |x|, and

    U = (c+h(e−y), h(e+y)),
    V = (c+ky, −ke),
    Q = (c+(1−h)(e+y), (1−h)(y−e)).

First V has positive horizontal coordinate. Otherwise D(V) = −c−ky+k|e| ≤ −c < R. Also the vertical coordinate of U is nonnegative, and the horizontal one is negative. Indeed if it were nonnegative, D(U) would equal kc+(1−k)x < R. We have therefore proved the two simultaneous bounds

    R ≤ (1−k)y−c,          R ≤ c+ky+k|e|.                   (1)

Since |e| ≤ R+c, the second bound gives R ≤ (1+k)c+ky+kR. Substitute c ≤ (1−k)y−R from the first bound to get

    2R ≤ (1+k−k²)y ≤ 5y/4.

Thus y ≥ 8R/5 > 3R/2. This eliminates the entire switch at the central box and any tie of the coordinate magnitudes. The constant 8/5 is attained in (1) at x = −R, c = −R/5, h = 1/4, y = 8R/5. This is sharpness of the algebraic step only. See `large_estimate_sharp`.

The remaining choice is c = λx. Set ε = (1−λ)R so |e| ≤ ε. Direct use of (1) gives

    m(V) ≤ ε,       m(Q) ≥ R−2ε,       D(Q) ≥ 3R−2ε,       M(Y) ≥ 2R−ε.     (2)

Here are details. The second inequality in (1) gives c+ky ≥ R−ε. The first coordinate of Q equals c+ky+hy+(1−h)e, hence is at least R−2ε. The second equals c+ky−c+hy−(1−h)e. The negative first coordinate of U gives hy−c > he, so this coordinate is also at least R−2ε. The sum of Q's coordinates is D(U)+2(c+ky), at least 3R−2ε. Adding (1) yields 2R ≤ y+k|e|. The bound for V follows from its second coordinate. See Strip.lean, Transfer.lean and `cross_contact`.

## 6. Why the limit cannot collapse

Take λ tending up to 1. Compactness of the pair torus gives a subsequence with limiting U,V and hence limiting Y,Q. Boundary membership of U,V,Y is closed. The limit of Q is interior or on Γ. By (2) we have m(V) = 0 and m(Q) ≥ R. The two differ by at least R in one coordinate, so the limiting side remains positive. If Q were on Γ we would have a square. Thus under the standing square exclusion Q is interior. The other two bounds of (2) pass to the limit. Since M(Y) ≥ 2R and the first alternative failed, m(Y) ≤ R as well. This proves the second alternative.

Lean uses an equivalent compact maximum. On the closed set of pairs with Y on Γ and ρ(Q) ≥ 0, maximize the minimum of R−m(V), m(Q), D(Q)/3 and M(Y)/2. By (2) the maximum is at least R. A diagonal pair cannot reach it. See `returnScore` and `outer_or_axial`.

## 7. Scope and open problem

The central diamond and outer bounds are a genuine restriction. Take the slit annulus 0.99 < |z| < 1 with arguments between 1° and 359°. For any interior origin and any rotation, the allowed R is at most √2 times the Euclidean distance to the boundary, hence at most 0.005√2. In the rotated axes choose an outer-circle direction in the quadrant opposite the original radial vector of the chosen origin. Within 3° of its diagonal at least one direction avoids the omitted 2° wedge. In each coordinate the point on the circle differs from the chosen origin by at least sin(42°), which exceeds 0.6. It violates both outer alternatives. The curve itself has a square at outer angles 45°, 135°, 225° and 315°. The repository treats this example separately in [Slit.md](https://github.com/Ccampbellwitt/SquarePeg/blob/737ddbccb62d22e94ab53fa213fbd56cfcb797c0/research/2026-12-27-arc-return/Slit.md).

The general problem is to rule out the simultaneous requirement that the two alternatives of section 2, taken as a disjunction, be available in **every** interior coordinate frame. Different frames may initially give different triangles. The appendix in the archive proves on paper that one connected family of actual triangles suffices across all frames. It also compares the four-arm test with the older two-end method. The missing step is a contradiction for that family when the curve can enter the remote corners between the strips.

The source archive is a standalone supplement. Lean verifies the displayed implications including the topology of the permitted choices, with positive winding and the square-exclusion winding input left explicit. The Jordan interpretation, citations, examples and appendix are outside that audit. No claim of priority or independent peer review is made.
