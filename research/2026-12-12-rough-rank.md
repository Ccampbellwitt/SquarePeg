# C4c — differentiability at a few angles suffices for corrugated returns

Paper-level extension of [the smooth rank test](2026-12-12-corrugated-rank.md). In that note's additive case let

    g(r exp(iθ)) = r² − f(θ)

with f continuous and nonconstant on the interior angular interval. Keep the same open interval of levels I, positivity of s + f(θ), and simultaneous genuine passage hypothesis for a dense subset of levels. The coordinate chart now need only be continuous. The claim is that **almost-everywhere differentiability of f suffices** for exact squares on all sufficiently advanced members of the family, of normalized side bounded below. This includes locally Lipschitz profiles and continuous functions of locally bounded variation, by the classical differentiation theorems. No derivative of the genuine arcs is used.

In both cases below the proof gives a compact four-parameter box of nondegenerate squares in the chart interior and fixed target levels in I. Four face conditions use the residuals g(Z_j) minus those targets, possibly after an invertible linear change. All signs are strict on compact faces. As in [§1 of the smooth test](2026-12-12-corrugated-rank.md), approximate the levels by available ones, replace the targets by actual g values on four independent genuine passage parameters, and append the four angle-matching equations. The signs persist uniformly, so eight-dimensional Poincaré–Miranda yields exact genuine contacts. Continuous chart coordinates are enough for this step.

## 1. One nonzero derivative

Suppose f has a nonzero derivative p at an interior angle θ. Choose t in (0,1) arbitrarily small such that the derivatives q,w at θ + arctan(t), θ − arctan(t) both exist. Almost-everywhere differentiability ensures the choice since the inverse angle shifts are locally Lipschitz. Rotate the frame by θ and take the square

    Z_j = c₀ + i^j v,     c₀ = r,    v = rt,     R = r².

For R in a small open interval about any fixed positive value with R − f(θ) interior to I, and t sufficiently small, all vertices lie in the chart interior. This follows by continuity, shrinking the interval first. The sample map from the real and imaginary parts of c₀,v in that order to the four g values is differentiable at this square, even if its derivative is discontinuous nearby.

At a vertex (x,y) in the rotated frame the gradient is

    (2x + f′ y/(x²+y²), 2y − f′ x/(x²+y²)).

Its row in the last two columns is the same covector composed with multiplication by i^j. Multiply the four rows respectively by r(1+t), r(1+t²), r(1−t), r(1+t²), all positive. The resulting matrix is

    [ a   −p    a   −p ]
    [ c    d    d   −c ]
    [ b   −p   −b    p ]
    [ e    l   −l    e ]

    a = 2R(1+t)²,                 b = 2R(1−t)²,
    c = 2R(1+t²) + qt,            d =  2Rt(1+t²) − q,
    e = 2R(1+t²) − wt,            l = −2Rt(1+t²) − w.

Expansion gives determinant −4R times

    4(2p−q−w)(1−t⁴)² R² + 8p(q−w)t(1−t⁴) R
    + p²(q+w)(1+t²)² − 2pqw(1+6t²+t⁴).

This polynomial in R cannot vanish identically. The first two coefficients would give q = w = p, leaving constant term −8p³t² ≠ 0. Choose R in the permitted interval off its roots. Let J be the resulting unscaled Jacobian. Use as target the four samples at this square. For a small parameter displacement ξ, the residual vector multiplied by J inverse equals ξ + o(|ξ|). Hence on a sufficiently small cube about zero each coordinate has strict opposing signs on its own faces. This uses differentiability at a single configuration, without a neighborhood inverse theorem.

## 2. All existing finite derivatives vanish

We may thus suppose f′ = 0 almost everywhere. Since f is nonconstant it cannot be locally Lipschitz everywhere, but we need a stronger pointwise fact. There is an interior θ with

    limsup_{h→0} |f(θ+h) − f(θ)| / |h| = ∞.

Indeed, if the limsup were finite at every interior point, f would send every null set to a null set. To see this, cover the interval by the countably many sets on which |f(y)−f(x)| ≤ m |y−x| whenever x belongs to the set and |y−x| < 1/m, for positive integers m. On each such set intersected with any interval of length less than 1/m the restriction is Lipschitz. In addition the image of the set of derivative-zero points has measure zero. For completeness fix a compact interior interval K and ε > 0. The closed subsets of K on which |f(y)−f(x)| ≤ ε |y−x| for all y in K with |y−x| < 1/m increase with m and cover those points. Each image has measure at most ε times the length of K by partition into intervals of length less than 1/m. Continuity from below gives the same bound for the union of images. Let ε tend to zero and exhaust the angular interval by compact subintervals. Thus the entire image would be null, contradicting continuity and nonconstancy.

Fix the resulting θ and take an anchor Z₀ = r exp(iθ) at an interior level. Choose a small square with vertices

    Z_j = exp(iθ) r [1 + (i^j−1) τ exp(iπ/8)],     τ > 0.

For j = 1,2,3 each argument is a smooth function of τ with nonzero derivative at zero, since all three coefficients (i^j−1) exp(iπ/8) have nonzero imaginary parts. Thus for almost every sufficiently small τ, the other three arguments are differentiability points of f with derivative zero. Fix one such τ, keeping the square inside the chart and the opposite vertex in the anchor's positive half-plane.

Use as local square parameters the anchor angle α and the three squared radii s₁,s₂,s₃. Here is an explicit smooth reconstruction in the frame rotated by α. Put

    ρ = √(s₁+s₃−s₂),    y = (s₁−s₃)/(2ρ),    x = √(s₂−y²),
    A = ρ,    C = x + i y,
    B = (A+C−i(C−A))/2,    D = (A+C+i(C−A))/2.

The positive root for x recovers the chosen square because the projection of its opposite vertex is positive. The adjacent squared radii sum to ρ²+s₂ and differ by 2ρy. Rotating A,B,C,D back by α therefore gives the specified square continuously and smoothly on a neighborhood. Shrink it to preserve nondegeneracy and chart containment.

Write s_j⁰ for the three initial squared radii. Take a nonzero h from the unbounded secant sequence above and vary α from θ to θ+h, with either sign allowed, and independently vary each s_j over s_j⁰ ± |h|. For j = 1,2,3 use the original g(Z_j) as fixed target. Each argument varies by O(|h|) uniformly on the box, so the zero derivatives imply residuals

    s_j − s_j⁰ + o(|h|).

They have strict opposite signs on the corresponding faces for sufficiently small |h|. For the anchor use the **midpoint target**

    r² − (f(θ) + f(θ+h))/2.

The anchor squared radius varies from r² by at most 3|h|. On the two angle faces the remaining contributions to its residual are respectively +(f(θ+h)−f(θ))/2 and its negative. Choose a sufficiently small h with absolute increment greater than 6|h|. Both signs are strict, and the target remains inside I by continuity. This uses only the two endpoint values of a single secant. No two-sided steepness, monotonicity or intermediate variation bound is required. Fix this box and apply the genuine passage argument above.

## 3. Upgrade to differentiability on any set of positive measure

In fact it suffices for the set of angles with a finite derivative to have positive Lebesgue measure. We first dispose of two local cases and then use density to position the three auxiliary vertices.

**Plateau.** If f is constant on some open subinterval, take a maximal such interval. Since f is nonconstant, it has at least one endpoint θ inside the angular domain. At this endpoint, arbitrarily close on the other side, there are points θ+h where f differs from f(θ). Choose a small square anchored at θ with the other three arguments strictly inside the plateau. To put them on the lower-angle side use the formula of §2 with π/8 replaced by π/2, since all three imaginary parts are then negative. Use −π/2 for the upper-angle side. Fix such a square with all vertices interior to the chart. In the smooth square coordinates of §2 the three other arguments remain in the plateau on a neighborhood. Choose h sufficiently small with nonzero increment Δ = f(θ+h)−f(θ) and take the squared-radius half-widths to be |Δ|/10 instead of |h|. The three non-anchor residuals now equal their squared-radius displacements exactly. On the angle faces the midpoint target has margin |Δ|/2 against a radial error at most 3|Δ|/10. Continuity makes this box arbitrarily small while retaining strict signs. This works regardless of how flat the departure from the plateau is.

**An interval with only finite upper slopes.** If the limsup in §2 is finite everywhere in some open interval, f is Lipschitz on a nonempty smaller open interval. Indeed, on a compact nontrivial subinterval the sets with the bounds m and distance 1/m in §2 are relatively closed by continuity (the distance condition is strict). They cover the subinterval, so some has nonempty relative interior by the Baire category theorem. Restrict to an interval of length less than 1/m there. If f is constant there, apply the plateau argument. Otherwise absolute continuity supplies a nonzero derivative at some interior angle, and almost-everywhere differentiability on this smaller interval gives the triple in §1. Consequently, outside these already settled cases, every open interval contains an angle with unbounded upper secant slope in absolute value.

**Positive measure.** The differentiability and derivative-value sets used here are measurable, for example by the Cauchy criterion for difference quotients restricted to rational nonzero increments and continuity away from increment zero. If the set of nonzero derivatives has positive measure, take a density point θ belonging to it. For arbitrarily small positive u both θ−u and θ+u lie in the set, since the measure of excluded u in (0,ε) is o(ε). Taking t = tan(u) supplies §1.

It remains to handle a positive-measure set E where the derivative exists and equals zero. Fix an interior density point θ* of E and an interior level s*. For a small positive ε choose an anchor angle θ with |θ−θ*| < ε at which the absolute upper secant slope is infinite. Set r = √(s*+f(θ)). Vary a complex parameter v in the rectangle

    ε ≤ Re(v) ≤ 2ε,      0 ≤ Im(v) ≤ ε,

and take the square Z_j = exp(iθ) r [1 + (i^j−1)v]. All its vertices are in the chart interior for sufficiently small ε, uniformly in this choice of anchor and v, by continuity at θ*. The opposite projection is positive and the square is nondegenerate. For j = 1,2,3 define

    β_j(v) = θ + arg(1 + (i^j−1)v),

using the small branch of the correction. All three β_j lie in a fixed interval [θ*−Cε, θ*+Cε] with C independent of ε. At v = 0 their derivatives with respect to Im(v) are respectively −1, −2, −1. Thus on the whole rectangle each such derivative is ≤ −1/2 for sufficiently small ε. At fixed Re(v), the bad set of Im(v) for which β_j is outside E has length at most twice the measure of the complement of E in the displayed angular interval, by the inverse Lipschitz bound. This is o(ε) by density. The three bad sets together cannot cover [0,ε]. Choose v off their union. Fix this one square and only then take the secant h in §2. The three zero derivatives now needed there are available, with no uniform differentiability assumptions as ε varies.

Thus any remaining nonconstant continuous additive profile evading this argument must have finite derivative only on a null set and no plateau. The argument does not produce a family of limiting levels from general paired winding. C4 remains open.
