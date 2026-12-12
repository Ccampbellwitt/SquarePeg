# C4c — a continuous steep angular tangent with a strict peak

This paper-level criterion extends the [rough additive profile argument](2026-12-12-rough-rank.md). Keep its sector, continuous function f, open level interval I and simultaneous genuine approximation on a dense set of levels for g(r exp(iθ)) = r² − f(θ). No differentiability of f is needed here.

Suppose θ_n tends to an interior angle θ*, h_n and d_n are positive and tend to zero, h_n/d_n tends to zero, and on a fixed compact real interval

    F_n(x) = [f(θ_n + h_n x) − f(θ_n)] / d_n

converges uniformly to a continuous F with a strict interior local maximum or minimum. Then all sufficiently advanced members of the genuine approximating family contain exact nondegenerate squares. The tangent sequence is used to find **one fixed box** for the profile. Its index n need not agree with the index of the genuine approximants.

## The two sides of a peak

First take a strict peak of height p at b. Restrict to a small closed neighborhood with F < p elsewhere. For levels l below p but above both endpoint values let a(l) be the last left hit before b and c(l) the first right hit after b. Choose l at a continuity point of the nondecreasing function a(l), and abbreviate a = a(l), c = c(l). For sufficiently small ε > 0 put a′ = a(l−ε) and let b′ be the first hit of p−ε after a′. Then

    a′ < a < b < c,    a′ < b′ < b,    a−a′ < c−a.

Use four independent angular variables x₀,x₁,x₂,x₃ on [a,b], [b,c], [a,b], [a′,b′] respectively. The four ideal equations are

    λ − F(x_j) − ε_j = 0,     (ε₀,ε₁,ε₂,ε₃) = (0,0,0,ε).

At λ = l, simultaneous zeros have x₀ = x₂ = a, x₁ = c, and x₃ ≥ a′. Consequently x₀+x₂−x₁−x₃ ≤ 2a−c−a′ < 0. At λ = p, zeros have x₀ = x₁ = x₂ = b and x₃ ≤ b′, so the same expression is positive. Move both λ faces slightly inward to l+δ and p−δ with δ > 0 small. These strict signs at simultaneous zeros persist by compactness, while each angular equation now has strict opposite signs on its own two x faces. This requires no monotonicity on either side of the peak. For a strict minimum apply the construction to −F and reverse the signs of the scale and level perturbations below.

## Exact polar coordinates and genuine contacts

Write σ = 1 for a peak and σ = −1 for a minimum, with the preceding construction applied to σF. Choose s* in I. For R = s* + f(θ_n) + σ d_n λ, consider the square

    Z_j = √R exp(iθ_n) [1 + iT + i^j (X+iY)].

At T=X=Y=0 the small arguments of the first three bracketed factors have differentials T+Y, T+X, T−Y. They are invertible coordinates. Solve smoothly for T,X,Y giving those arguments exactly h_n x₀,h_n x₁,h_n x₂. On our compact box T,X,Y are O(h_n), and the fourth small argument divided by h_n is

    Φ_n = x₀ + x₂ − x₁ + O(h_n),

since its differential is T−X. Thus Φ_n−x₃ gives the fifth, exact angular compatibility equation. All radii are positive for large n. Use four predicted polar points with squared radii |Z_j|² and angles θ_n + h_n x_j. They are in the chart interior for large n, and when compatibility holds they equal Z_j. The normalized level residuals at these polar points are

    σ [ |Z_j|² − f(θ_n+h_n x_j) − (s* + σ d_n ε_j) ] / d_n
      = λ − σ F_n(x_j) − ε_j + O(h_n/d_n).

They converge uniformly to the four ideal equations. The strict face signs and the strict compatibility signs on the simultaneous zero sets of the two λ faces therefore persist for all large n, by compactness. Fix one such n. The four levels s* + σ d_n ε_j are in I. Replace them by the actual g values of four independent genuine passages on sufficiently close available levels, and append four equations matching the passage angles to θ_n+h_n x_j. As in [the rough rank argument](2026-12-12-rough-rank.md), all face margins persist, including the conditional signs by compactness. The new angular matching equations have strict opposite endpoint signs.

For ordinary Poincaré–Miranda signs on the λ faces, add to Φ_n−x₃ the sum of squares of the four perturbed level residuals times a continuous affine function of λ equal to −M at the lower face and M at the upper one. A common large M works since away from neighborhoods of simultaneous zeros this sum has strictly positive minimum on each remaining compact face. The addition vanishes at simultaneous zeros. The nine equations on the nine-dimensional box now give a common zero. All four vertices are genuine, and the square cannot collapse because x₁ ≥ b > b′ ≥ x₃ give distinct arguments.

## Scope

In particular, either a sharp continuous peak or a sharp continuous valley surviving uniform steep rescaling suffices, even if repeated level crossings occur on both flanks. This is not a compactness theorem for arbitrary continuous profiles. Large secant ratios alone do not justify uniform convergence on the rescaled intervals or a strict extremum of a limiting profile. Nor do radial return counts by themselves give a dense interval of additive levels. These remain C4 extraction issues.

## Baire corollary for the profile space only

Fix a compact angular interval [α,β] of positive length less than 2π and a point θ* in its interior. In the complete space of continuous real profiles on this interval with the uniform norm, a dense Gδ of profiles satisfies the tangent hypothesis at this one fixed point.

Indeed for each positive integer m require some 0 < d < 1/m and 0 < h < d/m with [θ*−h,θ*+h] inside the angular interior, such that

    sup_{|x|≤1} | [f(θ*+hx)−f(θ*)]/d + |x| | < 1/m.

For fixed d,h this is an open condition by continuity in the uniform norm. The union over d,h is dense. Given a profile and tolerance τ > 0, choose d additionally less than τ/4, then h so small that the doubled interval stays interior and the old values there differ from f(θ*) by less than τ/4. Replace the profile on the inner interval by f(θ*) − d |θ−θ*|/h, join linearly on the two collars to its old values at θ* ± 2h, and keep it unchanged elsewhere. This changes the profile by less than τ in uniform norm and realizes the test exactly. Baire's theorem now applies to the intersection over m. Choices for successive m yield h/d tending to zero and uniform limit −|x| with a strict peak. The same density statement holds relative to any open subset of this profile space, for example a strict positive lower margin for s+f on a fixed compact level interval.

For each such profile the square conclusion still requires the simultaneous genuine approximation hypothesis on an open interval of admissible levels. The Baire argument asserts no genericity among curves, no density of levels for any curve, and no corresponding result for every continuous profile.

## Further tangent criteria

Under the same uniform steep scaling and genuine passage assumptions, either of the following properties of F also suffices in place of a strict extremum.

* F has a constant interval of positive length and is nonconstant elsewhere on its domain.
* On some open interval F is strictly monotone and is neither affine nor of the form A + B log|x−C| there.

We retain the angular coordinates above, using σ = 1. The four ideal residuals now take the form λ − F(x_j) − e_j for freely chosen real constants e_j. In the exact argument the corresponding targets are s* + d_n e_j. All angular intervals and scale intervals below are compact and fixed before n is chosen. Uniform convergence preserves strict face signs. In each construction at least two angle intervals are kept disjoint to prevent collapse.

### Plateau

Take a maximal constant interval of value p with an interior endpoint a. Describe the case where the plateau is to the right. The left-hand case follows by reflecting all x coordinates, which negates the ideal compatibility residual. There are arbitrarily short intervals (a−δ,a) where F is nonconstant, since continuity and constancy on any such interval would extend the plateau.

Choose an interval for x₁ just to the left of a with different endpoint values of F and with its maximum distance from a less than one quarter of the plateau length. Choose a second interval, used independently for x₀ and x₂, also with different endpoint values, so close to a on the left that its maximum distance from a is less than one quarter of the minimum distance of the x₁ interval from a. Now every possible x₀+x₂−x₁ is strictly inside the plateau. Choose a closed subinterval there for x₃ strictly bracketing the whole range. The compatibility residual has strict opposite signs on the two x₃ faces. For j = 0,1,2 take e_j to be minus the midpoint of the endpoint values of F on its interval. Take e₃ = −p. On a sufficiently small symmetric interval about zero for λ, the first three residuals have strict opposite signs on the respective x_j faces, and the fourth residual is λ itself, giving the signs on the λ faces. In particular no clipping is needed here. Use the nine equations as above with this assignment of faces.

### Strictly monotone tangent

Write J for an open interval on which F is strictly monotone and G for its continuous inverse. For real q put

    T_q(x) = G(F(x)+q)

where defined on J. If there exist x₁,x₃ in J, x₀ = x₂ = (x₁+x₃)/2, with all translated points defined and

    2 T_q(x₀) ≠ T_q(x₁)+T_q(x₃),

start with e_j = −F(x_j). The ideal angle equations at λ = 0 have unique roots x_j, and at λ = q their roots are T_q(x_j). The compatibility sum is zero at the first end and strictly nonzero at the second. Perturb e₀ slightly so the first sign becomes strictly opposite the second, possible by strict monotonicity and continuity. All four roots continue to exist throughout the compact interval between 0 and q since the endpoint arguments of G are interior points of the interval F(J). Choose angular boxes bracketing the full root ranges strictly inside J. The ideal angle equations now have strict signs on those faces, and compatibility has its required signs at simultaneous zeros on the λ faces, in either order. The clipping argument applies with the sign of its affine multiplier chosen to agree with those signs. For noncollapse, x₁ and x₃ need not stay in disjoint boxes if q is large. We explain below why the midpoint failure can always be obtained locally, and how to ensure the boxes are disjoint.

Suppose all sufficiently local midpoint tests pass near every point of J. More precisely, at each point suppose some open subinterval containing it and some neighborhood of q = 0 give the midpoint identity for every pair in that subinterval and every such q. Shrink to relatively compact intervals so all translates exist. By continuity each T_q is affine there, T_q(x) = a(q)x+b(q), with positive slope and continuous coefficients by evaluation at two points. On a smaller interval and for sufficiently small parameters, composition gives

    a(q+r) = a(q)a(r),     b(q+r) = a(q)b(r)+b(q).

Hence a(q) = exp(kq) by the continuous local additive equation for log a. If k = 0 then b(q) = m q, with m nonzero. Otherwise commutativity gives b(q) = C(1−a(q)) with C fixed, by comparison with one small nonzero parameter. Evaluating at a fixed interior x shows G locally affine or an exponential plus a constant, with nonzero varying coefficient by strict monotonicity. Thus F is locally affine or shifted logarithmic. The formulas agree on overlaps and give a single such formula on J: their second derivatives distinguish the two types, and in the logarithmic case the ratio of first to second derivative determines the shift. This is the local translation argument of [PR204 §3](2026-12-11-phase-rank-global-winding.md).

For completeness, a midpoint failure on an interval for some fixed q also gives one with disjoint x₁,x₃ root ranges after subdividing the translation. Indeed let the original endpoints be x₁ < x₃. On the compact interval of shifts between 0 and q the two trajectories T_t(x₁),T_t(x₃) have uniformly positive separation. Subdivide into equal steps small enough that each of those two trajectories moves by less than a quarter of this separation on every step, using uniform continuity. At the first subdivision endpoint where the transported midpoint ceases to be the midpoint of the two transported endpoints, use the preceding three transported values as the new initial data and that single step as the new q. Such a step exists by the final inequality. The new x₁,x₃ trajectories have disjoint compact ranges, so their enclosing boxes can be disjoint. The perturbation of e₀ does not affect them. This completes the monotone criterion. Neither the affine nor shifted logarithmic exception is claimed to be square-free.
