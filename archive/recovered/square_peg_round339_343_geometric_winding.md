# Square Peg investigation — Rounds 339–343

Date: 19 October 2026. These are mathematically checkable **sufficient conditions** derived from Cole Hugelmeyer's 2023 odd-wrapping theorem, not a solution of the Square Peg Conjecture. The demonstrations involve no inscribed-square enumeration. The algebraic results and finite-polygon certificates should still receive independent review.

## Foundation: even winding, not necessarily zero winding

Let γ:S¹→R² be a positively oriented Jordan parametrization, let ρ_γ denote negative Euclidean distance inside and positive distance outside its enclosed region, and let J(x,y)=(-y,x). For δ∈(0,1), put a=γ(t), b=γ(t+δ), c=a+J(b-a), d=b+J(b-a), G_{γ,δ}(t)=(ρ_γ(c),ρ_γ(d)). If G_{γ,δ} ever equals (0,0) then γ already has an inscribed square. If G_{γ,δ} does not vanish and has **even winding**, γ has an inscribed square by contraposition of Hugelmeyer's bad-wrapping lemma: a square-free Jordan curve would have odd winding for every δ.

We repeatedly exploit a stronger geometric condition ensuring winding zero: c and d strictly outside the convex hull of γ for the chosen δ. This makes both components of G positive at every t.

## Convex-hull support criterion

For any compact convex K containing γ, let a,b lie on γ, w=b-a≠0, c=a+Jw and d=b+Jw. If

    |w|² > det(w,x-a)   for every x∈K,

then the entire edge [c,d] lies strictly on the far side of the supporting line of K parallel to the chord [a,b]. Indeed, with unit left normal n=Jw/|w|, n·c=n·d=n·a+|w|, while n·x=n·a+det(w,x-a)/|w|. Since x→det(w,x-a) is linear, it suffices to verify the inequality at the extreme vertices when K is a polygon.

This criterion, if true for a continuous closed chord family homotopic to fixed δ, gives zero winding. The chord family from fixed δ is enough for the numerical Koch example.

## Exact Koch level-three certificates

Let Q3 be the standard 192-edge equilateral Koch snowflake approximation, using exact rational triangle height q=17320508/10^7. Its rational convex hull is a hexagon. Choose separation δ=55/96 (110 of the 192 edge intervals). For each of the 192 polygon edge-parameter intervals, a(t) and b(t) are affine. Consequently completed corners c(t) and d(t) are affine; their support-form maxima are piecewise-affine functions. An exact-rational finite list of intersections of the six support forms gives the *whole interval* minima. The executable verifier `square_peg_round339_hull_certificate.py` establishes

    min_{t, z∈{c(t),d(t)}} max_{j=1,…,6} (n_j·z-h_j)
       = 140280397336129 / 289951904508387 > 0.4838057455.

The six support normals have lengths <1+10⁻⁶. The parameter-matched Koch limit and Q3 differ by <sqrt(3)/108+10⁻⁷ <0.01603761. For any Jordan γ parameterwise within ρ=1/8 of the exact infinite Koch curve, put e=ρ+0.01603761. Each completed corner moves by ≤(1+sqrt(2))e, and the convex hull can expand in support direction by at most (1+10⁻⁶)e. The total loss in the support certificate is bounded by

    (2+sqrt(2)+10⁻⁶)e < 0.48153273 < 0.48380574.

Thus **every such γ has both completed square corners strictly outside its own convex hull for every t**, so it contains an inscribed square. This is independent of fractal smoothness, convexity, star-shapedness or nesting of interiors. The calculated positive slack exceeds 0.002273.

The second, simpler `square_peg_round340_chord_support.py` verifier checks the quadratic inequality directly. On each of 192 parameter intervals and at each of the six hull vertices, D(t)=|w(t)|²-det(w(t),v-a(t)) is a rational quadratic. Evaluating its endpoints and any interior minimum yields

    min D = 29584845602137/94921875000000 ≈ 0.31167574 > 0.

This establishes the even stronger *parallel supporting-line separation* of the entire translated edge. The numerical margin is in squared-length units, not Euclidean distance units. This particular simpler certificate has a smaller perturbation tolerance than the six-normal pointwise method; the two margins must not be interchanged.

## New analytic principle: opposite radial chords

Let γ(θ)=o+ρ(θ)(cosθ,sinθ), with continuous ρ(θ)>0, be a positively oriented star-shaped Jordan curve. Let K be its convex hull and h_K(n)=sup_{x∈K}n·(x-o). Pair boundary points at θ and θ+π:

    a=o+ρ(θ)e_θ,
    b=o-ρ(θ+π)e_θ,
    w=-(ρ(θ)+ρ(θ+π))e_θ,
    n=-Je_θ.

The far side [c,d] has normal projection

    n·(c-o)=n·(d-o)=ρ(θ)+ρ(θ+π).

Therefore the geometric inequality

    ρ(θ)+ρ(θ+π) > h_K(-Je_θ), for every θ,

suffices to prove inscribed-square existence without square counting. A convenient, stronger condition is

    inf_θ [ρ(θ)+ρ(θ+π)] > R := max_θ ρ(θ).

For any continuous anti-periodic h with h(θ+π)=-h(θ) and ||h||∞<1, ρ=1+h is positive; opposite radial sums equal 2 while R<2. This proves square existence for **all such radial curves**, including h of infinite p-variation for every finite p. Their aspect ratio max ρ/min ρ can be arbitrarily large: take h(θ)=(19/20)sin(3θ), where min ρ=1/20, max ρ=39/20, ratio 39, and the support clearance exceeds 1/20.

Quantitative perturbation: If β is such a radial reference curve with support margin

    m=inf_θ [ρ(θ)+ρ(θ+π)-h_{conv β}(-Je_θ)]>0,

then any positively oriented Jordan parametrization γ with ||γ-β||∞<m/(2+sqrt(2)) inherits the exterior-corner support certificate, using the *same* chord separation δ=1/2 and the fixed unit normals n(θ). For the specific ratio-39 example a crude valid m≥1/20 gives any perturbation <0.01 (the bound 0.01 is rationally verified in `square_peg_round339_342_principle.py`). The perturbed curve need not remain star-shaped or centrally symmetric.

This radial condition is not universal. For the ellipse (3cosθ,sinθ) near θ=π/2, the radial pair has distance 2 but the convex-hull width in the perpendicular horizontal direction is 3. The support test fails even though ellipses are known to contain squares.

## New logical strengthening: even winding via half-turn symmetry

If a Jordan curve is centrally symmetric about o, it can be parameterized so that γ(t+1/2)=2o-γ(t). Its signed Euclidean boundary distance satisfies ρ_γ(2o-z)=ρ_γ(z). Consequently, for every δ,

    G_{γ,δ}(t+1/2)=G_{γ,δ}(t).

If G has a zero, we already have a square; otherwise it is a nonzero loop that repeats twice, so its winding is **even**. Hugelmeyer's odd-wrapping lemma then proves existence. This works for arbitrarily irregular, wildly non-star-shaped centrally symmetric Jordan curves. It is an alternative proof of an already-known special case, not a claimed original square-peg theorem.

More generally, if a nonzero target loop admits a pair-preserving half-turn repetition or an appropriate symmetry-based homotopy, it has even winding. This is a promising source of cancellation mechanisms more general than being confined to one sign quadrant.

## An exact nonzero-even-winding example

For the (centrally symmetric) ellipse β(t)=(3cos t,sin t), fix δ=1/4, and use defining function f(x,y)=x²/9+y²-1. Its square-completion components are

    f(c)=(52+24cos(2t)+56sin(2t))/9,
    f(d)=(52-24cos(2t)+56sin(2t))/9.

Under invertible target coordinates U=(f(c)+f(d))/2, V=(f(c)-f(d))/2,

    U=(52+56sin(2t))/9,
    V=(8/3)cos(2t).

The target traces a nondegenerate ellipse about (52/9,0) twice. Since 52<56, it encloses (0,0). The (U,V) ellipse winds clockwise twice, while the linear change (U,V)→(f(c),f(d)) has negative determinant; thus **wind(G)=+2**, rigorously, with no target zeros. Its exact minimum squared target norm is 32/81. This explicitly shows why insisting on zero winding, rather than any even winding, is unnecessarily restrictive.

It also provides a perturbation neighborhood. At completed corners, |c|,|d|≤9. Along a segment to any nearest ellipse boundary point, |∇f|≤18, so the **signed Euclidean distance** target loop has norm at least (4sqrt2/9)/18=2sqrt2/81. Under uniform parameterwise perturbation e of the Jordan curve, matching orientations ensure the signed distances at any fixed spatial point differ by at most 3e: if signs differ, the original point lies at most e from the original boundary, and the perturbed boundary is Hausdorff-close by at most e; if signs agree the difference is ≤e. Each completed corner moves ≤(1+sqrt2)e. Therefore

    ||G_signed,γ-G_signed,β||∞ ≤ sqrt2(4+sqrt2)e.

For e=1/250=0.004 this is <0.030628 <2sqrt2/81≈0.034919. Thus every Jordan parametrization within **0.004** of this ellipse also has an inscribed square by a robust **degree +2** certificate. It does not require any quadrant to be empty. These constants were conservatively chosen, not optimized.

## What remains open and how to pursue it

These methods all rely on finding a **single** well-controlled chord family whose target winding is even. Arbitrary Jordan curves can have deep inward fjords, no continuous radial opposite-pair field, and configurations for which the convex-hull support inequality fails. Central symmetry also cannot be assumed or established by an arbitrary homotopy without crossing target zeros. The unrestricted Square Peg Conjecture therefore remains open.

The possible more general geometric target is a *pairing of sign-crossing episodes* in the completed-square map, possibly via a curve-dependent involution or via a continuous family of support-line certificates. The half-turn symmetry argument demonstrates exactly how odd winding can be excluded **without** forcing zero winding. Proving a comparable parity constraint for arbitrary Jordan curves would be a genuinely new theorem.

Source: Cole Hugelmeyer, **Inscribed Squares and Relation Avoiding Paths** (2023), https://arxiv.org/abs/2301.01340 (bad-wrapping lemma).