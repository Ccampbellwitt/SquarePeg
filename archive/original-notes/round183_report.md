# Square Peg Conjecture — Round 183

**Date:** October 17, 2026  
**Theme:** Can an area-type invariant prevent square configurations from escaping into the diagonal?  
**Status:** Two elementary exact theorems on continuity of enclosed area under Jordan approximation, a quantitative p-variation bound, and a sharp fixed-area/no-square-scale example. **No unrestricted square-peg result is claimed.**

## 1. Research backdrop and scope

Lorenzo Valerio, *A Proof of the Area Vanishing Square Peg Conjecture*, arXiv:2610.21076 (submitted October 15, 2026), proves a theorem about four simple closed **polygonal** curves on a cylinder: zero alternating sum of their `∫y dx` actions implies a jointly inscribed square. Its proof uses Lagrangian Floer theory. This is a different theorem from the original every-Jordan-curve square peg conjecture. The action in Valerio's theorem should not be casually identified with the single planar Jordan domain's area; we investigate the *simpler necessary analytical question* of area continuity as a diagnostic, not as an extension of Valerio's proof.

The unrestricted Jordan curve problem is still open in the reviewed 2026 status record.

## 2. Fundamental uniform-perturbation estimate

Let `gamma, tilde_gamma: S1 -> R2` be continuous Jordan embeddings with `sup_t |gamma(t)-tilde_gamma(t)| <= δ`. Write `Γ=gamma(S1)`, and `Ω, tildeΩ` for bounded complementary components. For any point `z` whose distance to Γ is > δ, the straight-line homotopy `(1-u) gamma(t)+u tilde_gamma(t)` avoids `z` for every `(u,t)` and therefore preserves the integer winding number. Consequently `z` has the same inside/outside status for both Jordan curves:

```
Ω △ tildeΩ ⊂ N_δ(Γ)
|area(Ω)-area(tildeΩ)| ≤ area(N_δ(Γ)).           (1)
```

Here `△` denotes symmetric difference and `N_δ` is the closed distance-δ neighborhood. The same statement holds if the two parametrizations have different orientations, since closeness outside Γ determines the winding number automatically.

If Γ has two-dimensional Lebesgue measure zero, then `area(N_δ Γ) -> 0` as `δ -> 0` (nested compact sets and continuity of finite Lebesgue measure from above). This proves area continuity for zero-area Jordan boundaries without assuming smoothness or rectifiability.

## 3. Exact converse: positive-area Jordan boundaries

There exist Jordan curves Γ with positive planar Lebesgue measure; see Osgood (1903). Fix such a Γ and a parametrization `gamma`. The Jordan–Schoenflies theorem supplies a plane homeomorphism `h: R² -> R²` with `h(e^{it})=gamma(t)` and `h(D)=Ω`, after choosing orientation consistently.

For `r>0`, define `gamma_r(t)=h(r e^{it})` and `Ω_r=h(D_r)`. Each `gamma_r` is Jordan, and `gamma_r -> gamma` uniformly as `r->1` because `h` is uniformly continuous on a compact annulus.

By continuity of measure for monotone families,

```
lim_(r↑1) area(Ω_r) = area(Ω)
lim_(r↓1) area(Ω_r) = area(cl Ω) = area(Ω)+area(Γ).
```

For the second limit note `∩_(r>1) Ω_r = h(cl D) = cl Ω`. Since `area(Γ)>0`, the two limits differ. Thus area is **not** continuous under uniform Jordan approximation at Γ.

**Theorem 183.1 (area-continuity criterion).** The planar area of the bounded interior, considered as a functional of parametrized Jordan curves in the `C⁰` uniform topology, is continuous at γ **if and only if** its boundary Γ has planar Lebesgue measure zero.

This theorem is an elementary consequence of established Jordan topology and Lebesgue measure; it is not claimed to be new mathematical literature.

The distinction also applies to polygonal approximation limits: choose inner/outer radii `r` whose image-circle boundaries have area zero (all but countably many radii are such: distinct `h(r S1)` are disjoint and lie in a bounded annulus). Approximate those radius-r Jordan curves uniformly by simple polygons; by the already proved zero-boundary-area direction, their enclosed areas approach `area(Ω_r)`. A diagonal selection yields polygonal Jordan approximants to Γ whose enclosed area has the two different limits. This invokes the standard polygonal approximation theorem for Jordan curves.

## 4. Quantitative finite p-variation bound

Let `V=V_p(gamma) = (sup_P ∑ |gamma(t_j)-gamma(t_(j−1))|^p)^(1/p)` be finite for some `1<=p<2`. Fix δ>0. Starting at the first parameter, greedily advance to the first time at distance δ from the current starting point; repeat until reaching the period endpoint. The number `M` of completed departures is at most `V^p/δ^p`, since their endpoint displacements form a subpartition with p-sum `Mδ^p`.

Every image piece lies in a closed ball of radius δ about its starting point. The δ-neighborhood of the full curve is therefore covered by at most `1+V^p/δ^p` balls of radius `2δ`. Thus

```
area(N_δ Γ) ≤ 4π δ² (1+ V^p/δ^p)
             = 4π(δ²+V^p δ^(2−p)).         (2)
```

Combining (1) and (2):

**Theorem 183.2 (quantitative area stability).** If `gamma` has finite p-variation `V` for `1<=p<2`, and `tilde_gamma` is any Jordan curve parametrized within δ of gamma, then

```
|area(tildeΩ)-area(Ω)| ≤ 4π (δ²+V^p δ^(2−p)).
```

The conclusion does not require any variation bound on the approximating curve. In particular, finite p-variation for `p<2` implies Γ has zero planar area and enclosed area is continuous with an explicit `O(δ^(2−p))` estimate for bounded δ.

**Important:** at `p=2`, the displayed estimate no longer decays. The estimate's failure at the threshold is not a proof that every finite-2-variation Jordan curve has an area discontinuity. The recent Li–Pan theorem establishes squares for finite p-variation curves with `p<2` using additional analytical/Floer ingredients; our area bound is much weaker and does not imply square existence.

## 5. Exact test: fixed area does not control square side

For ε in `(0,1]`, consider the boundary of the rectangle `[0,ε]×[0,1/ε]`. Its interior area is identically `1`.

Any square of side `s` lying on the rectangle's boundary has horizontal projection width `s(|cos θ|+|sin θ|)≥s`. Since all four vertices are in a vertical strip of width ε, necessarily `s≤ε`. Conversely, for any `y∈[0,1/ε−ε]`, the four boundary vertices

```
(0,y), (ε,y), (ε,y+ε), (0,y+ε)
```

form an exact square of side ε. Hence

```
area = 1,
maximum inscribed square side = ε -> 0.
```

This is a sharp elementary counterexample to any positive lower bound for inscribed square side depending **only on enclosed area**. The diameters of these rectangles diverge, so their limit is not a compact Jordan curve. This does not obstruct a hypothetical bound involving both area and diameter or further geometric control; no such general lower-bound theorem is asserted here.

The verification script produces exact rational rectangle data and checks the corresponding familiar circle annulus formulas: for the unit circle and δ<1, `area(N_δ Γ)=4πδ`, with interior/exterior radius perturbations yielding areas `π(1±δ)^2`.

## 6. Consequence for our proof strategy

The area-vanishing four-curve theorem cannot be transplanted to arbitrary Jordan limits merely by passing to approximations. Before invoking an action or Floer invariant in a limiting argument, we must establish its own continuity and enough compactness to keep a nondegenerate square from escaping toward the configuration diagonal.

- Enclosed-area convergence alone fails at positive-area Jordan boundaries.
- Even exact enclosed area 1 does not keep the maximum square side from shrinking in families with uncontrolled diameter.
- For finite p-variation `p<2`, an explicit area modulus exists, but a square-size nondegeneration principle does **not** follow from that modulus alone.

**Next step (Round 184):** Analyze a configuration-dependent action *difference* (not the enclosed area by itself), and determine whether cancellation can survive without assuming finite p-variation. The most testable formulation is a discrete, four-curve alternating shoelace action with a bound in terms of a variation norm; then identify precisely which term becomes uncontrolled when `p>=2`. The unrestricted square-peg conjecture remains open.

## References

1. Lorenzo Valerio, *A Proof of the Area Vanishing Square Peg Conjecture*, arXiv:2610.21076 (submitted 2026-10-15). https://arxiv.org/abs/2610.21076
2. William F. Osgood, *A Jordan Curve of Positive Area*, Transactions AMS 4 (1903), 107–112. https://www.jstor.org/stable/1986455
3. The Jordan–Schoenflies theorem (extension of a Jordan parametrization to a plane homeomorphism). https://encyclopediaofmath.org/wiki/Jordan_theorem
4. Xiangfei Li and Yichen Pan, *Rectangular Pegs on Jordan Curves of Finite p-Variation*, arXiv:2609.04918 (2026). https://arxiv.org/abs/2609.04918
5. TheoremDB, *Square peg problem*, record reviewed July 31 2026. https://theoremdb.org/statements/square-peg-problem/

## Reproduction

`python verify183.py` generates `fixed_area_rectangles.csv`, `circle_tube_bounds.csv`, and `fixed_area_no_square_scale_bound.png`. The analytical theorems do not rely on the script.