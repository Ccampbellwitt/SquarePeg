# Square Peg Conjecture — Rounds 398–401: Euclidean angular slip, interior witnesses and perpendicular-support screens

**Date:** 20 October 2026. **Status:** Conditional geometric theorems derived from Hugelmeyer's 2023 square-envelope theorem, an explicit computer-assisted global inequality on a star-shaped curve, and an exact rigid-sweep identity. **Not** a proof of the unrestricted conjecture.

## I. No Schoenflies map is needed: angular slip about any interior witness

Let D be a bounded Jordan domain, p any fixed interior point, and let e1,e2:R→Ext(D) be a hypothetical square envelope with p1=e1+J(e2−e1), p2=e2+J(e2−e1) both in Int(D). Put w=e2−e1, so |w|>0 and |w(t)|→0 as t→±∞. Hugelmeyer's Definition 1 asserts that the closed loop consisting of e1 forward, a short connector, e2 backward, a short connector has winding +1 about every p∈D for all sufficiently long truncations.

Both e1,e2 stay outside and are bounded: p1,p2∈D imply |w|=|p2−p1|≤diam D; and e1=p1−Jw. Their distance to ∂D tends to zero, since p1∈D and |p1−e1|=|w|. Hence e1 and e2 approach one another near ∂D and always remain at distance ≥dist(p,∂D)>0 from p. Choose continuous real angular lifts θ1(t)=arg(e1(t)−p), θ2(t)=arg(e2(t)−p). Since |w|→0 at both ends and distances to p are bounded below, exp[i(θ1−θ2)]→1. Continuity forces limits θ1−θ2→2πm± as t→±∞. The connecting segments are negligible angularly at either end. The square-envelope winding condition implies m+−m−=1.

Thus θ1−θ2 passes through an odd multiple of π, where e1 and e2 lie on opposite rays starting at p. Hence **p lies in the segment [e1,e2]**.

**Exterior-side coverage theorem (conditional).** If C=∂D were square-free, every p∈D must lie on some exterior-side segment [e1,e2] of a square with e1,e2 strictly outside D and both opposite completed corners strictly inside D. This uses only the Euclidean polar angle about p and does NOT require star-shapedness or a Schoenflies homeomorphism.

## II. A support-screen sufficient criterion for any Jordan domain

For a unit vector u and an interior p define

    τp(u)=sup{r>0: p+s u lies in D for all 0≤s<r},
    hp(v)=sup{x·v−p·v : x∈D},

with J counterclockwise quarter turn. The first radial exit τp(u)>0 is finite but need not depend continuously on u. Suppose there exists one interior p for which

    hp(−Ju) ≤ τp(u)+τp(−u)   for every unit vector u.     (S)

Then ∂D contains an inscribed square.

Proof: if it were square-free, exterior-side coverage yields exterior endpoints e1=p+αu, e2=p−βu, α>τp(u), β>τp(−u), and inner completed corners c,d∈D. Put s=α+β. Then c·(−Ju)−p·(−Ju)=d·(−Ju)−p·(−Ju)=s, so

    τp(u)+τp(−u)<s≤hp(−Ju)≤τp(u)+τp(−u),

contradiction. No assumption on smoothness, convexity, or star-shapedness.

If D is star-shaped about p, τp=ρp and this is the perpendicular-support inequality from Round 398.

**Corollary:** if B(p,r)⊂D⊂B(p,R) and R≤2r, then τp(u)+τp(−u)≥2r≥R≥hp(−Ju); so any such Jordan domain contains a square. This corollary is a known-kind roundness sufficient condition, not a general proof.

## III. An explicitly certified, nontrivial star-shaped example

Take the radial function (all coefficients exact rationals)

    ρ(θ)=1 −(1/4) cos(5θ) +(7/20) sin(3θ) +(1/5) sin θ −(3/20) cos(4θ).

The crude coefficient bound gives ρ(θ)≥1−(1/4+7/20+1/5+3/20)=1/20>0, so this is a Jordan curve. Its opposite-ray sum is

    L(θ)=ρ(θ)+ρ(θ+π)=2−(3/10)cos(4θ)≥17/10.

But at θ=π/6, ρ=61/40+√3/8≈1.741506>17/10. Hence the earlier **global** test min L≥max ρ fails on this explicit curve.

Set H(θ)=max_φ ρ(φ) sin(θ−φ). This is the support in direction −J uθ. To certify L(θ)>H(θ), verify the two-variable function

    F(θ,φ)=L(θ)−ρ(φ) sin(θ−φ)>0

on the full torus. Our interval program evaluates an N=384 × N=384 grid using mpmath.iv outward interval arithmetic, obtaining minimum grid lower bound 0.11611675369411831. Global derivatives are bounded as

    |∂θF| ≤ 1.2 + 1.95 = 3.15,
    |∂φF| ≤ 3.1 + 1.95 = 5.05.

Every point lies within π/N of a grid point in each angular coordinate, so

    F(θ,φ) ≥ 0.116116753694 − (3.15+5.05)π/384 > 0.04903066 > 0.

A small float-display rounding buffer is harmless relative to the 0.049 margin; the raw values are outward-rounded intervals. This establishes h_D(−Ju)≤L(u) with strict positive margin, thereby **proving the existence of a square without finding or counting one**. This computer-assisted global-inequality check is reproducible but not independently formally verified.

For any further radial perturbation ρ+h with ||h||∞≤0.01, L changes by at most 0.02 and H by at most 0.01, preserving a margin exceeding 0.019. The perturbed radial function remains >0.04. Thus the result holds for arbitrary continuous radial perturbations under 0.01, including infinite-variation functions and highly non-smooth boundaries.

## IV. Why this is not a universal proof

The support condition fails for some ordinary curves known to have inscribed squares—and can fail **at every interior witness**. For the ellipse D={(x,y):x²/9+y²<1}, take any interior p=(x,y). The upward and downward first-exit lengths along the vertical line through p sum to 2 sqrt(1−x²/9)≤2. The two choices u=(0,±1) have support values 3−x and 3+x in their corresponding perpendicular directions. Their maximum is 3+|x|≥3. Hence at least one of these two perpendicular-support inequalities fails, for **every** p∈D. This method is a sufficient *geometric witness test*, not a necessary characterization. The ellipse nevertheless contains inscribed squares. So no theorem asserting a support witness exists for every Jordan domain can hold.

## V. Rigid swept-area transport: an independent global identity

Let a(t),b(t)=a(t)+w(t) be differentiable, and c(t)=a(t)+Jw(t), d(t)=b(t)+Jw(t). The oriented area swept by the segment a→b is

    A_out=∫∫det(∂t(a+sw), ∂s(a+sw))ds dt,

and the oriented area swept by its translated opposite square side is

    A_in=∫∫det(∂t(a+Jw+sw), ∂s(a+Jw+sw))ds dt.

Subtract:

    A_in−A_out =∫det(Jw'(t),w(t))dt
               =−1/2 (|w(t1)|²−|w(t0)|²).

This holds exactly for piecewise-smooth paths and, in particular, for polygonal interpolants of arbitrary continuous square-envelope paths. For an envelope with |w|→0 at both ends, the **relative swept signed area tends to zero**, even if separate area integrals fail to exist due to infinite oscillation. The cancellation is just a rigid geometric identity; it does **not** show an envelope is impossible. It suggests trying a nonfolding or positive-oriented-area geometric condition that would force a strict difference, but such a universal condition has not been established. This theme overlaps with the signed area comparison near the end of Hugelmeyer's conditional spiral argument.

## VI. Next step

Find a topological or geometric obstruction to an exterior-side family crossing *every* interior point (the coverage theorem), without requiring the strong pointwise support inequality at a single center. Alternatively, strengthen the area identity with a true sign estimate for Jordan-admissible square envelopes. Both targets use global geometry rather than four-square enumeration.

Sources: Cole Hugelmeyer, *Inscribed squares and relation avoiding paths*, arXiv:2301.01340 (2023), Definition 1 and Theorem 1, https://arxiv.org/html/2301.01340.

## VII. Current literature cross-check (October 20, 2026)

The relative swept-area identity in Section V is not claimed as a new discovery. It belongs to the family of **conserved area identities for moving squares**, studied in Terence Tao, *An Integration Approach to the Toeplitz Square Peg Problem* (2017), especially his conserved integral of motion (Lemma 3.5).

A related and very recent advance is Lorenzo Valerio, *A Proof of the Area Vanishing Square Peg Conjecture* (arXiv:2610.21076, posted October 15, 2026). Theorem 1.2 proves that four essential simple closed polygonal curves on a cylinder jointly inscribe a square when their alternating integrals ∫y dx vanish. The theorem allows **degenerate** squares, and concerns **four periodic cylinder curves**, not an arbitrary planar Jordan curve. It does not solve Toeplitz's unrestricted conjecture. This reinforces the naturality of a signed-area/symplectic viewpoint without plugging the zero-scale escape gap automatically. See https://arxiv.org/html/2610.21076 and https://arxiv.org/html/2301.01340.