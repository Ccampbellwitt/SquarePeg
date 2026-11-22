# Research update: Rounds 18–28 (November 2026)

> **Status:** Research notes, not a proof of the Square Peg conjecture. This is a curated reconstruction of the discussion. Statements labeled *conditional*, *proposed*, or *requires checking* must not be treated as established results. No Lean formalization or independent computational verification is claimed.

## A. Centrally symmetric convex bodies (Rounds 18–24)

Let K be a centrally symmetric planar convex body with nonempty interior, area A, diameter D, and M the supremum of side lengths of squares with all four vertices on ∂K.

**Elementary quantitative bound.** If r_min is the minimum radial distance from the center, continuity and the quarter-turn sign change of r(θ)-r(θ+π/2) give a centered boundary square with side at least √2 r_min. The centered inscribed disk of radius r_min and a tangent support strip of width 2r_min imply A ≤ 2r_min D. Thus

    M ≥ A/(√2 D).

This is a result for the centrally symmetric convex subclass, not arbitrary Jordan curves.

**Circle-based sharp-constant proposal was disproved in the discussion, subject to a centering argument.** The circle gives MD/A = 2√2/π. Consider

    f(θ) = 1 - cos^4(2θ) + (1/10) sin(2θ)
    r_ε(θ) = 1 + ε f(θ).

For sufficiently small ε>0 this is a strictly convex, centrally symmetric polar curve. The centered-square condition r(θ)=r(θ+π/2) forces sin(2θ)=0 and r=1, so M_centered=√2. Its maximum radius is 1+(11/10)ε and

    D = 2(1 + 11ε/10),
    A = π(1 + 5ε/4 + 1691ε²/3200).

**Arithmetic correction:** the average of f² is 1691/3200, not 1401/3200.

The Round 23 argument that *all* inscribed squares are centered for sufficiently small ε uses: (i) opposite-vertex boundary equations; (ii) an invertible 2×2 Jacobian in the center variable at unit-circle squares; (iii) compactness for noncollapsing squares; and (iv) a uniform local graph exclusion for collapsing squares in this C¹-convergent family. This is a proof sketch to audit independently. **Conditional on that centering conclusion**, M=√2 and MD/A < 2√2/π for small ε.

**Generalized family (Round 24):**

    f_{n,t}(θ) = 1 - cos^(2n)(2θ) + t sin(2θ),  n≥2, 0<t<1.
    C_n = binomial(2n,n)/4^n.

For fixed n,t and sufficiently small ε, the centered-square radius is 1. The first-order expansion is

    (M_centered D/A)/(2√2/π)
       = 1 + (2C_n - 1 + t) ε + O(ε²).

This is negative at first order when 0<t<1-2C_n. Replacing M_centered by M depends on proving the all-squares-centered claim uniformly for the chosen fixed n,t. **Do not infer a discontinuity of the maximal square size as t→0 from a small-ε statement whose ε-threshold may depend on t.**

**Computational caution:** Round 20 described polygon sampling, but reproducible code, random seed, polygon dataset and numerical certificates were not preserved in this archive. Treat those numerical claims as unverified and do not cite them as established evidence.

## B. Local square exclusion and collapse (Rounds 25–28)

**Narrow graph lemma.** A graph y=h(x) with Lipschitz constant L<1 cannot contain four vertices of a nondegenerate square: a square has equal horizontal and vertical spans, while the graph gives W_y ≤ L W_x. Rotating coordinates gives the same result for any locally flat graph.

**Two-ray model.** The union of two distinct rays from a common endpoint contains no nondegenerate square. If a corner is a square vertex, the remaining vertices force three collinear points; otherwise two vertices lie on each ray, and the two supporting lines would have to be parallel opposite edges or opposite diagonals meeting at the square center, neither possible for two rays. A positive normalized detector gap for a *fixed* two-ray model is plausible by compactness modulo translations/escape to infinity, but the quantitative argument needs careful proof; do not assume tangent rays alone exclude collapse on a curved arc.

**Pointwise differentiability is insufficient.** A graph can have h'(0)=0 and still contain squares of sizes s_n→0 in disjoint bumps centered at x_n→0, with s_n/x_n→0. The bump interpolation must be constructed explicitly to certify simplicity and the exact square vertices. This does not contradict the uniform C¹ narrow-graph exclusion.

**Minimum strip-width lemma.** Any square of side s and diameter d=√2s has minimum containing strip width s. Therefore for any line L,

    max_i dist(P_i,L) ≥ s/2 = d/(2√2).

Define (using closed balls to avoid boundary ambiguity)

    β_Γ(p,r) = (1/r) inf_lines L sup_{x∈Γ∩closed_B(p,r)} dist(x,L).

If p is a vertex of a square of diameter d, all vertices lie in closed_B(p,d), so

    β_Γ(p,d) ≥ 1/(2√2).

Thus uniform vanishing β at all points and small scales excludes sufficiently small inscribed squares *on that fixed curve*. It does not transfer automatically to arbitrary uniformly converging approximating curves: the relevant square scale can be much smaller than the approximation error.

**Blow-up statement.** Normalize a collapsing square by its diameter and translate one vertex to the origin. A subsequence of the four normalized vertices converges to a genuine nondegenerate square. If the corresponding rescaled curves have a local Hausdorff limit, that limit contains the four limiting vertices. This alone does not force a positive-scale square on the original limiting Jordan curve.

## C. What remains open

The general Square Peg / Toeplitz conjecture for arbitrary Jordan curves remains unresolved. Smooth approximation and compactness fail precisely when selected squares collapse to zero size. A local exclusion result for the limiting curve does **not** automatically control arbitrary smooth approximants.

Potential next tasks:
1. Independently audit the Round 23 all-squares-centered argument and verify exact ε bounds.
2. Implement symbolic tests of the polar family and exact integration, and numerical search for noncentered squares, with reproducible code.
3. Formalize the strip-width and narrow-graph lemmas in Lean, separately from speculative global claims.
4. Define a scale-truncated square count/degree with correct collision-boundary terms; prove (rather than assume) that the boundary cannot absorb the global obstruction.
5. Investigate oscillatory blow-up limits and the mismatch between distance-to-point and square-diameter scales.

## Provenance

Reconstructed from conversation Rounds 18–28 on 2026-11-22. These notes preserve the research trajectory and corrections; they are not peer reviewed, and no claim of solving the general conjecture is made.
