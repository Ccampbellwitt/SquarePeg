# R4 — Audit of existing constraints against the connected collapse obstruction

2026-12-14. PAPER LEVEL. Reuses the actual C4 constraint ledger, the good-scale bounded-turning proof, MovingCurveExtraction.lean, and the conformal/nesting sources. No claim that their conjunction already proves the conjecture. ROOT OPEN.

## 1. Directly compatible constraints

K05 is exactly the user's fourth-power parameter: T({A,B})=((A+B)/2,((A-B)/2)^4) is injective on original unordered chords under no-square. The two diagonals of any R4 square have the same T value on its interior level. Thus a positive-radius level square tending to Gamma gives a collision of T on Gamma and is impossible under the assumption. K05 and the R4 polynomial parameter are two descriptions of the same square-specific exclusion, not independent contradictions.

K06 makes this quantitative. Let F be the Riemann map extending homeomorphically to the closed disk, Gamma_s=F(s S^1), and epsilon(s)=max_{|z|=1}|F(sz)-F(z)|. Then epsilon(s)->0. On every balanced square of radius r on Gamma_s, its side is sqrt(2)r and max original-boundary distance of its four vertices is <=epsilon(s). For each fixed r0>0, square-freeness implies
    r>=r0 => mu_Gamma(sqrt(2) r0)<=epsilon(s).
Consequently no such protected square can occur at sufficiently high s. The existing MovingCurveExtraction theorem supplies exactly the converse conditional limit transfer, given noncollapse and convergent parameters. Neither gives a uniform lower bound on r. K03 additionally says Gamma has zero area; small area of the conformal collar does not exclude a zero-dimensional or thin balance relation.

## 2. Direct transfer of the earlier bounded-turning obstruction to the SAME R4 collapse end

Take the central-side component and actual boundary endpoint P from r4-nested-cap-bridge-interface.md. Along a positive-radius sequence converging to this endpoint, all four genuine level vertices P_j converge to P and their common conformal level parameter s tends to 1. Their four arguments under the conformal inverse converge to the argument of P, by the closed-disk homeomorphism. Choose their order in one short parameter interval around that argument, without assuming geometric square order.

Use the exact combinatorial observation from good-scale-window-noncollapse.md: among four square vertices in ANY linear order there is a contiguous block whose endpoints are geometrically adjacent and which contains a diagonally opposite pair. If the first and last are adjacent use all four; otherwise they are opposite and the first three have adjacent endpoints and contain the opposite second and third. Therefore the genuine level subarc I_s determined by that block satisfies
    diam(I_s) >= 2r,
    |end(I_s)-start(I_s)| = sqrt(2)r,
    diam(I_s)/|end(I_s)-start(I_s)| >= sqrt(2).
Both the parameter span and the physical diameter of this subarc tend to zero along the collapse sequence (uniform continuity of F on the closed disk).

Hence a necessary condition at EVERY actual R4 boundary collapse end is the existence of arbitrarily small interior-level arcs violating every local uniform bounded-turning estimate with constant K<sqrt(2). In particular if such a uniform estimate holds for conformal levels in a neighborhood of an endpoint, the bridge cannot end there. If it holds locally at every boundary point, the central-to-boundary bridge theorem contradicts square-freeness and proves square existence. This is a conditional sufficient criterion, not an assertion that arbitrary Jordan curves satisfy it or that it is a new literature class. It does not require graph flatness, rectifiability, or a positive lower radius. It uses the prior contiguous-block proof directly on actual conformal level arcs rather than on polygonal interpolants.

For the corresponding arc I on the ORIGINAL Gamma obtained by radial conformal projection, with epsilon(s) as above (or its local maximum on the arc),
    diam(I) >= 2r-2epsilon(s),
    |end(I)-start(I)| <= sqrt(2)r+2epsilon(s).
If that original arc has turning ratio <=K<sqrt(2), combining gives
    (2-sqrt(2)K) r <= 2(K+1)epsilon(s).
In particular along such a sequence it is impossible to have epsilon(s)/r->0. This is a quantitative alternative on the same actual collapse geometry: original short arcs must have large turning, or conformal approximation error must be comparable to the pin radius. A mere bound on the original arcs, without control of the relative level error or uniform turning of the actual levels, is NOT the uniform level hypothesis above.

## 3. Which other constraints are promising, and which do not yet close the proof

K08-K11 (Liouville obstruction, synchronized signed-action concentration, paired winding, conformal energy) have the right conformal level framework. The synchronized theorem allows arbitrary prescribed paired depth sequences, including a sequence of R4 levels. Its concentration point, however, is not proved to coincide with P or its selected four vertices; matching depth alone is not spatial localization. Dependencies remain paper-level and external.

K12/K16 (nesting and matched caps) and K13 (two-band exclusion) are useful only under their actual winding and scale hypotheses. The R4 nesting interface gives exact seam occupancy at an aligned cap, but neither forces aligned high-winding stacks at P nor eliminates sequential entry. It gives an upper bound on simultaneous seam contact radius, not a protected lower bound. K07 fixed-scale angular bounds and K14/K15 return costs can constrain a genuine passage at a fixed cutoff, not automatically one shrinking with the bridge.

The strongest next combination is K05/K06 (exact square exclusion), the new central-to-boundary connected degree bridge, and the earlier short-arc turning obstruction above. Seek an actual argument that all possible boundary ends are excluded, either by uniform level turning, by matching the forced high-turning arcs to the old two-band/nested-cap constraints at the same point and scale, or by a protected nonzero-radius collision of T. The ratio sqrt(2) is only a fixed finite lower bound, not high winding or the nonvanishing signed action required by K10. Do not equate these. No global contradiction has been established; topology remains paper-level, existing Lean limit transfer conditional, no extra scalar-only Lean lemma added. Preserve C4 and R4.
