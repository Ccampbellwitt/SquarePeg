# Living proof roadmap — Square Peg conjecture

Last substantive update: 2026-12-11. This is the maintained dependency tree for proving the full conjecture, not a claim that it is proved. A branch labeled blocked or refuted is retained to prevent repeated attempts at the same invalid implication.

**Goal:** Every continuous injective image of the circle in the plane contains four distinct vertices of a Euclidean square.

**Active objective (C4a):** Prove graph-free narrow-strip rigidity from cancellation-free same-sign crossing banks extracted from chord-closed winding concentration. The endpoint gaps and intervening areas are small in absolute scale, not necessarily relative to the crossing height. Extract protected genuine connector/corridor contacts, stable four-contact degree, or a variation contradiction. Preserve angular-gate and nonconstant area-flux alternatives.

## Proof tree

```text
ROOT  Arbitrary planar Jordan curve
├── R1  Direct approximation / smooth parity
│   ├── Smooth and polygonal existence; compactness transfer [established]
│   ├── Fixed-size square on a subsequence → ROOT solved [established]
│   └── Universal noncollapse [OPEN; blocked by total collision]
├── R2  Regularity and spectral routes
│   ├── Rectifiable / finite p-variation p<2 / Liouville regular
│   │   └── Square existence for these classes [literature]
│   ├── Spectral action and shear identities [conditional / Lean algebra]
│   └── Energy alone excludes shrinkout [FAILED as standalone inference]
├── R3  Global topology / exact rectangle propagation
│   ├── Diagonal parity; endpoint exchange; rectangle extensiveness
│   ├── Finite completion rank [conditional geometry]
│   └── Abstract extensiveness implies iterated reach [FAILED in abstract model]
└── C   Active contradiction route
    ├── C1  Assume no nondegenerate square
    │   ├── Boundary area zero [elementary]
    │   └── Not Liouville regular [literature implication]
    ├── C2  Persistent signed-area / winding concentration
    │   └── Genuine opposite winding strands and nested crosscuts
    │       [paper-level reductions; hypotheses must be checked]
    ├── C3  Geometry of the actual strands and connectors
    │   ├── C3a  Ordered four-ray contacts / phase compactness
    │   ├── C3b  Weighted full-turn vs radial-variation budget
    │   │         [PR 189 recovery included here; conditional paper-level]
    │   ├── Narrow corridor alone forces square [FAILED]
    │   ├── Radial graph extraction from winding alone [FAILED]
    │   └── Fixed completion spiral blocks every connector [FAILED]
    ├── C4  ACTIVE: force protected exact contact geometry [OPEN]
    │   ├── C4a  Sliding reference interval + moving-disk contact degree
    │   │   ├── Closed two-ended channel in a proper subarc [IMPOSSIBLE]
    │   │   ├── Local signed passage degree n²; no seam choice [conditional]
    │   │   ├── Lifted angular gates isolate selected turn [conditional]
    │   │   ├── Low oscillation: extract radial control + opposite witnesses [OPEN]
    │   │   ├── Large oscillation alone forces thin strip [FAILED: corrugated coils]
    │   │   ├── Exact translated graph IVT + robust opposite-monotone degree [conditional]
    │   │   ├── Extract correlated profiles / stable degree box [OPEN]
    │   │   ├── Common-cone gap rigidity and parallel profile compactness [conditional]
    │   │   ├── Dense parallel stack alone forces square [FAILED: perturbed line stacks]
    │   │   ├── Three-corridor connector confinement / signed transfer [conditional]
    │   │   ├── Connectivity alone forces macroscopic return [FAILED]
    │   │   ├── Chord excursion banks and endpoint/area packing [conditional on C2]
    │   │   ├── Relative narrow strips OR exponential chord-layer concentration [conditional]
    │   │   └── ACTIVE: graph-free narrow-strip rigidity / eliminate chord-layer concentration [OPEN]
    │   ├── C4b  Or produce a contact cycle with nonzero index
    │   │         difference across a fixed disjoint witness [OPEN]
    │   └── C4c  Or rule out persistent concentration directly [OPEN]
    ├── C5  Exact square forcing once a C4 certificate is obtained
    │   ├── Graph-free corridor transport + restricted degree [conditional]
    │   ├── Disjoint witness index + compactness [conditional]
    │   └── Vanishing signed-area obstruction → regularity [conditional]
    └── C6  Contradiction to square-freeness [awaits C4]
        └── FINAL  Full Square Peg conjecture proved [NOT REACHED]
```

The tree represents alternative sufficient routes, not a requirement that every branch succeed. C4a and C4b are alternatives; C4c is a fallback if the geometry itself forces cancellation. All reductions on the successful branch must be valid for the same fixed arbitrary curve, with any scale-dependent hypotheses checked. A small exact square on that curve suffices; a square on a shrinking approximant does not.

## Current certificate and next proof obligation

The new [connector transport note](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-10-connector-pocket-transport.md) gives the explicit sufficient condition. Given two genuine vertical corridor strands with separation h>2e and transverse errors at most e, define the exact square completions P,Q and L(U,V)=(U-h,V+U-b). Then |P-L(Q)|<=sqrt(5)e. For a pocket D bounded by a genuine arc and a crosscut sigma and a genuine witness K, it suffices that:

- The inverse target heights V-h and U-b+V-h stay more than 2e and 3e, respectively, inside their actual strand endpoint ranges.
- L(K) joins the inside and outside of D with endpoint clearances exceeding sqrt(5)e.
- L(K) stays farther than sqrt(5)e from sigma.

This forces an exact square of side >=h-2e, without radial monotonicity or a selected contact branch. An alternative is the [moving-disk contact degree](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-10-moving-disk-contact-degree.md): local single-strip isolation gives total contact degree n² (n the signed reference passage count), constant along a moving chart. Opposite genuine interior/exterior fourth-point witnesses force a square without a continuous contact selection or chart seam matching. [Angular gates and translated-graph degree](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-10-angular-gate-translated-graph-degree.md) replace sliding endpoints by lifted turn labels, provided local radial control holds; a derivative-free opposite-monotone contact criterion proves stable squares for translated profiles, including the corrugated winding example. An earlier task is extracting radial control plus opposite witnesses, or a stable four-contact box from actual correlated profiles, not assuming that large oscillation implies reversal or that the alternatives are exhaustive. Two genuine caps closing the same two strands would constitute the entire Jordan curve; this cannot be extracted within a proper shrinking subarc. If an endpoint escapes, track which real boundary or artificial chord it meets. A disjoint witness arc with a nonzero fourth-vertex index difference is an alternative allowing intermediate collapse. The weighted variation alternative must also be addressed, not silently discarded.

## Active signed-bank reduction (2026-12-11)

See [signed-bank narrow-strip extraction](../research/2026-12-11-signed-bank-narrow-strip-extraction.md). A chord-closed winding witness of magnitude N yields at least N genuine same-sign excursions around q, and two proper crossing banks with signed degree N and -N. In either bank the normalized sum of combined endpoint gaps and enclosed strip areas is <=3, hence at least half the consecutive pairs have cost <=6/(N-1). The original concentration gives Omega(R^-2) pairs with O(R^3) combined endpoint gaps and O(R^4) strip area, but h/R can vanish. Under a common cone k<1 square-free narrow-neck rigidity controls cumulative gap budgets and gives conditional parallel limits; a near-parallel disconnected stack may still contain no square. A genuine transverse witness is essential. Under padded thin crosscut hypotheses the new three-contact confinement gives osc q<=10e+2delta and a weighted passage transfer inequality; normalization by total count can erase signed surplus, motivating the excursion selection. The earlier non-atomic-height tangent argument lacked scale control and is not relied on. The next step is graph-free rigidity or a relative scale extraction, not assuming the selected banks are graphs or that small area gives flatness. All topology and analytic compactness remain paper-level.

## Evidence and branch history

| Branch | Existing source / reason for status |
|---|---|
| R1: fixed-size transfer | [Lean approximation bridge](https://github.com/Ccampbellwitt/SquarePeg/blob/main/SquarePeg/Approximation.lean), [limit bridge](https://github.com/Ccampbellwitt/SquarePeg/blob/main/SquarePeg/LimitBridge.lean); uniform noncollapse remains missing. |
| R2: spectral | [Four-point spectral audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-01-spectral-four-point-noncollapse.md), [shear audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-10-spectral-shear-nondegeneration-audit.md); finite energy alone permits boundary excursions. |
| R3: propagation | [Exact completion propagation audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-09-exact-completion-propagation-audit.md); abstract no-composition countermodel is not a planar Jordan counterexample. |
| C1–C2 | [Winding concentration frontier](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/winding-concentration-frontier.md), [paired boundary winding](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/paired-boundary-winding.md), [interleaved extraction](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-05-interleaved-winding-extraction.md). |
| C3a | [Alternating sector contacts](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/alternating-winding-sector-contacts.md), [ordered crosscut phase](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/ordered-crosscut-phase-compactness.md). |
| C3b | [PR 189](https://github.com/Ccampbellwitt/SquarePeg/pull/189), all checks passed but merge was rejected due to conflicts. The complete unique module, note and registry entries are recovered on the current branch with fresh CI required. PR 188 failed Lean on adjacent absolute-value/multiplication tokens. Its distinct seven scalar lemmas and historical pairwise weighted transfer are now recovered with syntax corrections, pending fresh CI and analytic audit. |
| C3 failures | [Four-strand transfer](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/four-strand-transfer.md), [Fermat spiral obstruction](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/fermat-spiral-winding-obstruction.md), [direct completion audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-08-direct-completion-degree-gap-audit.md), [spiral locus escape](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-09-spiral-completion-locus-winding-audit.md). These refute shortcuts, not the conjecture. |
| C4/C5 support | [Compact completion degree](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-05-compact-completion-degree.md), [moving contact degree](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/moving-contact-degree-index.md), [opposite vertex index](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/opposite-vertex-index-certificate.md), [annular contrast](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/annular-contrast-square-degree.md), [three-band coverage](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-06-exact-square-radius-coverage.md). |

External theorem dependencies: Asano–Ike [rectifiable rectangular peg](https://arxiv.org/abs/2412.21057) and [Liouville regularity](https://arxiv.org/abs/2609.11598); Li–Pan [finite p-variation](https://arxiv.org/abs/2609.04918); Schwartz [rectangle trichotomy](https://arxiv.org/abs/1804.00740). These are the literature dependencies recorded in the repository; consult the precise hypotheses of the relevant version before use.

## Maintenance rule

With each substantive research PR, update this same document: keep the root and final goal, state the single active next objective, link the actual new results, identify which prerequisite changed, and record blocked/refuted inferences with the precise scope of their counterexamples. Mark conditional and paper-level deductions separately from full Lean verification. Do not promote an open extraction to a proved node because its scalar supporting identities pass CI. Keep the active path readable; older branches stay as an audit trail. Before attempting new work, consult this roadmap, the result registry, and the linked existing proofs. Do not create repetitive support-only PRs unless they materially serve the active objective.

## Change log

- 2026-12-10: initial full-tree audit synthesis; selected connector-to-square-completion as the active objective. Added graph-free corridor transport, disjoint-witness collapse protection, and local graph continuation as conditional tools; C4 remains open.
- 2026-12-10: corrected the local closed two-cap extraction; added moving-disk contact localization and signed passage degree. The new sliding-strip and witness extraction remains open. Chat-only general capped-channel claims are not promoted to established results.
- 2026-12-10: PR199 merged after all three checks passed. Added conditional angular-gate isolation, translated-graph IVT and robust continuous opposite-monotonicity degree, and explicit corrugated coil / finite-difference obstructions. C4a extraction remains open.

- 2026-12-11: PR200 passed Lean, Python, website and slides and merged. Recovered PR189 unique weighted-transfer files after its merge-conflict rejection; PR188 failed Lean and remains unmerged. Added the signed-bank reduction and scalar/packing certificates. The graph-free relative extraction is the active open goal.

- 2026-12-11: audited PR188 CI logs (parser failure), preserved its distinct historical pairwise weighted transfer and repaired seven scalar declarations on PR201. Height-weighted flux now gives relative endpoint/area bounds or at least half of winding mass in an exponentially thin chord layer. Neither branch forces a square; both remain active extraction obligations.
