# Living proof roadmap — Square Peg conjecture

Last substantive update: 2026-12-10. This is the maintained dependency tree for proving the full conjecture, not a claim that it is proved. A branch labeled blocked or refuted is retained to prevent repeated attempts at the same invalid implication.

**Goal:** Every continuous injective image of the circle in the plane contains four distinct vertices of a Euclidean square.

**Active objective (C4):** From the genuine nested boundary pockets and paired strands forced by a hypothetical square-free curve, derive a protected corridor transport crossing, or an equivalent nonzero fourth-vertex witness index. Do not merely rederive winding, energy, or contact identities.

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
    │   │         [PR 189, unmerged; paper-level]
    │   ├── Narrow corridor alone forces square [FAILED]
    │   ├── Radial graph extraction from winding alone [FAILED]
    │   └── Fixed completion spiral blocks every connector [FAILED]
    ├── C4  ACTIVE: force protected exact contact geometry [OPEN]
    │   ├── C4a  Extract two long aligned genuine corridors
    │   │         and witness arc with strict pocket/chord margins [OPEN]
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

This forces an exact square of side >=h-2e, without radial monotonicity or a selected contact branch. The **next task is deriving these margins from C2–C3**, not reproving the certificate. If an endpoint escapes, track which real boundary or artificial chord it meets. A disjoint witness arc with a nonzero fourth-vertex index difference is an alternative allowing intermediate collapse. The weighted variation alternative must also be addressed, not silently discarded.

## Evidence and branch history

| Branch | Existing source / reason for status |
|---|---|
| R1: fixed-size transfer | [Lean approximation bridge](https://github.com/Ccampbellwitt/SquarePeg/blob/main/SquarePeg/Approximation.lean), [limit bridge](https://github.com/Ccampbellwitt/SquarePeg/blob/main/SquarePeg/LimitBridge.lean); uniform noncollapse remains missing. |
| R2: spectral | [Four-point spectral audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-01-spectral-four-point-noncollapse.md), [shear audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-10-spectral-shear-nondegeneration-audit.md); finite energy alone permits boundary excursions. |
| R3: propagation | [Exact completion propagation audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-09-exact-completion-propagation-audit.md); abstract no-composition countermodel is not a planar Jordan counterexample. |
| C1–C2 | [Winding concentration frontier](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/winding-concentration-frontier.md), [paired boundary winding](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/paired-boundary-winding.md), [interleaved extraction](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-05-interleaved-winding-extraction.md). |
| C3a | [Alternating sector contacts](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/alternating-winding-sector-contacts.md), [ordered crosscut phase](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/ordered-crosscut-phase-compactness.md). |
| C3b | [PR 189](https://github.com/Ccampbellwitt/SquarePeg/pull/189), all checks passed when audited but merge conflicts; recover unique signed-run budget before relying on it as merged. PR 188 overlaps and had failed Lean. |
| C3 failures | [Four-strand transfer](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/four-strand-transfer.md), [Fermat spiral obstruction](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/fermat-spiral-winding-obstruction.md), [direct completion audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-08-direct-completion-degree-gap-audit.md), [spiral locus escape](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-09-spiral-completion-locus-winding-audit.md). These refute shortcuts, not the conjecture. |
| C4/C5 support | [Compact completion degree](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-05-compact-completion-degree.md), [moving contact degree](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/moving-contact-degree-index.md), [opposite vertex index](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/opposite-vertex-index-certificate.md), [annular contrast](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/annular-contrast-square-degree.md), [three-band coverage](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-06-exact-square-radius-coverage.md). |

External theorem dependencies: Asano–Ike [rectifiable rectangular peg](https://arxiv.org/abs/2412.21057) and [Liouville regularity](https://arxiv.org/abs/2609.11598); Li–Pan [finite p-variation](https://arxiv.org/abs/2609.04918); Schwartz [rectangle trichotomy](https://arxiv.org/abs/1804.00740). These are the literature dependencies recorded in the repository; consult the precise hypotheses of the relevant version before use.

## Maintenance rule

With each substantive research PR, update this same document: keep the root and final goal, state the single active next objective, link the actual new results, identify which prerequisite changed, and record blocked/refuted inferences with the precise scope of their counterexamples. Mark conditional and paper-level deductions separately from full Lean verification. Do not promote an open extraction to a proved node because its scalar supporting identities pass CI. Keep the active path readable; older branches stay as an audit trail. Before attempting new work, consult this roadmap, the result registry, and the linked existing proofs. Do not create repetitive support-only PRs unless they materially serve the active objective.

## Change log

- 2026-12-10: initial full-tree audit synthesis; selected connector-to-square-completion as the active objective. Added graph-free corridor transport, disjoint-witness collapse protection, and local graph continuation as conditional tools; C4 remains open.
