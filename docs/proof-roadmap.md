# Living proof roadmap — Square Peg conjecture

Last substantive update: 2026-12-13. This is the maintained dependency tree for proving the full conjecture, not a claim that it is proved. A branch labeled blocked or refuted is retained to prevent repeated attempts at the same invalid implication.

**Goal:** Every continuous injective image of the circle in the plane contains four distinct vertices of a Euclidean square.

**Active objective (C4, fixed):** From persistent genuine paired winding on the same hypothetical square-free Jordan curve, force protected exact fourth contact (C4a/C4b) or a scale-sensitive contradiction to concentration (C4c). Focus on genuine connector/turnaround geometry and restricted degree with no artificial endpoint escape. Do not substitute another conditional sufficient certificate for this missing implication. See the audited consolidation below.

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
    │   │   ├── Adaptive three-chord selection bypasses layer obstruction [paper-level]
    │   │   ├── Bounded-aspect banks; opposite passage and common continuum [paper-level]
    │   │   ├── Nested shear propagation and quantitative witnesses [paper-level]
    │   │   ├── Independent genuine reference passages [EXTRACTION OPEN]
    │   │   ├── Protected periodic four-contact via Valerio theorem [conditional]
    │   │   ├── Quantitative area discrepancy vs fixed-size completion clearance [conditional]
    │   │   ├── Two-band logarithmic outward transfer; broad inner reference [conditional]
    │   │   ├── Mixed radial/angular contact boxes; padded fast rebound exclusion [conditional]
    │   │   ├── Concentric winding from fixed hollow concentration [FAILED]
    │   │   ├── Oblique turnaround, including arbitrarily thin affine bands [conditional]
    │   │   ├── Connected paired return alone forces contact [FAILED: two affine arms]
    │   │   ├── Thin-strip support witnesses; repeated-label periodic seam [conditional]
    │   │   ├── Ordered crosscut Hausdorff clustering and protected degree transfer [paper-level conditional]
    │   │   ├── Same-side cusp + separated wound references + slow outer ray alone [FAILED: local obstruction]
    │   │   └── ACTIVE: genuine global connectors force protected contact or winding budget [OPEN]
    │   ├── C4b  Or produce a contact cycle with nonzero index
    │   │         difference across a fixed disjoint witness [OPEN]
    │   └── C4c  Or rule out persistent concentration directly [OPEN]
    │       ├── Persistent affine spiral detours on fixed curve [excluded conditionally]
    │       ├── Nearby-band separation [conditional]
    │       ├── Nonlinear continuous phase rank; inverse-power spirals [conditional/local]
    │       ├── Rank-failure classification: affine / shifted logarithmic [paper-level]
    │       ├── Rate-free distributed radial-graph band extraction [conditional]
    │       ├── Local turnaround and two-sided labyrinth alone [FAILED]
    │       ├── Fixed-size marginal signed degree implies joint contact [FAILED]
    │       └── ACTIVE: arbitrary genuine winding to protected contact or distributed bands [OPEN]
    ├── C5  Exact square forcing once a C4 certificate is obtained
    │   ├── Graph-free corridor transport + restricted degree [conditional]
    │   ├── Protected periodic seam + area balance + genuine contact exclusion [conditional]
    │   ├── Disjoint witness index + compactness [conditional]
    │   └── Vanishing signed-area obstruction → regularity [conditional]
    └── C6  Contradiction to square-freeness [awaits C4]
        └── FINAL  Full Square Peg conjecture proved [NOT REACHED]
```

The tree represents alternative sufficient routes, not a requirement that every branch succeed. C4a and C4b are alternatives; C4c is a fallback if the geometry itself forces cancellation. All reductions on the successful branch must be valid for the same fixed arbitrary curve, with any scale-dependent hypotheses checked. A small exact square on that curve suffices; a square on a shrinking approximant does not.

## 2026-12-12 — Local returns and the remaining global step

[Oblique turnaround](../research/2026-12-12-oblique-turnaround.md) removes the thickness restriction in PR203 §5. A single exact arm traps shallow continuations within phase 50000/k² at pitch scale. The six-variable argument also permits small phase errors and radial backtracking. Only the [radius and tangent algebra](../SquarePeg/ObliquePhase.lean) is Lean-verified. The final counting argument gives repeated crossings when distributed extraction fails in separated proper windows. Their lift separation gives no planar clearance.

[Connected return obstruction](../research/2026-12-12-connected-return.md) shows why the phase bound cannot alone close C4. Two affine arms sharing a tip can have persistent opposite winding and vanishing strip area while their union is square-free. This paper-level counterexample leaves the exterior continuations unspecified. The active task is to use those genuine continuations on the same fixed curve to force protected contact or a winding budget contradiction. Iterating the local phase estimate lacks reference coverage and starting-face error control. C4 and ROOT remain open.

## C4 update from paired mass to signed returns (2026-12-12)

**C4 remains open.** The [endpoint grid](../research/2026-12-12-chord-grid.md) now connects the [paired winding mass estimate](../research/paired-boundary-winding.md) directly to the comparable-band analysis. For both genuine flanks at one common center, potentially at different scales, either a passage in [b, 3b/2] has angular oscillation at least K or the signed sum assigned to crossings of [b, 6b/5] has magnitude at least 3πK in the common orientation. Here b = 4R²(5/6)^j and K = c/(300 b (j+1)²). Returns through the unresolved inner disk cost only a bounded signed increment each. This uses integrated common mass c, not merely high index at one point.

The angular case feeds the adaptive grid with depth proportional to 1/((j+1)√(b log(S/b))). This gives many adaptive crossings or an exponentially thin wound passage with small fourth-contact clearance. The signed alternative retains cancellations but can include contributions from adjacent cells. The earlier question of extracting c/b oscillation without a return alternative is still open.

* [Folded returns](../research/2026-12-12-folded-return.md) extend both ends of the PR206 example by any finite number of nearly coincident affine passages while keeping the local arc square-free. Counting crossings alone cannot exclude this.
* [Phase separation](../research/2026-12-12-phase-spread.md) strengthens the polynomial estimate for exact affine arms. Before escape, one edge interval needs order (kh)^(1/4) crossings with separated lifted phase ranges. The folds above can occupy just two phase bins. This is an escape constraint, with no known contradiction for genuinely separated returns.
* [Steep angular tangents](../research/2026-12-12-steep-tangent.md) give protected squares from a strict peak or valley of a continuous rescaled limit in the dense additive family. The category argument concerns profiles only.

* [Peak and valley estimate](../research/2026-12-12-superlog-peak.md) bounds every reversal of a square-avoiding continuous additive limit on a compact interior interval by O(W log(e/W)) at width W. Balanced subdivision then gives finite p-variation for every p > 1 on that interval. This is a bound on the limiting profile only.

[ChordGrid.lean](../SquarePeg/ChordGrid.lean) verifies weighted selection from a finite budget, summability and supporting scalar bounds, including the peak correction and single-point variation estimate. The input reduction, planar topology, integration and contact arguments are paper-level. The next task is to use the signed return terms or the thin passage on the actual curve. Neither family of models is known to exhaust these cases.

## C4 update on edge excursions and rough profiles (2026-12-12)

**Still open.** Two paper-level results narrow the return alternatives.

* [Restricted degree on excursions](../research/2026-12-12-cluster-degree.md) forces at least order (kh)^(1/4) genuine crossings of one of the two edge intervals along each exact-arm continuation when kh/(1 + log(1/R))² diverges. The argument keeps earlier returns by summing signed degrees on triples of middle segments. Ignoring them would lose possible contributions after restricting by phase sign. Same-side bounces count, so this result does not replace the logarithmic bound on middle crossings.
* [Rough additive profiles](../research/2026-12-12-rough-rank.md) allow a nonconstant continuous angular modulation differentiable on any set of positive measure, or constant on a subinterval. Dense genuine approximating passages then give an exact square. A nonzero derivative uses a radial diagonal and a determinant test. Zero derivatives use a steep secant and a midpoint target. Both arguments protect the square before passage approximation.

[RoughReturn.lean](../SquarePeg/RoughReturn.lean) verifies the expanded determinant, coefficient obstruction, midpoint estimate, tuning, perturbation bound, discrete threshold change and scalar budget. The excursion decomposition, degree invariance, measure arguments and extraction remain paper-level.

**Next obligation.** Obtain the reference structure from paired winding or contradict the necessary returns. No upper bound on edge excursions follows from the lower bound, and many crossings need not give dense limiting levels. Even in the additive model the tests leave continuous profiles with no plateau and finite derivative only on a null set.

## C4 update on repeated returns and local square forcing (2026-12-12)

**C4 remains open.** The following two advances at paper level address different branches of the return problem.

* [Two-sided returns](../research/2026-12-12-phase-returns.md) sharpen the retreat conclusion below. If kh divided by (1 + log(1/R))² diverges for an exact affine arm, then before the first exit on either side its genuine external continuation must traverse the same middle band at least floor(log base 4096 of (kh/10⁷)) times. This applies separately to the two external paths in PR206 even when they dip into the core. Controlling only the last crossing would miss phase errors from earlier visits. The proof controls three overlapping radial ranges in each episode.
* [Local square forcing](../research/2026-12-12-corrugated-rank.md) rules out the sinusoidal high-return example of the adaptive grid as a square-free model. More generally, dense genuine passages approximating regular C² level arcs give protected contact when the complex second-derivative ratio varies along one level. For a closed regular annular family, failure throughout forces concentric circles. The open-chart classification uses C⁴ regularity. These are restrictions on smooth limits, with no compactness theorem yielding such limits yet.

[ReturnRank.lean](../SquarePeg/ReturnRank.lean) covers the phase numerator, quantitative box bounds, sign arithmetic, recovery of four levels, the centered determinant and mixed-derivative polynomial identities. The analytic, degree and extraction arguments are outside these checks.

**Remaining objective.** Use the original paired winding to obtain a contradiction for uncontrolled returns or protected fourth contact. The count is a lower bound, and even many crossings do not by themselves supply a dense smooth family. The signed-area to comparable-band step remains open.

## C4 continuation and clearance (2026-12-12)

**C4 remains open.** Three paper arguments sharpen the constraints on one fixed hypothetical square-free Jordan curve.

* [Outward continuation](../research/2026-12-12-outward-cascade.md) pays for the logarithmic doubling cost even for exponentially thin affine arms. Both external continuations of the shared-tip example from [PR206](https://github.com/Ccampbellwitt/SquarePeg/pull/206) must return nearly to the tip in squared radius and unwind almost all of the arm's angular advance. This leaves the possibility of further returns. The reverse passage has only a full-turn phase bound, insufficient to reuse the quadratic phase estimate.
* [Adaptive radial grid](../research/2026-12-12-adaptive-grid.md) accounts for passages that oscillate on both sides of a grid vertex by overlapping consecutive crossings. Under the high-winding hypothesis in §5, either the grid records at least H/(12π) transitions or a single exponentially thin passage retains H/10 angular oscillation. The earlier loss proportional to the return count times the local angular threshold is avoided.
* [Outward completion sweep](../research/2026-12-12-slit-sweep.md) uses two choices of missing vertex to select a connected family of completions lying radially beyond genuine contacts. The clearance bound gains a factor of order 1/H for a passage of angular oscillation H, including hollow passages with no bound on returns. Combined with the grid's thin alternative, it gives clearance at side cutoff √b/2 of order at most √b · 4^(−n)/H. No matching lower bound at shrinking side lengths is known.

[WindingSweep.lean](../SquarePeg/WindingSweep.lean) verifies nine supporting declarations covering reconstruction, root uniqueness, packing induction, clearance arithmetic, grid accounting and continuation margins. The pinned build passed and the axiom audit found only `propext`, `Classical.choice` and `Quot.sound`. The degree, topology and extraction arguments remain paper-level.

**Remaining objective.** Force a genuine fourth contact or contradict concentration from the original signed-area defect. Neither the comparable-band input nor control of the high-return alternative follows from these estimates. Repeated returns can invalidate a phase induction started at an artificial endpoint.

## C4 update (2026-12-12)

**C4 remains open.** The following paper-level results use genuine passages on the same curve. The Lean modules cover selected arithmetic and logical deductions. Brouwer degree, existence of the input passages and the full geometric implications remain outside those modules.

* **C4a.** The [single-arm argument](../research/2026-12-12-collar-trap.md) uses two positive radial increments of order h. It removes the old requirement that kh² be large for PR203's hollow cap. The [small-gap argument](../research/2026-12-12-micro-cap.md) covers every positive phase gap below 2π for the stated affine arms and shallow caps, including curved caps. General winding supplies no known h² phase accuracy. See [CollarTrap](../SquarePeg/CollarTrap.lean).
* **C4b.** A [last-hit degree argument](../research/2026-12-12-common-root.md) compares two inner continuations at the same outer point even in a hollow collar. Opposite projections force outer winding. The example output width 7e at separation 8e fails the nearby-band test. See [CommonRoot](../SquarePeg/CommonRoot.lean).
* **C4c.** [Repeated crossings](../research/2026-12-12-crossing-cost.md) quantify the radial cost of backtracking in separated windows. [Multiscale concentration](../research/2026-12-12-concentration.md) bounds discarded winding through many resolutions. With bounded returns and angular range at least c/b, a passage survives in exponentially small relative width, forcing small fourth-contact clearance on every ray. Clearance tending to zero with side length does not yield a nondegenerate limit. See [ConcentrationBudget](../SquarePeg/ConcentrationBudget.lean).

Local verification on Lean 4.20.0 with the pinned Mathlib succeeded for `lake build SquarePeg.CollarTrap SquarePeg.CommonRoot SquarePeg.ConcentrationBudget`. All twelve new declarations report only `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`.

**Overlap with [PR206](https://github.com/Ccampbellwitt/SquarePeg/pull/206).** That branch already gives the oblique two-increment construction and a repeated-crossing argument. Its [connected return](https://github.com/Ccampbellwitt/SquarePeg/blob/257751772c9847dacc6f3db96ceac8660f07be84/research/2026-12-12-connected-return.md) has a shared tip, so the positive-gap cap result here does not apply. The distinct gains here include the microscopic cap proof, the inward reach of the collar, the common last-hit test, and iteration with radial returns.

**Next obligation.** Derive protected contact or a contradiction from the actual paired winding. The estimates leave uncontrolled repeated returns and hollow thin layers. In particular the single-band input c/b still needs justification from the signed-area defect. Do not infer confined winding by telescoping first hits across radial returns.

## Connector continuation audit (2026-12-11)

[Connector continuation audit](../research/2026-12-11-connector-continuation-audit.md): ordered crosscut Hausdorff clustering and exact protected degree transfer are paper-level; the simple limiting arc and its nonzero local degree remain extraction hypotheses. A single affine wound spiral plus a narrow genuine same-side cusp and slow outer ray can be square-free as a disconnected local set; global connectors are indispensable. New connected three-contact degree theorem transfers deep inner angular oscillation H to ANY genuine outer radial crossing with W >= min(Theta-3pi,H-pi-2arcsin(tau)), using one narrow reference, arbitrary backtracking and no selected solution branch. It supplies the second outward reference when the inner passage is sufficiently deep and confined; hollow winding does not supply that passage automatically. Supporting scalar algebra is in ConnectorContinuationAudit.lean. Prior chat-only flux, phase and gate estimates with unverified hypotheses are not promoted. The fixed C4 target remains global extraction from genuine paired winding on one curve, followed by C5/C6 and the full conjecture. The next proof attempt must use global connectors or exclude hollow concentration, not assume deep access or a stable limiting square.

## Latest audited progress and fixed next obligation

[Global winding, phase rank and rate-free extraction](../research/2026-12-11-phase-rank-global-winding.md) now excludes persistent affine spiral detours on a fixed hypothetical square-free curve. Nearby bands can be separated with logarithmic angular loss. Continuous phase rank produces exact local squares on nonlinear radial arms (including inverse-power spirals); failure of rank in a strictly monotone continuous limit gives local affine or shifted-logarithmic rigidity. Partitioning two fixed radial windows removes any convergence-rate requirement: a nonconstant continuous limiting phase with K/log²(1/R) tending to infinity gives a contradiction under the radial graph and radial coverage hypotheses. These are paper-level arguments with scalar Lean certificates. Same-endpoint localized length divergence and marginal signed-degree transport are rigorously weaker than the needed global contact claim; local square-free detours and the acute-cone example explain why. Prior chat-only estimates not used here remain unaudited rather than marked proved.

**Next:** derive distributed confined passages (or a protected exact-contact configuration) from the original genuine paired winding itself, including arbitrarily rapid radial backtracking and exceptionally thin layers. Neither normalized profile convergence nor radial graph structure may be assumed. If this implication holds, the existing C5/C6 bridges yield the full conjecture. It has not been proved.

## Current certificate and next proof obligation

The new [connector transport note](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-10-connector-pocket-transport.md) gives the explicit sufficient condition. Given two genuine vertical corridor strands with separation h>2e and transverse errors at most e, define the exact square completions P,Q and L(U,V)=(U-h,V+U-b). Then |P-L(Q)|<=sqrt(5)e. For a pocket D bounded by a genuine arc and a crosscut sigma and a genuine witness K, it suffices that:

- The inverse target heights V-h and U-b+V-h stay more than 2e and 3e, respectively, inside their actual strand endpoint ranges.
- L(K) joins the inside and outside of D with endpoint clearances exceeding sqrt(5)e.
- L(K) stays farther than sqrt(5)e from sigma.

This forces an exact square of side >=h-2e, without radial monotonicity or a selected contact branch. An alternative is the [moving-disk contact degree](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-10-moving-disk-contact-degree.md): local single-strip isolation gives total contact degree n² (n the signed reference passage count), constant along a moving chart. Opposite genuine interior/exterior fourth-point witnesses force a square without a continuous contact selection or chart seam matching. [Angular gates and translated-graph degree](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-10-angular-gate-translated-graph-degree.md) replace sliding endpoints by lifted turn labels, provided local radial control holds; a derivative-free opposite-monotone contact criterion proves stable squares for translated profiles, including the corrugated winding example. An earlier task is extracting radial control plus opposite witnesses, or a stable four-contact box from actual correlated profiles, not assuming that large oscillation implies reversal or that the alternatives are exhaustive. Two genuine caps closing the same two strands would constitute the entire Jordan curve; this cannot be extracted within a proper shrinking subarc. If an endpoint escapes, track which real boundary or artificial chord it meets. A disjoint witness arc with a nonzero fourth-vertex index difference is an alternative allowing intermediate collapse. The weighted variation alternative must also be addressed, not silently discarded.

## Active signed-bank reduction (2026-12-11)

See [signed-bank narrow-strip extraction](../research/2026-12-11-signed-bank-narrow-strip-extraction.md). A chord-closed winding witness of magnitude N yields at least N genuine same-sign excursions around q, and two proper crossing banks with signed degree N and -N. In either bank the normalized sum of combined endpoint gaps and enclosed strip areas is <=3, hence at least half the consecutive pairs have cost <=6/(N-1). The original concentration gives Omega(R^-2) pairs with O(R^3) combined endpoint gaps and O(R^4) strip area, but h/R can vanish. Under a common cone k<1 square-free narrow-neck rigidity controls cumulative gap budgets and gives conditional parallel limits; a near-parallel disconnected stack may still contain no square. A genuine transverse witness is essential. Under padded thin crosscut hypotheses the new three-contact confinement gives osc q<=10e+2delta and a weighted passage transfer inequality; normalization by total count can erase signed surplus, motivating the excursion selection. The earlier non-atomic-height tangent argument lacked scale control and is not relied on. Adaptive three-chord selection now supplies relative extraction; the next step is guarded area comparison or genuine reference-passage extraction, not assuming the selected banks are graphs or that small area gives flatness. All topology and analytic compactness remain paper-level.

## Current fourth-contact bridge (2026-12-11)

[Protected periodic four-contact research](../research/2026-12-11-protected-periodic-four-contact.md) consolidates the three-chord integral bound, bounded-aspect crossing banks, opposite passages, finite-2-variation reduction, protected shear witnesses and independent reference passages. The quantitative exterior and interior clearances are established under nested-pocket hypotheses, but finding the compatible reference passages is open. The alternate route uses [Valerio, arXiv:2610.21076v2, Theorem 1.2](https://arxiv.org/abs/2610.21076), for four essential polygonal cylinder loops with zero alternating area. A guarded periodic seam gives exact genuine square contacts when the area sign is inverted. More strongly, if delta>=0, t0=delta/L<min(g,G-H), translate only the fourth arc by t0+epsilon and take a limit. Three contacts are genuine and the fourth error <=t0. Thus square-freeness forces delta>=L min(g,G-H,mu_Gamma(d)), where d is the adjacent genuine arc separation. The exact limiting side is >=d>0. No universal clearance rate is asserted; the independent equal-area and area-inversion branches are covered. This cannot be extracted from packing alone (generic near-parallel line stacks). The necessary next proof must exploit genuine paired winding or turning to force that threshold violation, or supply the genuine reference passages. If either is proved for the same fixed square-free Gamma, C5 gives an exact nondegenerate square, contradicts C1, and proves ROOT. Neither is yet established; no full Lean theorem or proof completion is claimed.

## Evidence and branch history

| Branch | Existing source / reason for status |
|---|---|
| R1: fixed-size transfer | [Lean approximation bridge](https://github.com/Ccampbellwitt/SquarePeg/blob/main/SquarePeg/Approximation.lean), [limit bridge](https://github.com/Ccampbellwitt/SquarePeg/blob/main/SquarePeg/LimitBridge.lean); uniform noncollapse remains missing. |
| R2: spectral | [Four-point spectral audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-01-spectral-four-point-noncollapse.md), [shear audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-10-spectral-shear-nondegeneration-audit.md); finite energy alone permits boundary excursions. |
| R3: propagation | [Exact completion propagation audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-09-exact-completion-propagation-audit.md); abstract no-composition countermodel is not a planar Jordan counterexample. |
| C1–C2 | [Winding concentration frontier](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/winding-concentration-frontier.md), [paired boundary winding](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/paired-boundary-winding.md), [interleaved extraction](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-05-interleaved-winding-extraction.md). |
| C3a | [Alternating sector contacts](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/alternating-winding-sector-contacts.md), [ordered crosscut phase](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/ordered-crosscut-phase-compactness.md). |
| C3b | [PR 189](https://github.com/Ccampbellwitt/SquarePeg/pull/189), all checks passed but merge was rejected due to conflicts. The unique module, note and registry entries were recovered in PR201, merged after all checks passed. PR188's distinct seven scalar declarations were repaired and its historical note retained in PR201; both older PRs are closed as superseded. Analytic hypotheses remain conditional. |
| C3 failures | [Four-strand transfer](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/four-strand-transfer.md), [Fermat spiral obstruction](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/fermat-spiral-winding-obstruction.md), [direct completion audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-08-direct-completion-degree-gap-audit.md), [spiral locus escape](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-09-spiral-completion-locus-winding-audit.md). These refute shortcuts, not the conjecture. |
| C4/C5 support | [Compact completion degree](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-05-compact-completion-degree.md), [moving contact degree](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/moving-contact-degree-index.md), [opposite vertex index](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/opposite-vertex-index-certificate.md), [annular contrast](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/annular-contrast-square-degree.md), [three-band coverage](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-06-exact-square-radius-coverage.md). |

External theorem dependencies: Asano–Ike [rectifiable rectangular peg](https://arxiv.org/abs/2412.21057) and [Liouville regularity](https://arxiv.org/abs/2609.11598); Li–Pan [finite p-variation](https://arxiv.org/abs/2609.04918); Schwartz [rectangle trichotomy](https://arxiv.org/abs/1804.00740). These are the literature dependencies recorded in the repository; consult the precise hypotheses of the relevant version before use.

## Maintenance rule

With each substantive research PR, update this same document: keep the root and final goal, state the single active next objective, link the actual new results, identify which prerequisite changed, and record blocked/refuted inferences with the precise scope of their counterexamples. Mark conditional and paper-level deductions separately from full Lean verification. Do not promote an open extraction to a proved node because its scalar supporting identities pass CI. Keep the active path readable; older branches stay as an audit trail. Before attempting every objective, consult current main, this roadmap, the result registry, linked research notes, relevant Lean declarations and failed approaches. If the repository is insufficient, check applicable academic papers and their exact hypotheses; reuse established results alongside project proofs, explicitly identifying external dependencies and testing the actual missing implication. Do not create repetitive support-only PRs unless they materially serve the active objective.

## Change log

- 2026-12-10: initial full-tree audit synthesis; selected connector-to-square-completion as the active objective. Added graph-free corridor transport, disjoint-witness collapse protection, and local graph continuation as conditional tools; C4 remains open.
- 2026-12-10: corrected the local closed two-cap extraction; added moving-disk contact localization and signed passage degree. The new sliding-strip and witness extraction remains open. Chat-only general capped-channel claims are not promoted to established results.
- 2026-12-10: PR199 merged after all three checks passed. Added conditional angular-gate isolation, translated-graph IVT and robust continuous opposite-monotonicity degree, and explicit corrugated coil / finite-difference obstructions. C4a extraction remains open.

- 2026-12-11: PR200 passed Lean, Python, website and slides and merged. Recovered PR189 unique weighted-transfer files after its merge-conflict rejection; PR188 failed Lean and remains unmerged. Added the signed-bank reduction and scalar/packing certificates. The graph-free relative extraction is the active open goal at that point.

- 2026-12-11: audited PR188 CI logs (parser failure), preserved its distinct historical pairwise weighted transfer and repaired seven scalar declarations on PR201. Height-weighted flux now gives relative endpoint/area bounds or at least half of winding mass in an exponentially thin chord layer. Neither branch forces a square; both remain active extraction obligations.

- 2026-12-11: PR201 passed Lean, all Python versions, slides and site build and merged (501d7199). PR188 and PR189 were recovered and closed as superseded. Added the adaptive chord, localization, quadratic winding, protected shear and periodic four-contact audit, with scalar certificates. Active goal is guarded area inversion/near-balance or genuine reference-passage extraction. C5-to-FINAL remains conditional on closing C4.


## Post-202 consolidation — keep C4 fixed

See [audited winding turnaround consolidation](../research/2026-12-11-winding-turnaround-consolidation.md). The conditional radial-transfer recurrence reaches a fixed radius only given initial reference bands with adequate winding and relative width O(1/log(S/a)); the mixed contact boxes require genuine padded angular/radial crossings. A fixed zero-area Jordan curve with shrinking hollow double spirals disproves concentric deep-reference extraction from paired winding and fixed-curve compactness alone, at the specified centers. It is not a square-free Jordan curve. Protected affine turnaround forcing is a model result; arbitrary reference extraction and endpoint escape remain unresolved. A full turn alone may lack padding for arbitrary rotated windows, and the original real-edge argument required large k eta² (superseded by the oblique argument above). No prior chat-only claim of general extraction is promoted.

Next proof obligation: use the actual nested paired strips and their genuine boundary continuations, under square-freeness, to obtain an opposite-side restricted-degree witness path with all three existing contacts genuine and protected, or a scale-sensitive area/winding contradiction. Track every escape and artificial cap. Existing periodic/transfer/contact lemmas are tools, not separate active goals. Only once this implication is proved for the same fixed original curve does C5 give a nondegenerate square and C6 contradict C1, completing ROOT. Lean currently covers scalar algebra, not the general C4 extraction or the full conjecture.

## 2026-12-12 — Annular completion barriers and corrugated phase audit

See [annular-corrugated audit](../research/2026-12-12-annular-corrugated-audit.md) for the recent chat deductions, corrected hypotheses and limitations, and [CorrugatedPhaseAudit.lean](../SquarePeg/CorrugatedPhaseAudit.lean) for supporting scalar identities (module built locally, full CI pending).

* C4a: Matschke Theorem 1.3 gives annular seam caps a positive square-size cutoff. A bank of nonzero winding-label seams implies the clearance budget 2D mu <= b-a. Short seams between distinct lifted labels meet the compact exact completion set; rectangle duality supplies local spanning continua. Global gluing and genuine access remain OPEN.
* C4c: in the annulus with b≤1.1a, completion-free proper radial crossings obey the paper-level detour estimate W+6V>=H-4*pi. This is not a bound on net winding or a contradiction for unrestricted Jordan curves.
* C4a/C4c: the explicit sinusoidal corrugated model has a transverse square; padded genuine passage transfer and quarter-turn residual sign reversal cover additional recurring near-circular profiles. Extraction from actual returns remains OPEN.
* C4a/C4c: the nonconstant fourfold C^2 exact additive winding model has a second-order contact obstruction; sufficiently fine pitch p=o(w^2) permits a protected lattice contact. The ultra-thin obstruction is only local to controlled near-centered configurations. Section 4a gives a separate paper proof for side Θ(w) at any pitch for fixed positive nonconstant C² periodic g, m≥8, w→0 and passage error o(w²). This side can collapse.
* C4a: a protected phase-zero start and sufficient angular reference coverage give a conditional genuine-connector phase bound |h|<=pi*p+O(p^2), via a nonsingular two-contact system and IVT. An interior phase-zero start on the exact arm cannot branch on a Jordan curve. Earlier lifted-bank and nested-cap assertions are recorded as candidates requiring independent audit, not certified facts.

* C4a/C4c: [§5a of the audit](../research/2026-12-12-annular-corrugated-audit.md#5a-continuing-from-either-actual-endpoint-by-shifting-the-three-labels) shifts three labels to cover either genuine endpoint through N turns in either direction, assuming m≥8N, 2πmp≤1 and 4ε+C(Np)²<πp. The approximate passage may backtrack. The phase bound πp+3ε+C(Np)² is a conditional paper result. Lean checks the residual algebra. Folded returns remain possible.

**Next objective (unchanged C4):** work on the actual genuine global continuation at its first exit from a protected region, or derive reference coverage from paired winding on the same fixed curve. Prove a protected contact or a fixed-curve budget contradiction; do not add another conditional model certificate in place of this missing implication. See [Codex handoff](codex-c4-handoff.md). C4 and ROOT remain OPEN.

## 2026-12-12 — Complementary passage from actual winding

[The lifted crossing argument](../research/2026-12-12-lifted-bank.md) addresses the first §2 candidate of the annular audit. At the common winding center, a trimmed genuine flank of angular range H forces a complementary passage with opposite orientation spanning H−2π−2η inside the same radial range. Trading angular width for multiplicity gives ordered close contacts on one pair over a diverging angular mesh, even with uncontrolled radial returns. [Lean](../SquarePeg/LiftedBank.lean) verifies the finite sign count. Planar extraction is paper-level. Lifted strips may overlap after projection and the nested-cap candidate remains unaudited.

C4 and ROOT remain open. The next step is to control genuine excursions **between** ordered contacts or use those excursions for a fourth-contact obstruction. Small summed gaps alone do not give protected passage coverage.

## 2026-12-12 — Fourth completions strictly between turns

[The cyclic degree argument](../research/2026-12-12-turn-barrier.md) compares consecutive labels of a missing contact. For a genuine winding passage of angular range H with 0<a≤r≤b<(1+√2)a it gives a connected lifted set of fourth completions **inside the same band**, of side at least a and angular width arbitrarily close to H−2π. No outer access or smooth reference is assumed. For H≥12π, multiple genuine contacts require displacement at least H/4 before reaching either radial edge in either direction. A separate per-ray budget bounds the sum of visible radial jumps across turns by 2(b−a). These are paper arguments. [Lean](../SquarePeg/TurnBarrier.lean) verifies the reconstruction margin, degree arithmetic and finite jump accounting.

C4 and ROOT remain open. Neither displacement before exit nor endpoint jump size bounds variation inside a return. The next target is to control changes of ray between successive large jumps, or extract a long comparable passage from the signed-return case of the chord grid.

## 2026-12-13 — Net angle at first exit on both flanks

[First exits and moving rays](../research/2026-12-13-net-exit.md) bypass the signed-return alternative **for exit control**. On each genuine flank at the common winding center, a proper radial crossing retains all but 4π of the angular range H. On an interval of width at least H/12, both first radial exits have absolute net angular advance ≥H/8, even for hollow bands with arbitrary radius ratio. Consecutive turns match entire traces in a polar grid, including moving-ray witnesses. Separately, the connected fourth-completion sweep extends to arbitrary ratios unless two genuine contacts π/4 apart in lifted angle have radius ratio >√2. These are paper arguments. [Lean](../SquarePeg/NetExit.lean) checks interval selection, grid stabilization and the exceptional jump inequalities.

C4 and ROOT remain open. The exit signs can agree and matching points need not match passages. The next target is to turn the recurring large changes over π/4 into protected genuine contacts, or force a collision with the completion sweep in the other case. Absolute radial errors still matter near the center.

## 2026-12-13 — Matching genuine passages between prescribed cells

[Passage transfer](../research/2026-12-13-passage-transfer.md) selects disjoint whole angular crossings on each flank at the common center. On a grid of B cells, at least floor(N/(13B³)) of N crossings realize the same sets of cells visited by trimmed subarcs between any two disjoint gate cells. This matches the connecting passage for the π/4 exception of the net-exit argument and transfers angular padding when an initial passage is confined. The topology is paper-level. [Lean](../SquarePeg/PassageTransfer.lean) checks finite signature transfer, the counting budget and endpoint estimates.

C4 and ROOT remain open. The same visited cells need not occur in the same order. Control the actual detour between the two gates or turn a failure of confinement into protected fourth contact. The relative scale of witnesses in the deepest core remains uncontrolled.

## 2026-12-13 — Relative precision on both flanks

[Relative matching and paired caps](../research/2026-12-13-relative-caps.md) selects the common center using an integrable endpoint weight. On each original flank one obtains Ω(W^(1/11)) matched long angular crossings or that many disjoint returns with **both radial legs matched together**. Angular and log-radius errors tend to zero throughout the selected passages, even at the lower stopping scale W⁻³. Absolute net advance to either original first radial exit remains at least πW/8. The geometric extraction is paper-level. [Lean](../SquarePeg/RelativeCaps.lean) verifies the noncrossing graph count, scale floor, separation of stops and pair budget.

C4 and ROOT remain open. In the angular case the eighth-turn jump transfers with relative precision but may lose strictness. In the radial case the two legs belong to the same genuine cap, but the intervening arc can fold. Control that arc or extract a protected contact. The construction avoids the deep core for these passages only.

## 2026-12-13 — Nested caps and paired endpoint access

[Whole nested returns](../research/2026-12-13-nested-caps.md) strengthen the radial alternative of #213. Either a long angular passage survives or nested caps enclose one original flank endpoint. With the paired conformal input the same disks contain the corresponding other endpoint and trap both exterior components until radius δ. The whole caps, including the arcs between the two legs, now have matched gate signatures and separate common first- and last-visit orders. The index and separation proof is paper-level. [Lean](../SquarePeg/NestedCap.lean) verifies the probe windows, comparison alternation and counting budgets.

C4 and ROOT remain open. The next task is to exploit the two genuine continuations trapped at the same endpoint pair. They can still escape through the small base circle. First and last visits do not determine intervening repetitions. The angular alternative still needs a forced fourth contact or a scale contradiction.


## 2026-12-13 — Preserve C4-A and pursue C4-B constraint compatibility

User-directed change of method, not a change of the conjecture or C4 obligation. Preserve the baseline at merged PR #214 (90b717a3cf9ff647175bcbc23715f9798c8444a5) and the [C4-A checkpoint](../research/2026-12-13-c4-a-checkpoint.md), including the post-214 conversational candidates and audit limitations. The [C4-B constraint ledger](../research/2026-12-13-c4-b-constraint-ledger.md) separates elementary necessities, paper-level implications, conditional exclusions, and unverified candidates. Work on one fixed hypothetical square-free curve; do not silently combine incompatible quantifiers or existential choices. New active method: seek incompatibility between global chord-space exclusion and the necessary paired winding/return constraints. In complex coordinates the square-free hypothesis makes the unordered-chord map (m,d^4) injective; this is an elementary reformulation, not a contradiction or claim of novelty. C4-A can be resumed from its checkpoint without losing the previous research. C4 and ROOT remain OPEN. Documentation only; no new Lean proof claimed.

## C4-B — Universal gate component (K28–K30)
[Universal gate component](../research/2026-12-13-c4-b-universal-gate-component.md) strengthens K22–K27. Full segment incidence of the same selected-sign gate has mod-two index 1 throughout the interior and 0 throughout the exterior. Excision over nested finite clopen chain partitions of the compact gate closure yields ONE connected component whose nondegenerate chord segments cover the interior. Its endpoint projection is all Γ, since missing an endpoint would allow continuation of its localized odd index across a boundary neighborhood into the exterior. The component either stays uniformly away from the diagonal, or contains gate chords at every length up to twice a fixed positive interior clearance. Diagonal pairs are limits only, not square configurations. A local graph of Lipschitz constant <sqrt(2)−1 excludes diagonal gate collapse there. These are paper-level relative degree and compactness arguments, not Lean-verified. Next target: combine the global component's simultaneous coverage requirements with genuine winding and exit constraints to force an incompatible separation, explicitly accounting for connections via diagonal limits. C4-A preserved; C4 and ROOT remain OPEN.

## C4-B — Weighted gates and exact triple-contact alternatives (K31–K33)
[Weighted gate argument](../research/2026-12-13-c4-b-weighted-gates.md) uses K02, K06 and K22–K27. Equivariant positive weighting of the signed completion residuals preserves the selected sign σ. For any interior point p and prescribed direction u, either a chord through p parallel to u has both completions on the closed selected side, or the compact selected-side incidence family has a connected subset containing two exact triples: the high-u-projection completion is genuine at one, and the low completion is genuine at the other. The normalized clearance ratio spans [0,1] on this continuum, but the two clearances never vanish together under square-freeness. The fourth point at each triple stays a fixed positive distance from Γ for fixed p. Next: use K10/K12/K15 to exclude the directional branch and one triple type, or separate the two triple types into different incidence components. No such exclusion is yet established. Paper-level, not Lean-verified; C4-A preserved; C4 and ROOT OPEN.

## C4-B — Universal weighted component (K34–K36)
[Universal weighted component](../research/2026-12-13-c4-b-universal-weighted-component.md) combines the global phase, localized incidence parity and weighted-gate constraints. All positive equivariant weights preserve the fixed central phase sector |h|≤π/4, bounded by the two disjoint exact triple-contact faces. There is a single compact connected component K* of its unordered closure supporting weighted gate incidence at EVERY interior point for EVERY continuous antisymmetric weight, with endpoint projection all Γ. For each fixed interior point a connected fiber continuum inside K* supports every weight. Its ordered double cover either is connected, forcing every chord direction, or splits into two sheets, forcing both exact triple-contact faces on one consistently ordered connected sheet. Proof uses local mod-two index, clopen partitions and Hausdorff compactness; no single-valued continuous chord selection claimed. Next task: exclude one direction and separate the two triple faces in the SAME interior fiber using the actual paired winding geometry. Conditional diameter and inscribed-disk tests are recorded but not assumed universally. Paper-level; no Lean verification. C4-A preserved; C4 and ROOT OPEN.

## C4-B — Extremal gate restrictions (K37–K39)
[Diameter and extremal gate argument](../research/2026-12-13-c4-b-extremal-gates.md) strengthens K36: connected ordered cover of a universal fiber implies its endpoint projection is the entire Γ. For selected interior sign, this branch is impossible at every interior p sufficiently close to either endpoint of a global diameter: a chord through p incident to the opposite diameter endpoint must approach the diameter, which has a strictly exterior perpendicular completion under square exclusion. No diameter-line visibility assumption is needed. For either sign, near a diameter endpoint B0 every chord through p has an endpoint within sqrt(2D times the support depth of p) of B0. If the universal component K* does not contain (B0,B0), compactness and K36 force a genuine remote parameter subarc of Γ whose chords incident to B0 stay in the central phase sector and span both exact triple faces. Otherwise the central-sector closure permits arbitrarily short chords near B0; this is not excluded for arbitrary rough curves. The same argument works at the opposite diameter endpoint. Next target: obstruct the extremal remote subarc or diagonal alternative, and establish a valid connection to the actual winding geometry (concentration need not occur at diameter endpoints). Paper-level; no Lean verification. C4-A preserved; C4 and ROOT OPEN.

## C4-B — Boundary-wide remote arcs (K40–K42)
[Boundary-wide gate argument](../research/2026-12-13-c4-b-boundary-wide-gates.md) removes the exposed-point restriction of K39. For every P∈Γ with {P,P}∉K*, each weighting has a genuine gate incident to P in the SAME universal component K*: otherwise localized incidence parity would pass unchanged through a small boundary neighborhood. Clopen separation of the two triple faces in the compact remote endpoint fiber would allow an equivariant positive weighting eliminating all its gates. Hence one actual remote parameter subarc with fixed endpoint P stays in K*, spans both exact triple faces, and after trimming has strict selected-side completions throughout its open interior. Its two completion images are synchronized similarity arcs in the selected complementary domain, quarter-turn related about P, with exact boundary access at opposite ends. The closed diagonal membership set D* partitions the boundary into collapse and remote-arc alternatives; on compact subsets of Γ\D* the remote chords have a uniform noncollapse and fourth-clearance bound. Next target: combine these boundary-wide alternatives with actual K10/K12/K15 winding flanks, accounting for D* and possible discontinuous reference-arc choices. No proof yet that winding excludes either alternative. Paper-level, not Lean-verified. C4-A preserved; C4 and ROOT OPEN.

## C4-B — Coherent exact triple banks along a genuine flank (K43–K45)
[Endpoint index and triple continuation](../research/2026-12-13-c4-b-endpoint-triple-continuation.md) localizes the interior/exterior incidence parity jump to an odd scalar weighted-gate index in the remote endpoint parameter at every boundary point away from D*. This uses a topological Jordan crossing and the relative degree boundary/product formulas; independent audit needed. On each sufficiently short compact genuine flank avoiding D*, continue this index and send opposite weights to infinity: two compact connected exact triple sets each project onto the entire same flank, belong to the universal component, and have uniform noncollapse and fourth-point clearance. Their remote endpoint projections are separated when the flank is sufficiently small compared to that clearance. Along flanks shrinking to a noncollapse point, the remote and genuine completion projections either shrink to points or converge to exact similarity-related genuine subarcs. No continuous selection, winding transfer, or incompatibility is yet proved; longer-flank continua need not join, and D* remains uncontrolled. Paper-level, not Lean-verified. C4-A preserved; C4 and ROOT OPEN.

## C4-B — Global triple winding and side-phase obstruction (K46–K49)
[Global triple winding](../research/2026-12-13-c4-b-global-triple-winding.md) simplifies K44: continue the localized ordered scalar endpoint index directly from h=0 to h=±π/4, all zeros remaining in the fixed central sector. This works on any compact parameter subarc avoiding D*, without infinite weights. If D*=∅, uniform truncation and odd scalar index yield approximating loops of odd cylinder degree near a single connected exact triple continuum T in K*. All three genuine vertex projections of T cover Γ and their cyclic order is constant. For exterior selected sign the missing-point image is a compact connected exterior separator enclosing all Γ and Ω at positive clearance, by the odd chord-direction winding and contraction of a genuine endpoint inside closure Ω. For either sign the two side-completion residual maps must have generator degree zero, using ordered side chords along the approximate essential triple loops. Thus a nonzero side degree would force D*≠∅. These are conditional paper-level consequences of K43, not verified Lean results; T need not contain a loop itself. No proof that the exterior separator is impossible, that side degree is nonzero, or that D* is empty. Next use actual winding K10/K12/K15 to test these global restrictions, and retain the collapse branch. C4-A preserved; C4 and ROOT OPEN.

## C4-B — Exact polygon triple area and missing-vertex winding (K50–K52)
[Exact polygon triple area](../research/2026-12-13-c4-b-exact-polygon-triple-area.md) combines K43/K46/K47 with the square area identity. In the global noncollapse branch D*=∅, isolate the exact triple face away from all collision and missing-vertex sign loss. Sufficiently close parametrized Jordan polygons preserve its odd localized scalar index; generic edge directions make the exact triple locus a finite PL graph, which contains a simple essential cycle by regular-neighborhood retraction of the approximating odd-degree loops. All three genuine vertices now lie EXACTLY on the same polygon, each with degree one, so the missing-vertex path has signed area exactly equal to the polygon interior area. For exterior selected sign the missing loop winds once around the interior and a uniform exterior collar, yet its exterior signed winding integral is zero; hence negative winding has a fixed positive mass. For interior sign the missing loop avoids the boundary collar but has the full interior signed area; hence winding in excess of one has a fixed positive mass. Simple missing-vertex sweeps are excluded in either case. No signed-area convergence assumption on the original rough Γ is used. The missing loop can self-intersect, and the excess may concentrate, so neither sign has been eliminated. Next target: exploit the exact triple relations and K10/K12/K15 to bound the adverse winding or force genuine fourth contact, not another isolated sufficient model. Conditional paper-level topology/degree; no Lean verification. Collapse branch retained; C4-A preserved; C4 and ROOT OPEN.

## C4-B — Signed rotation-intersection obstruction (K53–K55)
[Rotation-intersection degree](../research/2026-12-13-c4-b-rotation-intersection-degree.md) converts K52 adverse winding into nonzero opposite degrees in two disjoint chord-cylinder regions separated by the same essential exact triple loop L. At a generic adverse point q, the degree magnitude k=|w(q)−ind(Γ',q)| requires at least k transverse intersections in each bank of Γ' and its quarter-turn rotation about q, with opposite signed counts. The original missing-vertex map has the same nonzero degrees if q persists away from the limiting missing trace M and Γ, so the two-contact pairs transfer at fixed positive scale to the original curve. A fixed finite triangulation bounds all degrees uniformly on compact regions away from M and Γ; thus either a fixed off-trace adverse point survives or the nonzero adverse mass concentrates into every neighborhood of M. These do not force a square: q is off Γ and the other completion may be off Γ too; M need not have zero area. Next task: obstruct these separated signed intersection banks, or bound the concentration near M, using actual paired winding and square exclusion. Conditional paper-level, not Lean verified. Global collapse branch retained; C4-A preserved; C4 and ROOT OPEN.

## C4-B — Three synchronized similarity-intersection pairs (K56–K58)
[Three similarity banks](../research/2026-12-13-c4-b-three-similarity-banks.md) uses ALL three genuine ordered pairs of the same essential exact polygon triple loop. Each pair traces an embedded essential loop and its corresponding missing-vertex map has opposite degrees of magnitude k=|w−I| on the two sides. Thus at the SAME adverse q the three Jordan similarity curves Γ'−q, −J(Γ'−q), (I+J)^(-1)(Γ'−q) have ≥2k transverse intersections per pair; for almost every q the pairwise sets are disjoint (the polygon triple image is a finite union of segments), giving ≥6k distinct candidate vectors. Alternating crossing signs force ≥k cyclic runs per bank along each curve. All six nonzero degrees transfer simultaneously to the original Γ for stable adverse q away from Γ and M, though transverse multiplicity need not transfer. Adverse mass is bounded by half the minimum of the three polygon pairwise intersection counts. A uniform integrable majorant for any one count near M plus |M|=0 would exclude concentration; neither is established. Next task: use genuine winding to bound fragmentation or prove four-contact incompatibility, not assume pairwise intersections imply common contact. Conditional paper-level, not Lean verified. Global collapse branch retained; C4-A preserved; C4 and ROOT OPEN.

## C4-B — Null-boundary multiplicity localization (K59–K61)
[Null-boundary localization](../research/2026-12-13-c4-b-null-boundary-localization.md) removes the need to assume zero area of the limiting missing trace M for a robust-bank extraction. The two completion maps have equal absolute Jacobians on each polygon edge-product cell. Delete grid cells meeting the original genuine-third-contact set, including the diagonal; their discarded degree mass is bounded by integrated multiplicity near the genuine null-area Γ. Remaining cells have fixed noncontact clearance and eventually lie on fixed sides of the essential polygon triple loop after a subsequence. Their degree limits are valid off a fixed null set consisting of Γ and finitely many similarity images of genuine boundary subarcs, since each grid edge fixes one parameter. Thus either robust opposite-degree original contact banks survive (even at q in M, with third candidate off Γ), or positive intersection multiplicity concentrates near Γ or those fixed null similarity images. For all three maps jointly, uniform integrability of the three intersection counts gives a positive-area set of common q with six distinct original contact vectors and nonzero bank degrees, without assuming |M|=0. This still does not imply a square or eliminate uniform integrability itself. Next task: obstruct those robust banks or the necessary null-set concentration by actual winding and square exclusion. Conditional paper-level; no Lean verification. Global collapse branch retained, C4-A preserved; C4 and ROOT OPEN.

## C4-B — Absolute multiplicity obstruction and signed cancellation (K62–K64)
[Absolute multiplicity obstruction](../research/2026-12-13-c4-b-absolute-multiplicity-obstruction.md) changes the priority after K61. By the Asano–Ike rectifiable Jordan theorem a hypothetical square-free Γ has infinite length, so uniform parametrized polygon lengths L_n→∞. Tangent covariance and the exact completion Jacobians give ∫N_12≥L_n²/4 and ∫N_13,∫N_23≥L_n²/√2. The global uniform-integrability premise of K61 is therefore impossible on a hypothetical counterexample. Moreover, near a locally infinite-length point choose two remote arcs with independent chord displacements and partition them so one of the two diagonal completions stays off Γ on each product cell. This yields divergence of absolute multiplicity from fixed positive-length chords at positive distance from Γ, in every neighborhood of one fixed null set of remote similarity images. Absolute concentration is therefore automatic, not a contradiction. The signed integrated degree of each rectangular cell is just ±ΔA·ΔB/2, so positive and negative local contributions can diverge while their signed integral tends to zero. Neither divergence of net absolute degree nor adverse winding on that null set follows. Next target: control the signed bank imbalance after exact triple-loop separation, using genuine winding/cyclic order, rather than bounding full intersection counts. Elementary paper-level estimates and external theorem; no Lean verification. Global collapse branch retained, C4-A preserved; C4 and ROOT OPEN.
