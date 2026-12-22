# C4 constraint ledger — marked kite continuation

2026-12-15. Addendum to K01–K96 in the existing
[formalization audit](c4-constraint-formalization-audit.md) and
[living roadmap](proof-roadmap.md). All statements refer to one fixed
curve and one exact carrier unless noted. See the
[full derivations](../research/2026-12-15-c4-marked-kite-constraints.md).
The [paired angular transfer](../research/2026-12-15-c4-paired-angular-transfer.md) develops
K105–K112. [Critical returns](../research/2026-12-15-c4-critical-returns.md) cover K113–K115. C4/ROOT remain open.

| ID | Constraint | Scope / status |
|---|---|---|
| K97 | For an inward marked kite, L≥d>0 excludes every partial merger; both AX and QX have a uniform positive clearance ρ. | Paper argument on a fixed hypothetical square-free Jordan curve. |
| K98 | L²−s²=AX·QX and L−s≥ρ²/(2D). | Lean source: kite_square_identity, kite_diagonal_identity, protected_kite_gap. Paper geometric inputs K97. |
| K99 | An end-spanning connected chord projection attains e; if a short-side gap spans, max L≥e+ρ²/(2D). At max L≤e the remaining distinct-face pair is F1/F4 and AX=e at some t≥1/√2. | Lean source: projected_sweep_attains, subcritical_no_sweep, protected_sweep_excess. Curve-specific gap projection is paper-level. |
| K100 | At the midpoint the two recut triangle face labels jointly distinguish all four marked collapse faces; each recut leg is L/√2. | Lean source: midpointFace, midpoint_face_injective, midpoint_subcritical. Exact geometric recut on paper. |
| K101 | A midpoint-marked connected family spanning distinct collapse faces transfers to a genuine smaller spanning triangle and cannot have L<√2 e throughout. | Paper deduction from K99–K100. Not inferred from an isolated midpoint contact. |
| K102 | Inward degree-one parent continuum with only two collapse types lifts to a compact connected marked component meeting both. | Paper, requires degree isolation and the specified parent class. With more types only some other type can be forced by separating one from all others. |
| K103 | If e=2r and D<2e, the critical LL incidence legs must use different inball axes under square exclusion. A unique axis excludes max L≤e. | Restricted paper obstruction; no general hypotheses established. |
| K104 | Minimum essential scale is at least e; a strictly smaller essential family would contradict global minimum. | Paper bound and minimization. No upper bound m≤e or unconditional descent established. |
| K105 | A relative phase obstruction on an interval fiber survives on a separating scalar level with fixed endpoints. | Lean, including support localization and a connected crossing. |
| K106 | A compact test set of shorter directed legs either joins the two ends or admits a continuous function taking only 0 and 1 there. | Lean separation theorem. Interpretation as genuine smaller right triangles is on paper. |
| K107 | The difference of the same function on AX and BX cancels at the hypotenuse collapse. Its half level spans the arc and excludes all midpoint hits. | Lean paired crossing. The offset formulas and midpoint completions are on paper. |
| K108 | A connected subfamily retains a nonzero turn across a sector uniformly separated from collinearity. | Paper application. This phase records the marked arc. Shorter triangle essentiality remains open. |
| K109 | With odd inward parity the sector lies on the inward ray. With only leg collapses a separate exact AX carrier family spans both lens faces. | Paper transfer under the stated marking and collapse hypotheses, using the Lean ray criterion. |
| K110 | For a convex pentagon the optimal spanning leg is 2√10/3 while e=2. | Exact paper counterexample to M≤e from connectedness alone. The curve has a square. |
| K111 | At the global minimum the full-circle cut retains absolute mark winding on one component. Every X=B return on it has L>d for the chosen M/√2≤d<M. | Paper application of on_level and essential_component. Both same-side completions are included in the shorter contact test under square exclusion. |
| K112 | The same component contains an actual B-to-C crossing and a noncollinear sector. | Paper localization. The full-circle winding and the sector turn have different domains. |
| K113 | One connected family with L≥d reaches L=d with both shorter-chord labels. | Lean matched_level for continuous functions. Triangle application on paper. |
| K114 | A globally minimizing family with M=√5 can keep Q exterior and admit a continuous inward mark throughout its genuine part. | Exact polygon and rational tests. A square occurs elsewhere. |
| K115 | That same family has only one B return on the full marked cut for a bearing switch. Both sides approach the same triangle. | Paper refutation of a local inference. Global square exclusion remains essential. |

## Active compatibility problem

At the unrestricted minimum, a strictly smaller essential triangle
would be a contradiction. The remaining alternative is a connected
angular family on which at least one of AX and BX fails the shorter
leg test. Its angular endpoints have distinct marks. Prove that the
actual geometric constraints rule out that alternative, or obtain
essentiality for a shorter genuine triangle by another argument.
The paired level and the exact carrier cut need not coincide.
