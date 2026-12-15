# C4 constraint ledger — marked kite continuation

2026-12-15. Addendum to K01–K96 in the existing
[formalization audit](c4-constraint-formalization-audit.md) and
[living roadmap](proof-roadmap.md). All statements refer to one fixed
curve and one exact carrier unless noted. See the
[full derivations](../research/2026-12-15-c4-marked-kite-constraints.md).
C4/ROOT remain open.

| ID | Constraint | Scope / status |
|---|---|---|
| K97 | For an inward marked kite, L≥d>0 excludes every partial merger; both AX and QX have a uniform positive clearance ρ. | Paper argument on a fixed hypothetical square-free Jordan curve. |
| K98 | L²−s²=AX·QX and L−s≥ρ²/(2D). | Lean source: kite_square_identity, kite_diagonal_identity, protected_kite_gap; build pending at submission. Paper geometric inputs K97. |
| K99 | An end-spanning connected chord projection attains e; if a short-side gap spans, max L≥e+ρ²/(2D). At max L≤e the remaining distinct-face pair is F1/F4 and AX=e at some t≥1/√2. | Lean source: projected_sweep_attains, subcritical_no_sweep, protected_sweep_excess; build pending. Curve-specific gap projection is paper-level. |
| K100 | At the midpoint the two recut triangle face labels jointly distinguish all four marked collapse faces; each recut leg is L/√2. | Lean source: midpointFace, midpoint_face_injective, midpoint_subcritical; build pending. Exact geometric recut on paper. |
| K101 | A midpoint-marked connected family spanning distinct collapse faces transfers to a genuine smaller spanning triangle and cannot have L<√2 e throughout. | Paper deduction from K99–K100. Not inferred from an isolated midpoint contact. |
| K102 | Inward degree-one parent continuum with only two collapse types lifts to a compact connected marked component meeting both. | Paper, requires degree isolation and the specified parent class. With more types only some other type can be forced by separating one from all others. |
| K103 | If e=2r and D<2e, the critical LL incidence legs must use different inball axes under square exclusion. A unique axis excludes max L≤e. | Restricted paper obstruction; no general hypotheses established. |
| K104 | Minimum essential scale is at least e; a strictly smaller essential family would contradict global minimum. | Paper bound and minimization. No upper bound m≤e or unconditional descent established. |

## Active compatibility problem

All constraints must be imposed on the same genuine configurations.
The two contact classes, or two incidences at the same length, need
not share witnesses. For a low-scale F1-to-F4 marked continuum,
the AX carrier incidence is beyond the midpoint and the small chords
cannot carry an entire midpoint-supported sweep. The remaining
problem is transfer of the **relative angular obstruction**, including
its integer boundary terms, or actual exact smaller connected
triangle descent. Do not infer equality t=1/2, degree transfer,
or a square from the inequalities alone.

The previous outward-arc, short-edge and winding routes remain in
the roadmap. No new universal geometric premise is assumed.
