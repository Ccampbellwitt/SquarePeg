# 2027-01-01 — Exceptional unit winding / common support pass

Attack picked by Collin from the post-#324 next attacks.
Stacked on draft PR #324 (acute label transfer, head `2e767ef`,
base main `de2c1fc`) to avoid roadmap/registry conflicts.

Criteria in advance: close = common-support uniqueness, ghost
parity, `k = 1` exceptionality equivalence, unit fiber levels,
and a parity countermodel to recut forcing, all in Lean;
kill = exceptional case not exceptional or hypotheses circular;
conditional = degree/fiber/label inputs remain paper.

Outcome: close as stated, conditional beyond it.
`SquarePeg/ExceptionalUnitWinding.lean`, 10 declarations.
Key honest point: `parity_countermodel_no_recut_trigger` shows
every derived parity relation is satisfiable at common support
A, even ghosts, `k = 1` — so no parity-only argument can force
a recut or actual aspect crossing. New geometric input needed:
marker-union elimination at actual contact, a support-escape
charge at `k = 1`, general starting model, or original collapse
charge at the acute wall.

Verification and PR details in the PR body. C4/ROOT open.
