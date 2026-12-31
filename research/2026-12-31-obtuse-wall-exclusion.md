# 2026-12-31 — Obtuse wall exclusion packaging

Pass target: package `t > 1` label-`p` case + `t = 1` collision
exclusion, completing `θ = π` wall exclusion in Lean modulo
label/loop hypotheses. Criteria in `docs/obtuse-wall-exclusion.md`.
Outcome: close as stated, conditional beyond it.

Key honesty check: `obtuse_wall_label_eq_zero` (PR #322) never
used `t < 1`; label obstruction covered all `t > 0` already.
New content is explicit packaging of the paper's two routes
(label for unequal, distinctness/injectivity for equal) plus
sharpness examples. Limiting arc-shrinking, label construction,
arc-plus-chord loop hypotheses, degree: paper. C4/ROOT open.

Next attacks: acute collinear label transfer; exceptional unit
winding / common support A and actual contact across unit
aspect; general starting-model replacement.
