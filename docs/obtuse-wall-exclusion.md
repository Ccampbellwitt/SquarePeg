# Obtuse wall excluded modulo label/loop hypotheses (Lean)

This completes the wall exclusion packaging for the conditional
obtuse parallelogram release (`actual-support-obtuse-shape.md`,
PR #320), building on the opposite-ray trichotomy
(`opposite-ray-wall-trichotomy.md`) and the support winding
obstruction (`support-winding-label.md`, PR #322). It does not
construct the genuine labels, the actual family, or the degree
argument, and it does not prove the unrestricted conjecture;
C4/ROOT remain open.

Pass criteria, stated in advance. Close: the `t > 1` label-`p`
case and the `t = 1` collision case formalized, completing wall
exclusion in Lean modulo explicit label/loop/distinctness
hypotheses. Kill: a case shown realizable under those hypotheses,
or a hypothesis shown circular/square-strength. Conditional:
exclusion proved with label realizability, arc-plus-chord loop
hypotheses, and the limiting arc-shrinking statement remaining
paper input. Outcome: close as stated, conditional beyond it.

Honest note on strength: `obtuse_wall_label_eq_zero` (PR #322)
never used `t < 1`, so the label obstruction already covered
every `t > 0` for observer `Y`. This pass packages the remaining
paper routes explicitly rather than discovering a new
obstruction: label `p` for `t > 1`, and collision/distinctness
for `t = 1`, where the paper argument does not rely on a label
loop persisting to the wall.

Lean content (`SquarePeg/SupportLabel.lean`):

- `obtuse_wall_long_leg_no_nonzero_label`: `t > 1` (`P` between
  `Y` and `R`) cannot carry a genuine nonzero label `p` about
  `Y` on a supporting-half-plane loop avoiding `Y`.
- `obtuse_wall_equal_leg_collapse`: `t = 1` forces `Y = P`, pure
  parallelogram algebra, no support/label hypothesis.
- `obtuse_wall_equal_leg_no_distinct`: vertex distinctness
  `Y ≠ P` alone excludes `t = 1`.
- `obtuse_wall_equal_leg_no_injective_params`: an injective
  parametrization with distinct parameters mapping to `P` and
  `Y` excludes `t = 1` — the endpoint-collision core of the
  paper's cyclic-collision argument. The limiting claim that
  one complementary arc must shrink as `t → 1` along a family
  remains paper-level.
- `obtuse_wall_no_nonzero_label`: all three cases excluded by a
  nonzero label on a supporting-half-plane loop avoiding `Y`,
  no case split.
- `obtuse_wall_excluded`: the two paper routes kept separate —
  unequal cases by label, equal case by distinctness alone.
- Sharpness: `obtuse_wall_long_leg_label_sharp` (explicit
  `t = 2` wall, circle loop about `Y` has label `2π` without
  half-plane containment) and
  `obtuse_wall_equal_leg_realizable` (degenerate `t = 1`
  algebra is realizable, so distinctness is essential).

Still paper-level: construction/nonvanishing of genuine labels
`p`/`r`; arc-plus-chord loop continuity/avoidance/containment
for an actual family; limiting arc-shrinking at `t → 1`;
degree/face-balance; favorable starting class; cross-aspect
connection; acute collinear label transfer.

Status: Lean (`SquarePeg/SupportLabel.lean`), spot-built and
axiom-audited; full build and full pytest are CI checks on the PR.
