# Opposite-ray wall trichotomy in Lean (obtuse release geometry)

This formalizes the geometric case split at the `θ → π` wall of the
conditional obtuse parallelogram release (`actual-support-obtuse-shape.md`,
PR #320), which previously had only the scalar height consequence
`opposite_support_heights` in Lean. It does not formalize the winding
labels, the degree argument, or the favorable starting class, and it
does not prove the unrestricted conjecture; C4/ROOT remain open.

Setup: legs `u = R - P`, `v = Z - P` from the support vertex, fourth
vertex displacement `u + v`. At the wall `v = -(t : ℂ) * u`, `t > 0`
(`opposite_ray_sum`, `opposite_ray_norm`: `‖v‖ = t‖u‖`, so `t ⋚ 1` is
exactly `|v| ⋚ |u|`).

- `t < 1` (`opposite_ray_sum_mem_segment`): `u + v = (1 - t) • u` lies
  in `segment ℝ 0 u`, i.e. `Y` is between `P` and `R`. This is the
  configuration the paper excludes with the genuine nonzero label `r`.
- `t = 1` (`opposite_ray_sum_eq_zero`): `u + v = 0`, i.e. `Y = P`, the
  cyclic-collision case.
- `t > 1` (`opposite_ray_origin_mem_segment`): `0 ∈ segment ℝ (u+v) u`,
  i.e. `P` is between `Y` and `R`. This is the configuration the paper
  excludes with the genuine nonzero label `p`.
- Support (`opposite_ray_support_vanishes`): any real linear functional
  nonnegative on both legs vanishes on `u`, `v`, and `u + v`, so
  `R, Z, Y` all lie on the supporting line even if `P` is a nonextreme
  point of a flat hull face. This is the geometric form behind the
  scalar `opposite_support_heights`.

Sharpness (`same_ray_sum_norm_gt`): at the acute wall `v = (t : ℂ) * u`,
`t > 0`, `u ≠ 0`, one has `‖u‖ < ‖u + v‖` and `u + v ≠ 0`: no
betweenness and no collapse, matching the exact acute collinear-escape
regression (`acute-angle-zero-escape.md`). The trichotomy is therefore
specific to the obtuse wall, not a general parallelogram fact.

Status: Lean (`SquarePeg/RectangleDiagonal.lean`), spot-built and
axiom-audited. The winding-label contradictions consuming each case
remain paper-level.
