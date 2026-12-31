# Support winding label vanishes (obtuse-wall short-leg case)

This formalizes the winding-label side of one trichotomy case from
the opposite-ray wall geometry (`opposite-ray-wall-trichotomy.md`,
PR #321), consuming the conditional obtuse parallelogram release
(`actual-support-obtuse-shape.md`, PR #320). It does not construct
the genuine labels, the actual rectangle family, or the degree
argument, and it does not prove the unrestricted conjecture;
C4/ROOT remain open.

Pass criteria, stated in advance. Close: the support winding
obstruction proved in Lean and the `t < 1` trichotomy case excluded
under an explicit nonzero-label hypothesis. Kill: the label
hypothesis shown circular or square-strength as stated.
Conditional: the obstruction proved with label realizability and
the arc-plus-chord loop hypotheses remaining paper input. The
outcome is close as stated, conditional beyond it: the label is
consumed as an explicit hypothesis (`change ≠ 0`), never
constructed anywhere in the repository for this family, so its
realizability is exactly the remaining paper input. It is not
circular: the obstruction is a general half-plane fact, sharp
without the half-plane hypothesis, and strictly weaker than a
square (it excludes one wall case of a conditional family).

Setup: legs `u = R - P`, `v = Z - P` from the support vertex, fourth
vertex `Y = P + u + v`. At the wall `v = -(t : ℂ) * u`, `t > 0`.
The short-leg case `t < 1` puts `Y` between `P` and `R`, on the
supporting line. The paper excludes it with the genuine nonzero
label `r`: the actual arc `Z → P` plus the closing chord `P Z` is a
loop avoiding `Y`, contained in the supporting half-plane whose
boundary line passes through `Y`, so its winding about `Y` vanishes.

Lean content (`SquarePeg/SupportLabel.lean`, in the repository's
`Mirror.change` argument-change language):

- `change_eq_zero_of_im_nonneg_loop`: a loop avoiding the origin in
  the closed upper half-plane has argument change `0`. The lift is
  `Complex.arg` itself, continuous within the upper half-plane even
  across the negative real axis (`continuous_arg_comp_of_im_nonneg`).
- `change_eq_zero_of_halfplane_loop`: any closed half-plane through
  the origin, by rotation (`change_mul_const`).
- `support_label_eq_zero`: a loop avoiding `Y` in a closed
  half-plane whose boundary line passes through `Y` has label `0`
  about `Y`, even if `Y` is a nonextreme point of a flat hull face.
- `obtuse_wall_label_eq_zero`: at the opposite-ray wall, support on
  both legs forces `Y` onto the supporting line (the
  `opposite_ray_support_vanishes` geometry), so every loop in the
  supporting half-plane avoiding `Y` has label `0` about `Y`.
- `obtuse_wall_short_leg_no_nonzero_label`: the `t < 1` case cannot
  carry a genuine nonzero label about `Y` on such a loop. This is
  the label-`r` exclusion, with the label as explicit hypothesis.
- Sharpness (`change_exp_loop`): the full circle loop has argument
  change `2π`, so the half-plane hypothesis is essential, matching
  the acute wall's geometric escape (`same_ray_sum_norm_gt`).

Still paper-level: construction and nonvanishing of the genuine
label `r` for an actual family; verification that the arc-plus-chord
loop is continuous, avoids `Y`, and lies in the supporting
half-plane; the symmetric `t > 1` label-`p` packaging (same
obstruction); the equal-leg `t = 1` cyclic-collision exclusion;
degree/face-balance; favorable starting class; cross-aspect
connection.

Status: Lean (`SquarePeg/SupportLabel.lean`), spot-built and
axiom-audited; full build and full pytest are CI checks on the PR.
