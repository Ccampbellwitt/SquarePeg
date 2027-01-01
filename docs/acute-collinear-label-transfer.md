# Acute collinear label transfer (Lean)

The acute wall `θ = 0` cannot be excluded like the obtuse wall:
the exact 73-vertex escape (`acute-angle-zero-escape.md`) has
genuine parallelograms with all exact labels approaching a
same-ray collinear wall, and labels `p`, `r`, `k` keep genuine
limits because the observer `Y` stays strictly beyond both chord
endpoints. This pass formalizes the transfer principle that
makes those limits rigorous, in `Mirror.change` language. It
does not construct the genuine labels, the actual family, or the
degree argument, and does not prove the unrestricted conjecture;
C4/ROOT remain open.

Pass criteria, stated in advance. Close: observer-path label
transfer proved, plus acute-wall order facts (observer strictly
beyond both leg endpoints, on neither leg chord). Kill:
transfer false as stated, or label hypothesis
circular/square-strength. Conditional: label
construction/nonvanishing and observer avoidance of the actual
arc-plus-chord loops in a genuine family remain paper input.
Outcome: close as stated, conditional beyond it.

Lean content (`SquarePeg/AcuteLabel.lean`):

- `change_loop_eq_two_pi_mul_int`: loop labels are quantized,
  integer multiples of `2π`.
- `label_transfer_of_observer_path`: the winding label of a
  loop about an observer moving along a continuous path is
  constant provided the observer never meets the loop
  (quantization plus `change_cont` continuity).
- `label_ne_zero_transfer`: nonvanishing transfers; a genuine
  label before the wall cannot become zero at the wall unless
  the observer crosses the loop.
- `acute_wall_observer_beyond_chords`: at `v = t•u`, `t > 0`,
  `Y = P+u+v` is on neither `segment P (P+u)` nor
  `segment P (P+v)`, and both leg norms are strictly below
  `‖u+v‖` — the `p`/`r` chords avoid their observer at the
  wall itself, so those labels stay genuine there.
- Sharpness `label_transfer_avoidance_sharp`: unit circle loop
  has label `2π` about `0` and `0` about exterior observer `2`;
  avoidance is essential. The acute escape survives precisely
  because its observer path does not cross.

Still paper-level: construction/nonvanishing of genuine labels
`p`/`r`/`k`; that the actual arc-plus-chord loops are avoided
by the observer path in a genuine selected family (the escape
example shows this can hold, not that it must in the odd
class); degree/face-balance; favorable starting class;
exceptional unit winding/common support; general starting
model. Transfer is not circular: it is a general homotopy fact
about `change`, sharp without avoidance, and it neither
constructs a label nor forces a square.

Status: Lean (`SquarePeg/AcuteLabel.lean`), spot-built and
axiom-audited; full build and full pytest are CI checks on the PR.
