# Exceptional unit winding and common support A: parity algebra in Lean

Conditional sequel to the D-side/C-side actual-contact transfers
([D-side](actual-contact-D-side-parity.md),
[C-side](actual-contact-C-side-parity.md),
[C-ray fibers](actual-contact-C-ray-fibers.md)) and the acute
label transfer. Those paper arguments leave two named leftovers:
common support `A` for both aspect signs with all ghost degrees
even, and exceptional unit winding `k = 1`, where the wrong-order
sector's genuine complementary winding `G = 1 - k` vanishes and
need not protect against support escape or remote-marker
collapse. No actual contact across unit aspect is known.

## Criteria, stated in advance

Close: common-support uniqueness, ghost parity, the `k = 1`
exceptionality equivalence, and unit fiber levels formalized,
plus a countermodel to "parity relations ⇒ recut trigger".
Kill: the exceptional case is not actually exceptional — some
derived relation forces `G ≠ 0` or a ghost odd at common `A` —
or the hypotheses are circular/square-strength.
Conditional: compact-band degree balance, complete ray-fiber
parity, and genuine label construction remain paper input.

Outcome: close as stated, conditional beyond it. The parity
hypotheses are consumed as explicit equations, never constructed
in Lean for an actual family; they are not circular — the
countermodel below satisfies them with no recut trigger, so they
are strictly weaker than the desired conclusion.

## Proved (`SquarePeg/ExceptionalUnitWinding.lean`)

- `common_support_unique`, `aspect_signs_share_support`: endpoint
  degrees summing to `1` mod two have exactly one odd support,
  and the D-side transfer equations make it the same support for
  both aspect signs.
- `ghost_parity`: `e_A + g_A = 1`, `e_B + g_B = 0`,
  `e_A + e_B = 1` force `g_A = g_B = e_B`.
- `common_A_ghosts_even`: common C-side support `A` gives both
  ghosts even — no reversed-order recut trigger.
  `differing_endpoint_ghosts_odd`: `e_B = 1` gives both odd.
- `wrong_sector_label_ne_zero_iff`: `1 - k ≠ 0 ↔ k ≠ 1`.
  `both_sectors_protected_of_ne`: for `k ∉ {0, 1}` both order
  sectors at level `m = k` carry nonzero labels.
  `unit_winding_wrong_sector_unprotected`: at `k = 1` only the
  correct sector does.
- `unit_fiber_levels`: fiber parity `[m = k] XOR [m = 0]` is
  unit at both `m = 0` and `m = k` when `k ≠ 0`, including
  `k = 1` — the fiber is odd even in the exceptional case; what
  fails at `k = 1` is protection of the wrong sector, not
  existence.
- `parity_countermodel_no_recut_trigger` (sharpness): explicit
  assignment — D degrees `(1, 0)` both signs, C correct degrees
  `(1, 0)`, ghosts `(0, 0)`, `k = 1` — satisfies every derived
  relation with no recut trigger. Parity algebra alone cannot
  force a global recut or actual contact across unit aspect.

## Paper / conditional

Degree balance on the predicted rows, complete C-ray fiber
parity, genuine label `k` construction/nonvanishing, actual
family avoidance, general starting model, and any geometric
mechanism excluding common `A` at `k = 1` (e.g. eliminating the
whole marker union at actual contact, or a support-escape
charge) remain paper-level. C4/ROOT and the unrestricted
conjecture remain open; no square is forced.
