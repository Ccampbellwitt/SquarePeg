import Mathlib

/-!
# Width obstruction for square configurations

This module proves the final arithmetic implication used by the
Lipschitz-graph exclusion argument. The geometric assertion that a square
has equal coordinate widths is NOT yet formalized here.
-/

namespace SquarePeg

theorem no_square_from_width_bounds
    (wx wy L : ℝ)
    (hwidth : 0 < wx)
    (hsquare : wy = wx)
    (hgraph : wy ≤ L * wx)
    (hL : L < 1) : False := by
  have hpositive : 0 < (1 - L) * wx :=
    mul_pos (sub_pos.mpr hL) hwidth
  nlinarith

theorem strip_lower_bound_from_width
    (s d w : ℝ)
    (hs : 0 < s)
    (hd : d = Real.sqrt 2 * s)
    (hw : s ≤ 2 * w) :
    s / 2 ≤ w := by
  linarith

end SquarePeg
