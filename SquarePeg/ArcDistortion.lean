import Mathlib

namespace SquarePeg

-- Arithmetic consequences of arc-length bounds, not an integration theorem.
theorem rhombus_arc_length_sum (r a b c : ℝ)
    (ha : r ≤ a) (hb : r ≤ b) (hc : r ≤ c) :
    3*r ≤ a+b+c := by linarith

theorem rhombus_arc_excess (r L : ℝ)
    (h : 3*r ≤ L) : 2*r ≤ L-r := by linarith

theorem rhombus_chord_arc_excludes (r L K : ℝ)
    (hr : 0 < r) (h : 3*r ≤ L) (hk : L ≤ K*r)
    (hK : K < 3) : False := by
  have hp := mul_pos (sub_pos.mpr hK) hr
  nlinarith only [h,hk,hp]

theorem rhombus_arc_variance_squared (r L : ℝ)
    (hr : 0 ≤ r) (h : 3*r ≤ L) :
    9*r^2 ≤ L^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ L+3*r by linarith)
  nlinarith only [hp]

theorem rhombus_arc_variance (r L : ℝ)
    (hr : 0 ≤ r) (hL : 0 < L) (h : 3*r ≤ L) :
    8/9 ≤ 1-r^2/L^2 := by
  have hs := rhombus_arc_variance_squared r L hr h
  have hd : r^2/L^2 ≤ (1:ℝ)/9 := by
    apply (div_le_iff₀ (pow_pos hL 2)).2
    linarith
  linarith

end SquarePeg


namespace SquarePeg

/-- If the signed area is bounded away from zero but low multiplicity
occupies a shrinking support, the high-multiplicity signed area must
retain mass. This is the scalar step, not a winding integral theorem. -/
theorem signed_winding_tail_concentration (lo hi c M d : ℝ)
    (htotal : c ≤ |lo+hi|)
    (hlow : |lo| ≤ M*Real.pi*d^2) :
    c-M*Real.pi*d^2 ≤ |hi| := by
  have h := abs_add lo hi
  linarith only [htotal,hlow,h]

/-- A lower bound on signed winding area forces inverse-square
multiplicity if the support is contained in a disk of radius d. -/
theorem winding_multiplicity_lower (c M d : ℝ)
    (hd : 0 < d) (h : c ≤ M*Real.pi*d^2) :
    c/(Real.pi*d^2) ≤ M := by
  apply (div_le_iff₀ (mul_pos Real.pi_pos (pow_pos hd 2))).2
  simpa only [mul_assoc] using h

end SquarePeg
