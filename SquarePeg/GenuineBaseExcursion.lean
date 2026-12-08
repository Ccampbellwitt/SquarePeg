import SquarePeg.AffineWeakRigidity

namespace SquarePeg

/-- Exact horizontal error in the shear completion for an imperfect base. -/
theorem excursion_shear_error_x (ax bx dx cx ay byy dy : ℝ)
    (hdx : dx = ax - (byy-ay)) (hcx : cx = bx - (byy-ay))
    (hdy : dy = ay+bx-ax) : cx-dx-dy = -ay := by linarith

theorem excursion_shear_error_y (ax bx ay byy cy dy : ℝ)
    (hcy : cy = byy+bx-ax) (hdy : dy = ay+bx-ax) :
    cy-dy = byy-ay := by linarith

theorem excursion_shear_error_sq (a b e : ℝ)
    (ha : |a| ≤ e) (hb : |b| ≤ e) :
    a^2+(b-a)^2 ≤ 5*e^2 := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  have h3 : 0 ≤ (e-a)*(e+a) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (2*e-(b-a))*(2*e+(b-a)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Difference of the two signed-distance functions. -/
theorem excursion_signed_distance_error (a b c d e : ℝ)
    (ha : |a-c| ≤ e) (hb : |b-d| ≤ e) :
    |(a-b)-(c-d)| ≤ 2*e := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  apply abs_le.mpr
  constructor <;> linarith

/-- Two adjacent vertices on each of two concentric circles. -/
theorem excursion_cap_radius_balance (u s : ℝ) :
    (u+s)^2+(s/2)^2-(u^2+(s/2)^2) = 2*u*s+s^2 := by ring

theorem excursion_cap_lower_sign (r h u : ℝ)
    (hh : 0 < h) (hu : u < r) :
    r^2+2*h*u+h^2-(r+h)^2 < 0 := by
  have hp : 0 < h*(r-u) := mul_pos hh (sub_pos.mpr hu)
  nlinarith

theorem excursion_cap_upper_sign (r h u : ℝ)
    (hh : 0 < h) (hu : r/2 ≤ u) :
    r^2+2*(2*h)*u+(2*h)^2-(r+h)^2 > 0 := by
  have hp : 0 ≤ h*(2*u-r) := mul_nonneg hh.le (by linarith)
  have hs : 0 < h*h := mul_pos hh hh
  nlinarith

end SquarePeg
