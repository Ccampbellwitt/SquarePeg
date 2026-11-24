import Mathlib
namespace SquarePeg

theorem balance_variance (a b c d : ℝ) :
    (a-(a+b+c+d)/4)^2 + (b-(a+b+c+d)/4)^2 +
    (c-(a+b+c+d)/4)^2 + (d-(a+b+c+d)/4)^2 =
    ((a-c)^2+(b-d)^2)/2 + (a+c-b-d)^2/4 := by
  ring

theorem balance_cyclic (a b c d : ℝ) :
    (b-d, c-a, b+d-c-a) = (b-d, -(a-c), -(a+c-b-d)) := by
  congr <;> ring

theorem chord_cone_exclusion (x y u v k : ℝ)
    (hk : k^2 < 1) (hx : 0 < |x*u|)
    (h : |y*v| ≤ k^2 * |x*u|) : x*u+y*v ≠ 0 := by
  intro hz
  have he : y*v = -(x*u) := by linarith
  rw [he, abs_neg] at h
  nlinarith [mul_pos (sub_pos.mpr hk) hx]

theorem rhombus_turning_bound (a b C : ℝ)
    (h : a^2+b^2 ≤ 4*C^2*b^2) :
    a^2 ≤ (4*C^2-1)*b^2 := by
  nlinarith

theorem balance_residual (a b c : ℝ) :
    (a-b)^2 ≤ 2*((a-c)^2+(b-c)^2) := by
  nlinarith [sq_nonneg (a+b-2*c)]

theorem opposite_distance_expansion (x y p q r : ℝ) :
    (x+r-p)^2+(y-q)^2-((x-r-p)^2+(y-q)^2) =
    4*r*(x-p) := by ring

theorem ellipse_imbalance (a b x y u v r : ℝ) :
    (-(a*(x+r*u)^2+b*(y+r*v)^2)) -
    (-(a*(x-r*u)^2+b*(y-r*v)^2)) =
    -4*r*(a*x*u+b*y*v) := by ring

end SquarePeg
