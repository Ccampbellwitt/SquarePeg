import Mathlib

namespace SquarePeg

theorem conformal_quadratic_balance (m k x r : ℝ) :
    ((m-k*(x+r)^2)-(m-k*(x-r)^2))/2 = -2*k*r*x := by ring

theorem conformal_quadratic_average (m k r : ℝ) :
    ((m-k*r^2)+(m-k*r^2)+(m-k*r^2)+(m-k*r^2))/4 =
      m-k*r^2 := by ring

theorem conformal_positive_determinant (k r : ℝ) (hk : 0 < k) (hr : 0 < r) :
    0 < 4*k^2*r^2 := by positivity

theorem conformal_relative_scale (h d l q : ℝ) (hd : 0 < d)
    (hl : h = d*l) (hq : q*(d^2+h^2)=h^2) :
    q*(1+l^2)=l^2 := by
  subst h
  have he : d^2*(q*(1+l^2)-l^2)=0 := by nlinarith only [hq]
  have hn : d^2 ≠ 0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)

theorem conformal_circle_tangent (x y t : ℝ) (h : x^2+y^2=t^2) :
    (x-t)^2+y^2=2*t*(t-x) := by nlinarith

theorem conformal_halfplane_expansion (t d x y : ℝ) :
    (t+d*x)^2+(d*y)^2=t^2+d*(2*t*x+d*(x^2+y^2)) := by ring

theorem conformal_mobius_circle (y : ℝ) :
    1+y^2=1+(-y)^2 := by ring

theorem conformal_square_strip (s w : ℝ) (hs : 0 < s)
    (hw : s^2 ≤ 4*w^2) (hn : 0 ≤ w) : s ≤ 2*w := by
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < s+2*w by linarith)]

end SquarePeg
