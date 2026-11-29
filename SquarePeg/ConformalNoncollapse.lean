import Mathlib
namespace SquarePeg

theorem conformal_quadratic_balance (x y r : ℝ) :
    ((1-(x+r)^2-y^2)-(1-(x-r)^2-y^2))/2 = -2*r*x ∧
    ((1-x^2-(y+r)^2)-(1-x^2-(y-r)^2))/2 = -2*r*y := by
  constructor <;> ring

theorem conformal_quadratic_average (x y r : ℝ) :
    ((1-(x+r)^2-y^2)+(1-x^2-(y+r)^2)+
     (1-(x-r)^2-y^2)+(1-x^2-(y-r)^2))/4 =
    1-x^2-y^2-r^2 := by ring

theorem conformal_halfplane_identity (t d x y : ℝ) (h : d = 1-t) :
    (t+d*x)^2+(d*y)^2-1 =
    d*(2*t*x+d*(x^2+y^2)-(1+t)) := by
  subst d
  ring

theorem conformal_circle_identity (t d x y : ℝ) :
    (t+d*x)^2+(d*y)^2-t^2 =
    d*(2*t*x+d*(x^2+y^2)) := by ring

theorem conformal_depth_identity (t c : ℝ) :
    1+t^4-2*t^2*c = (1-t^2)^2+2*t^2*(1-c) := by ring

theorem conformal_mobius_circle (y : ℝ) :
    (1-y^2)^2+(2*y)^2 = (1+y^2)^2 := by ring

theorem conformal_gap_bound (a b c d : ℝ)
    (hs : a+b+c+d=1) (hb : b ≤ a) (hc : c ≤ a) (hd : d ≤ a) :
    1-a ≤ 3/4 := by linarith

theorem conformal_cross_ratio_linear (e : ℝ) (he : e ≠ 0) :
    (e*e)/((2*e)*(2*e)) = 1/4 := by
  field_simp
  <;> ring

end SquarePeg
