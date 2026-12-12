import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SquarePeg

/-- Imaginary part of B D conj(C), for v = x - i y. -/
theorem collar_phase (r x y : ℝ) :
    ((r+x)*x-y*(r+y))*(r+x+y)-((r+x)*(r+y)+y*x)*(x-y) =
    (x-y)*(r*(x+y)+x^2+y^2) := by ring

theorem collar_balance (r x y : ℝ) :
    (r+x+y)^2+(x-y)^2-r^2 =
    ((r+x)^2+y^2-r^2)+((r+y)^2+x^2-r^2) := by ring

/-- Scaled offsets X,Y. Swapping the offsets reverses the phase sign. -/
theorem collar_box (r h X Y : ℝ) (hr : 0.99 ≤ r) (hr' : r ≤ 1.01)
    (hh : 0 ≤ h) (hh' : h ≤ 0.01)
    (hx : 0.19 ≤ X) (hx' : X ≤ 0.21) (hy : 0.14 ≤ Y) (hy' : Y ≤ 0.16) :
    0.27 < 2*r*Y+h*(X^2+Y^2) ∧
    2*r*(X+Y)+2*h*(X^2+Y^2) < 0.76 ∧
    0.009 < (X-Y)*(r*(X+Y)+h*(X^2+Y^2)) ∧
    (X-Y)*(r*(X+Y)+h*(X^2+Y^2)) < 0.04 := by
  have hz : X^2+Y^2 ≤ 0.07 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ X) (sub_nonneg.mpr hx'),
      mul_nonneg (by linarith : 0 ≤ Y) (sub_nonneg.mpr hy')]
  have hq := mul_nonneg hh (add_nonneg (sq_nonneg X) (sq_nonneg Y))
  have hq' := mul_le_mul hh' hz (add_nonneg (sq_nonneg X) (sq_nonneg Y))
    (by norm_num : (0:ℝ) ≤ 0.01)
  have hlow := mul_le_mul hr (by linarith : (0.33:ℝ) ≤ X+Y)
    (by norm_num) (by linarith)
  have hhigh := mul_le_mul hr' (by linarith : X+Y ≤ 0.37)
    (by linarith) (by norm_num)
  have hp : 0.32 ≤ r*(X+Y)+h*(X^2+Y^2) := by linarith
  have hp' : r*(X+Y)+h*(X^2+Y^2) ≤ 0.38 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul hr hy (by norm_num) (by linarith)]
  · linarith
  · linarith [mul_le_mul (by linarith : (0.03:ℝ) ≤ X-Y) hp (by norm_num) (by linarith)]
  · linarith [mul_le_mul (by linarith : X-Y ≤ 0.07) hp' (by linarith) (by norm_num)]

theorem collar_face (r t z : ℝ) (hr : 0.99 ≤ r) (hr' : r ≤ 1.01)
    (ht : 0.15 ≤ t) (ht' : t ≤ 0.20) (hz : 0 ≤ z) (hz' : z ≤ 0.0007) :
    2*r*(t-0.01)+z ≤ 2*t-0.015 ∧ 2*t+0.015 ≤ 2*r*(t+0.01)+z := by
  constructor <;> nlinarith

end SquarePeg
