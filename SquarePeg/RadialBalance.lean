import Mathlib

namespace SquarePeg

theorem radial_balance_inverse (a b c d : ℝ) :
    (a+b+c+d)/4+(a-c)/2+(a+c-b-d)/4 = a ∧
    (a+b+c+d)/4+(b-d)/2-(a+c-b-d)/4 = b ∧
    (a+b+c+d)/4-(a-c)/2+(a+c-b-d)/4 = c ∧
    (a+b+c+d)/4-(b-d)/2-(a+c-b-d)/4 = d := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem radial_balance_zero (a b c d : ℝ)
    (hA : a+b+c+d=0) (hB : a-c=0) (hC : b-d=0)
    (hD : a+c-b-d=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem radial_alternating (a b c d : ℝ)
    (hA : a+b+c+d=0) (hB : a=c) (hC : b=d) :
    a = -b ∧ c = -d := by
  constructor <;> linarith

theorem radial_quarter_turn (a b c d : ℝ) :
    (b+d-c-a)/4 = -((a+c-b-d)/4) := by ring

theorem radial_affine_obstruction (x y e : ℝ)
    (hunit : x^2+y^2=1) (hx : x^2 ≤ e^2) (hy : y^2 ≤ e^2) :
    1 ≤ 2*e^2 := by linarith

theorem radial_large_negative (a b c d : ℝ)
    (ha : a < 0) (hb : b < 0) (hc : a=c) (hd : b=d) :
    (a+b+c+d)/4 < 0 := by linarith

theorem radial_distance_difference (x y p q r v w : ℝ) :
    (x+r*v-p)^2+(y+r*w-q)^2-
      ((x-r*v-p)^2+(y-r*w-q)^2) =
    4*r*((x-p)*v+(y-q)*w) := by ring

theorem radial_circle_center (x y r : ℝ) (hr : 0 < r)
    (hx : 4*r*x=0) (hy : 4*r*y=0) : x=0 ∧ y=0 := by
  have hn : 4*r ≠ 0 := by positivity
  exact ⟨(mul_eq_zero.mp hx).resolve_left hn, (mul_eq_zero.mp hy).resolve_left hn⟩

end SquarePeg
