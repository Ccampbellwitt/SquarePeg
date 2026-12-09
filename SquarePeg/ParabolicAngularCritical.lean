import SquarePeg.DirectCompletionDegree

namespace SquarePeg

/-- Real numerator of the centered rectangle's cross-ratio. -/
theorem angularCritical_real_numerator (X Y k : ℝ) :
    X*X+(Y+k)*(Y-k)=X^2+Y^2-k^2 := by ring

/-- Imaginary numerator of the centered rectangle's cross-ratio. -/
theorem angularCritical_imag_numerator (X Y k : ℝ) :
    (Y+k)*X-X*(Y-k)=2*k*X := by ring

/-- A negative-real cross-ratio forces the hyperbola and its strict truncation. -/
theorem angularCritical_balance (X Y k : ℝ)
    (hk : 0 < k) (hi : 2*k*X = 0)
    (hr : X^2+Y^2-k^2 < 0) :
    X=0 ∧ Y^2<k^2 := by
  have hn : 2*k ≠ 0 := by positivity
  have hx : X=0 := (mul_eq_zero.mp hi).resolve_left hn
  exact ⟨hx, by rw [hx] at hr; nlinarith⟩

/-- At an angular-balanced point the squared radius dominates the side defect. -/
theorem angularCritical_center_gap (a b x y : ℝ)
    (h : x^2-y^2+b^2-a^2=0) :
    b^2-a^2 ≤ x^2+y^2 := by nlinarith [sq_nonneg x]

/-- An exact balanced point at the center implies equal positive half-sides. -/
theorem angularCritical_center_square (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (h : b^2-a^2=0) :
    a=b := by
  have hsum : b+a ≠ 0 := by positivity
  have hp : (b-a)*(b+a)=0 := by nlinarith
  have hd := (mul_eq_zero.mp hp).resolve_right hsum
  linarith

/-- The numerator of the logarithmic derivative vanishes only at the center. -/
theorem angularCritical_log_derivative_zero (k x y : ℝ)
    (hk : 0 < k) (hx : 4*k*x=0) (hy : 4*k*y=0) :
    x=0 ∧ y=0 := by
  have hn : 4*k ≠ 0 := by positivity
  exact ⟨(mul_eq_zero.mp hx).resolve_left hn,
    (mul_eq_zero.mp hy).resolve_left hn⟩

/-- Robust approximate balance plus a center-distance bound controls the defect. -/
theorem angularCritical_approximate_gap (a b x y E R : ℝ)
    (hE : |x^2-y^2+b^2-a^2| ≤ E)
    (hR : x^2+y^2 ≤ R) :
    b^2-a^2 ≤ E+R := by
  have h := (abs_le.mp hE).2
  nlinarith [sq_nonneg x]

/-- Approximate negative-real cross-ratio and interior clearance force area. -/
theorem angularCritical_clearance (n d k r : ℝ)
    (hn : r^4 ≤ n) (hd : r^4 ≤ d)
    (h : n+d ≤ 4*k^2) :
    2*r^4 ≤ 4*k^2 := by linarith

/-- The two-point midpoint deficit is an exact quadratic identity. -/
theorem angularCritical_midpoint (x1 y1 x2 y2 c : ℝ)
    (h1 : x1^2-y1^2+c=0) (h2 : x2^2-y2^2+c=0) :
    ((x1+x2)/2)^2-((y1+y2)/2)^2+c =
      -((x1-x2)^2-(y1-y2)^2)/4 := by nlinarith

end SquarePeg
