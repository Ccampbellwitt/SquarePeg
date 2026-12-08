import SquarePeg.LogarithmicOrientationStability

namespace SquarePeg

/-- The exact affine part cancels in a mixed finite difference. -/
theorem affineWeak_mixed_affine (a b t A B : ℝ) :
    (a*t+b)+(a*(t+A+B)+b)-(a*(t+A)+b)-(a*(t+B)+b)=0 := by ring

theorem affineWeak_mixed_quadratic (c d e t A B : ℝ) :
    (c*t^2+d*t+e)+(c*(t+A+B)^2+d*(t+A+B)+e)
    -(c*(t+A)^2+d*(t+A)+e)-(c*(t+B)^2+d*(t+B)+e)
    = 2*c*A*B := by ring

/-- Common-shift derivative coefficient for a quadratic correction. -/
theorem affineWeak_quadratic_secants (c d e l r A C u : ℝ) :
    (c*(r+C+u)^2+d*(r+C+u)+e)
    -(c*(l+C+u)^2+d*(l+C+u)+e)
    -(c*(r+A+u)^2+d*(r+A+u)+e)
    +(c*(l+A+u)^2+d*(l+A+u)+e)
    = 2*c*(C-A)*(r-l) := by ring

/-- Persistence of a positive error for a monotone affine perturbation. -/
theorem affineWeak_positive_persistence (eps c H0 Hs s : ℝ)
    (he : 0 < eps) (hc : c ≤ H0) (hs : s ≤ eps*c/2)
    (hm : eps*H0 ≤ s+eps*Hs) : c/2 ≤ Hs := by
  by_contra hn
  have ht : Hs < c/2 := lt_of_not_ge hn
  have hh := mul_lt_mul_of_pos_left ht he
  have h0 := mul_le_mul_of_nonneg_left hc he.le
  linarith

theorem affineWeak_negative_persistence (eps c H0 Hs s : ℝ)
    (he : 0 < eps) (hc : H0 ≤ -c) (hs : s ≤ eps*c/2)
    (hm : -s+eps*Hs ≤ eps*H0) : Hs ≤ -c/2 := by
  by_contra hn
  have ht : -c/2 < Hs := lt_of_not_ge hn
  have hh := mul_lt_mul_of_pos_left ht he
  have h0 := mul_le_mul_of_nonneg_left hc he.le
  linarith

/-- Centering two opposite-sign residuals is stable under small common errors. -/
theorem affineWeak_center_margin (a b e D : ℝ)
    (hD : 0 < D) (hd : D ≤ b-a) (hc : |a+b| ≤ D/4)
    (he : |e| ≤ D/8) : a+e < 0 ∧ 0 < b+e := by
  have h1 := abs_le.mp hc
  have h2 := abs_le.mp he
  constructor <;> linarith

/-- Angular residual cancellation implies the exact opposite-radius condition. -/
theorem affineWeak_contact_cancel (k X x1 x2 x3 A B e1 e2 e3 d a1 a2 a3 : ℝ) :
    (k*(x2-X-A-B)+e2-d-a2)
    -(k*(x1-X-A)+e1-d-a1)
    -(k*(x3-X-B)+e3-d-a3)
    -(d+e2-e1-e3-(a2-a1-a3)) = k*(X+x2-x1-x3) := by ring

end SquarePeg
