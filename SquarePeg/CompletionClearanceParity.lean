import SquarePeg.ConnectedTriangleBarriers

namespace SquarePeg

/-- Three contacts measured from the missing corner are a perpendicular
    pair and their sum; every pair has determinant of magnitude s². -/
theorem completionClearance_three_determinants (x y : ℝ) :
    x*x-y*(-y) = x^2+y^2 ∧
    x*(x+y)-y*(x-y) = x^2+y^2 ∧
    (-y)*(x+y)-x*(x-y) = -(x^2+y^2) := by
  constructor
  · ring
  · constructor <;> ring

/-- Two vectors near the same line have small determinant. -/
theorem completionClearance_det_bound (x₁ x₂ y₁ y₂ d : ℝ)
    (h₁ : |y₁| ≤ d) (h₂ : |y₂| ≤ d) :
    |x₁*y₂-x₂*y₁| ≤ (|x₁| +|x₂|)*d := by
  calc
    |x₁*y₂-x₂*y₁| ≤ |x₁*y₂| +|x₂*y₁| := by
      apply abs_le.mpr
      constructor
      · linarith [neg_abs_le (x₁*y₂), le_abs_self (x₂*y₁)]
      · linarith [le_abs_self (x₁*y₂), neg_abs_le (x₂*y₁)]
    _ = |x₁| *|y₂| +|x₂| *|y₁| := by rw [abs_mul, abs_mul]
    _ ≤ |x₁| *d+|x₂| *d := add_le_add
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    _ = (|x₁| +|x₂|)*d := by ring

/-- Numerical margin: a 1/16 relative two-line tube and a missing
    contact within s/4 give transverse error at most 23s/64. -/
theorem completionClearance_tube_error (s q p d : ℝ)
    (hq : q ≤ s/4) (hp : p ≤ 3*s/2+q)
    (hd : d ≤ p/16+q) :
    d ≤ 23*s/64 := by linarith

/-- The determinant margin is incompatible with an exact square. -/
theorem completionClearance_det_contradiction (s a d D : ℝ)
    (hs : 0 < s) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (ha' : a ≤ 5*s/2) (hd' : d ≤ 23*s/64)
    (hD : D ≤ a*d) (hexact : D = s^2) : False := by
  have hs' : 0 ≤ 5*s/2 := by linarith
  have h₁ := mul_le_mul_of_nonneg_right ha' hd
  have h₂ := mul_le_mul_of_nonneg_left hd' hs'
  have h₃ : 0 < s*s := mul_pos hs hs
  nlinarith

/-- At least two vertices in the core would make the diameter too
    small for a square that also has a contact outside the outer ball.
    k = sqrt(2), represented by a nonnegative real bound. -/
theorem completionClearance_core_unique (R ρ s k : ℝ)
    (hk : 0 ≤ k) (hρ : (1+2*k)*ρ < R)
    (hs : s ≤ 2*ρ) (hdiam : R-ρ ≤ k*s) : False := by
  have h := mul_le_mul_of_nonneg_left hs hk
  nlinarith

/-- If the new contact is within s/4 of the old anchor, localization
    at an outer scale implies the corresponding positive cutoff. -/
theorem completionClearance_linear_cutoff (R s q k : ℝ)
    (hk : 0 < k) (hs : R ≤ 2*k*s) (hq : 8*k*q ≤ R) :
    q ≤ s/4 := by
  by_contra hn
  have hn' : 0 < 4*q-s := by linarith
  have hp := mul_pos hk hn'
  nlinarith

/-- A fixed-point-free involution cannot fix a nonzero center under
    a half turn. -/
theorem completionClearance_halfturn_center (x y : ℝ)
    (hx : -x = x) (hy : -y = y) : x = 0 ∧ y = 0 := by
  constructor <;> linarith

/-- Factorization behind the fourth-power quotient construction. -/
theorem completionClearance_fourth_factor (a b : ℂ) :
    a^4-b^4 = (a-b)*(a+b)*(a^2+b^2) := by ring

end SquarePeg
