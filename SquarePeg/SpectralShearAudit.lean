import SquarePeg.SpatialEscapeLocalParity

namespace SquarePeg

/-- Diagonal-pair difference of the first quadratic Hamiltonian;
    translation of the center cancels. -/
theorem shearAudit_center_first (c d x y a b : ℝ) :
    (((c+x)^2-(d+y)^2)/2 + ((c-x)^2-(d-y)^2)/2) -
      (((c+a)^2-(d+b)^2)/2 + ((c-a)^2-(d-b)^2)/2) =
      (x^2-y^2)-(a^2-b^2) := by
  ring

/-- Diagonal-pair difference of the second quadratic Hamiltonian. -/
theorem shearAudit_center_second (c d x y a b : ℝ) :
    ((c+x)*(d+y)+(c-x)*(d-y)) -
      ((c+a)*(d+b)+(c-a)*(d-b)) = 2*x*y-2*a*b := by
  ring

/-- Algebraic identity for two arbitrary diagonal vectors. -/
theorem shearAudit_general (x y a b : ℝ) :
    ((x^2-y^2)-(a^2-b^2))^2+(2*x*y-2*a*b)^2 =
      (x^2+y^2-a^2-b^2)^2+4*(x*b-y*a)^2 := by
  ring

/-- Equal diagonal lengths give the squared determinant response. -/
theorem shearAudit_equal_norm (x y a b : ℝ)
    (h : x^2+y^2 = a^2+b^2) :
    ((x^2-y^2)-(a^2-b^2))^2+(2*x*y-2*a*b)^2 =
      4*(x*b-y*a)^2 := by
  rw [shearAudit_general, show x^2+y^2-a^2-b^2 = 0 by linarith]
  ring

/-- Quarter-turn specialization: response norm squared is side length to the fourth power. -/
theorem shearAudit_square (x y s : ℝ)
    (h : s^2 = 2*(x^2+y^2)) :
    (2*(x^2-y^2))^2+(4*x*y)^2 = (s^2)^2 := by
  rw [h]
  ring

/-- A cubic model satisfies the squared local differential relation,
    even at a point of vanishing derivatives. These are explicit
    polynomial derivative expressions, not an actual spectral invariant. -/
theorem shearAudit_cubic_relation (k a z : ℝ) :
    (6*k*(z+2*a)^2)^2 + (0:ℝ)^2 =
      4*(3*k*(z+2*a)^2)^2 := by
  ring

theorem shearAudit_cubic_stationary (k : ℝ) :
    6*k*((0:ℝ)+2*0)^2 = 0 ∧ 3*k*((0:ℝ)+2*0)^2 = 0 := by
  constructor <;> ring

/-- Uniform bound on a hypothetical quadratic response forces a
    positive scale whenever a positive response is known. -/
theorem shearAudit_response_bound (m s e : ℝ)
    (h : e ≤ m*s^2) (he : 0 < e) : 0 < m*s^2 := by
  linarith

end SquarePeg
