import Mathlib

/-!
# Quadratic identities for ellipse square configurations

Pure polynomial identities underlying the ellipse case of the
four-residual square map. These lemmas do not assert square existence.
-/

namespace SquarePeg

/-- A general binary quadratic form, with symmetric off-diagonal coefficient. -/
def ellipseQuadratic (a b d x y : ℝ) : ℝ :=
  a * x ^ 2 + 2 * b * x * y + d * y ^ 2

/-- The sum at opposite vertices eliminates the linear terms. -/
theorem ellipseQuadratic_opposite_sum
    (a b d x y u v : ℝ) :
    ellipseQuadratic a b d (x + u) (y + v) +
      ellipseQuadratic a b d (x - u) (y - v) =
      2 * ellipseQuadratic a b d x y +
      2 * ellipseQuadratic a b d u v := by
  unfold ellipseQuadratic
  ring

/-- The difference at opposite vertices is four times the polar form. -/
theorem ellipseQuadratic_opposite_diff
    (a b d x y u v : ℝ) :
    ellipseQuadratic a b d (x + u) (y + v) -
      ellipseQuadratic a b d (x - u) (y - v) =
      4 * (a * x * u + b * (x * v + y * u) + d * y * v) := by
  unfold ellipseQuadratic
  ring

/-- Orthogonal directions have quadratic values summing to the trace. -/
theorem ellipseQuadratic_perpendicular_sum
    (a b d u v : ℝ) :
    ellipseQuadratic a b d u v +
      ellipseQuadratic a b d (-v) u =
      (a + d) * (u ^ 2 + v ^ 2) := by
  unfold ellipseQuadratic
  ring

end SquarePeg
