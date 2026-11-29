import Mathlib

/-!
# Configuration-space square defects

Polynomial identities for four planar points. These results are purely
algebraic: they do not assert that every Jordan curve contains a square.
The cyclic relabeling operation changes the sign of the midpoint and
diagonal defects.
-/

namespace SquarePeg

/-- The x-coordinate of the opposite-midpoint defect. -/
def midpointX (x₀ x₁ x₂ x₃ : ℝ) : ℝ := x₀ + x₂ - x₁ - x₃

/-- The y-coordinate of the opposite-midpoint defect. -/
def midpointY (y₀ y₁ y₂ y₃ : ℝ) : ℝ := y₀ + y₂ - y₁ - y₃

/-- The dot product of the two diagonals. -/
def diagonalDot (x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) : ℝ :=
  (x₂ - x₀) * (x₃ - x₁) + (y₂ - y₀) * (y₃ - y₁)

/-- Difference of squared diagonal lengths. -/
def diagonalNormDiff (x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) : ℝ :=
  (x₂ - x₀) ^ 2 + (y₂ - y₀) ^ 2 -
    ((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2)

theorem midpointX_cyclic (x₀ x₁ x₂ x₃ : ℝ) :
    midpointX x₁ x₂ x₃ x₀ = -midpointX x₀ x₁ x₂ x₃ := by
  unfold midpointX
  ring

theorem midpointY_cyclic (y₀ y₁ y₂ y₃ : ℝ) :
    midpointY y₁ y₂ y₃ y₀ = -midpointY y₀ y₁ y₂ y₃ := by
  unfold midpointY
  ring

theorem diagonalDot_cyclic (x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    diagonalDot x₁ y₁ x₂ y₂ x₃ y₃ x₀ y₀ =
      -diagonalDot x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ := by
  unfold diagonalDot
  ring

theorem diagonalNormDiff_cyclic (x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    diagonalNormDiff x₁ y₁ x₂ y₂ x₃ y₃ x₀ y₀ =
      -diagonalNormDiff x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ := by
  unfold diagonalNormDiff
  ring

/-- Squared-norm identity for the perpendicular diagonal relation. -/
theorem perpendicular_diagonals_equal_norm
    (ax ay bx byCoord : ℝ) (hbx : bx = -ay) (hby : byCoord = ax) :
    ax ^ 2 + ay ^ 2 = bx ^ 2 + byCoord ^ 2 := by
  rw [hbx, hby]
  ring

/-- The perpendicular diagonal relation forces zero dot product. -/
theorem perpendicular_diagonals_zero_dot
    (ax ay bx byCoord : ℝ) (hbx : bx = -ay) (hby : byCoord = ax) :
    ax * bx + ay * byCoord = 0 := by
  rw [hbx, hby]
  ring

/-- Complex diagonal defect factorization, expressed in real coordinates. -/
theorem diagonal_defect_factor_real (ax ay bx byCoord : ℝ) :
    (ax ^ 2 + ay ^ 2 - (bx ^ 2 + byCoord ^ 2)) =
      (ax - byCoord) * (ax + byCoord) + (ay + bx) * (ay - bx) := by
  ring

/-- A quantitative relation between an edge and the next edge's defect. -/
theorem next_edge_defect_x (x₀ x₁ x₂ : ℝ) :
    (x₂ - x₁) - (x₁ - x₀) = x₂ - 2 * x₁ + x₀ := by
  ring

end SquarePeg
