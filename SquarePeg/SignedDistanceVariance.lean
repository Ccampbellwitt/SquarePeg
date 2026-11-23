import Mathlib

/-!
# Signed-distance imbalance: algebraic identities

These statements apply to any four real numbers. They do not assert
that the numbers arise from a Jordan curve, that equal-distance
configurations exist, or that a nondegenerate inscribed square exists.

For signed distances g₀,...,g₃, the mean A and three imbalance
coordinates B,D,E give an orthogonal decomposition of the variance.
-/

namespace SquarePeg

/-- Mean of four real values. -/
noncomputable def distanceMean (g₀ g₁ g₂ g₃ : ℝ) : ℝ :=
  (g₀ + g₁ + g₂ + g₃) / 4

/-- Difference between the first pair of opposite vertices. -/
noncomputable def oppositeImbalance₀ (g₀ g₂ : ℝ) : ℝ := (g₀ - g₂) / 2

/-- Difference between the second pair of opposite vertices. -/
noncomputable def oppositeImbalance₁ (g₁ g₃ : ℝ) : ℝ := (g₁ - g₃) / 2

/-- Alternating imbalance between the two opposite pairs. -/
noncomputable def alternatingImbalance (g₀ g₁ g₂ g₃ : ℝ) : ℝ :=
  (g₀ - g₁ + g₂ - g₃) / 4

/-- The sum of squared deviations from the mean decomposes exactly
into the two opposite-pair imbalances and alternating imbalance. -/
theorem signedDistance_variance_identity (g₀ g₁ g₂ g₃ : ℝ) :
    let A := distanceMean g₀ g₁ g₂ g₃
    let B := oppositeImbalance₀ g₀ g₂
    let D := oppositeImbalance₁ g₁ g₃
    let E := alternatingImbalance g₀ g₁ g₂ g₃
    (g₀ - A) ^ 2 + (g₁ - A) ^ 2 +
      (g₂ - A) ^ 2 + (g₃ - A) ^ 2 =
      2 * B ^ 2 + 2 * D ^ 2 + 4 * E ^ 2 := by
  dsimp [distanceMean, oppositeImbalance₀,
    oppositeImbalance₁, alternatingImbalance]
  ring

end SquarePeg
