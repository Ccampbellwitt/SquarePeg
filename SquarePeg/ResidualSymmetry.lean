import Mathlib

/-!
# Four-vertex residual symmetry

Algebraic lemmas for the four signed boundary residuals used in the
Square Peg research notes (phases 50–55).

These are identities for arbitrary real values, not an existence proof
for an inscribed square.
-/

namespace SquarePeg

noncomputable def residualAverage (g₀ g₁ g₂ g₃ : ℝ) : ℝ :=
  (g₀ + g₁ + g₂ + g₃) / 4

noncomputable def residualOpposite₀ (g₀ g₂ : ℝ) : ℝ :=
  (g₀ - g₂) / 2

noncomputable def residualOpposite₁ (g₁ g₃ : ℝ) : ℝ :=
  (g₁ - g₃) / 2

noncomputable def residualAlternating (g₀ g₁ g₂ g₃ : ℝ) : ℝ :=
  (g₀ - g₁ + g₂ - g₃) / 4

theorem residualAverage_rotate (g₀ g₁ g₂ g₃ : ℝ) :
    residualAverage g₁ g₂ g₃ g₀ =
      residualAverage g₀ g₁ g₂ g₃ := by
  unfold residualAverage
  ring

theorem residualOpposite₀_rotate (g₀ g₁ g₂ g₃ : ℝ) :
    residualOpposite₀ g₁ g₃ =
      residualOpposite₁ g₁ g₃ := by
  rfl

theorem residualOpposite₁_rotate (g₀ g₁ g₂ g₃ : ℝ) :
    residualOpposite₁ g₂ g₀ =
      -residualOpposite₀ g₀ g₂ := by
  unfold residualOpposite₁ residualOpposite₀
  ring

theorem residualAlternating_rotate (g₀ g₁ g₂ g₃ : ℝ) :
    residualAlternating g₁ g₂ g₃ g₀ =
      -residualAlternating g₀ g₁ g₂ g₃ := by
  unfold residualAlternating
  ring

theorem residuals_zero_iff (g₀ g₁ g₂ g₃ : ℝ) :
    (residualAverage g₀ g₁ g₂ g₃ = 0 ∧
      residualOpposite₀ g₀ g₂ = 0 ∧
      residualOpposite₁ g₁ g₃ = 0 ∧
      residualAlternating g₀ g₁ g₂ g₃ = 0) ↔
    (g₀ = 0 ∧ g₁ = 0 ∧ g₂ = 0 ∧ g₃ = 0) := by
  unfold residualAverage residualOpposite₀
    residualOpposite₁ residualAlternating
  constructor
  · rintro ⟨ha, hb, hd, he⟩
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · linarith
    · linarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num

end SquarePeg
