import SquarePeg.TipPatch

/-! # Two record levels bar a connected collapse -/

noncomputable section
namespace SquarePeg.TipRecords
open Set Real InvariantFour ShortRectangles PhysicalLevel TipPatch

variable {γ : ℝ → ℂ} {t r : ℝ}

/-- At every small enough scale one can put one wall at a first
vertex record and the other at a last vertex record. -/
def Records (γ : ℝ → ℂ) (t r : ℝ) : Prop :=
  ∃ f : Four → ℝ, Continuous f ∧ (∀ q ∈ Rects γ t r, f q ≠ 0) ∧
    ∀ η : ℝ, 0 < η → ∃ u ∈ Ioo (t-η) t, ∃ v ∈ Ioo t (t+η),
      (∀ b d c, t-r < u → c < t+r → OnArc γ u b d c →
        0 < f ((γ u,γ b),(γ d,γ c))) ∧
      (∀ a b d, t-r < a → v < t+r → OnArc γ a b d v →
        f ((γ a,γ b),(γ d,γ v)) < 0)

end SquarePeg.TipRecords
end
