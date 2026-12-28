import SquarePeg.PairedDepthsRays
import SquarePeg.PairedDepthsOuterIndex
import SquarePeg.PairedDepthsLocalSquare

/-! # Coordinates at a supporting point -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set Real AlignedIncidence

def localPoint (d : Circle) (E : ℂ) (r z : ℝ) : ℂ := E - (d : ℂ) * coords r z

def field (ρ : ℂ → ℝ) (d : Circle) (E : ℂ) (f g : ℝ → ℝ) (s t : ℝ) :=
  Complex.I * residual ρ (localPoint d E s (-f s)) (localPoint d E t (g t))

/-- Signs in an open coordinate box around a graph tip. -/
structure Patch (γ : Circle → ℂ) (ρ : ℂ → ℝ) (d : Circle) (E : ℂ)
    (f g : ℝ → ℝ) (L : ℝ) : Prop where
  size : 0 < L
  left : InCone f
  right : InCone g
  cf : Continuous f
  cg : Continuous g
  zero : ∀ r z : ℝ, |r| < 8*L → |z| < 8*L →
    (localPoint d E r z ∈ range γ ↔ 0 ≤ r ∧ (z = -f r ∨ z = g r))
  inner : ∀ r z : ℝ, |r| < 8*L → |z| < 8*L →
    (0 < ρ (localPoint d E r z) ↔ 0 < r ∧ -f r < z ∧ z < g r)

structure AxisLift (W : ℝ → ℝ → ℂ) (L : ℝ) where
  angle : ℝ × ℝ → ℝ
  continuous : ContinuousOn angle (chart L)
  lift : ∀ p ∈ chart L, Circle.exp (angle p) = bearing (W p.1 p.2)
  horizontal : ∀ y ∈ Ioc 0 L, angle (y,0) ∈ Ioo (-(π/2)) 0
  vertical : ∀ y ∈ Ioc 0 L, angle (0,y) ∈ Ioo (-(π/2)) 0

end SquarePeg.ArcReturn.PairedDepths.Localization
end
