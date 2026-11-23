import SquarePeg.UniformCurve
import Mathlib

/-!
# Conditional approximation theorem

Uniform convergence of curve parametrizations, convergence of four
moving parameter sequences, convergence of square parameters, and a
uniform positive squared side-length bound imply a nondegenerate square
on the limit curve.

The positive lower bound is a hypothesis, not a consequence of uniform
convergence. The arbitrary Jordan-curve square peg problem remains open.
-/

namespace SquarePeg

theorem square_limit_of_uniform_approximation
    {T : Type*} [TopologicalSpace T]
    (γ : T → ℝ × ℝ) (γn : ℕ → T → ℝ × ℝ)
    (hγ : Continuous γ)
    (hunif : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in Filter.atTop, ∀ x : T, dist (γn n x) (γ x) < ε)
    (s : ℕ → Parameters) (p : Parameters)
    (hs : Filter.Tendsto s Filter.atTop (nhds p))
    (t₀ t₁ t₂ t₃ : ℕ → T)
    (u₀ u₁ u₂ u₃ : T)
    (ht₀ : Filter.Tendsto t₀ Filter.atTop (nhds u₀))
    (ht₁ : Filter.Tendsto t₁ Filter.atTop (nhds u₁))
    (ht₂ : Filter.Tendsto t₂ Filter.atTop (nhds u₂))
    (ht₃ : Filter.Tendsto t₃ Filter.atTop (nhds u₃))
    (hv₀ : ∀ n, corner0 (s n) = γn n (t₀ n))
    (hv₁ : ∀ n, corner1 (s n) = γn n (t₁ n))
    (hv₂ : ∀ n, corner2 (s n) = γn n (t₂ n))
    (hv₃ : ∀ n, corner3 (s n) = γn n (t₃ n))
    (δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ n, δ ≤ sideSq (s n).2.1 (s n).2.2) :
    corner0 p = γ u₀ ∧ corner1 p = γ u₁ ∧
    corner2 p = γ u₂ ∧ corner3 p = γ u₃ ∧
    (p.2.1 ≠ 0 ∨ p.2.2 ≠ 0) := by
  have h₀ := tendsto_moving_evaluation γ γn t₀ u₀
    (hγ.continuousAt) ht₀ hunif
  have h₁ := tendsto_moving_evaluation γ γn t₁ u₁
    (hγ.continuousAt) ht₁ hunif
  have h₂ := tendsto_moving_evaluation γ γn t₂ u₂
    (hγ.continuousAt) ht₂ hunif
  have h₃ := tendsto_moving_evaluation γ γn t₃ u₃
    (hγ.continuousAt) ht₃ hunif
  have hc₀ : Filter.Tendsto (fun n => corner0 (s n))
      Filter.atTop (nhds (γ u₀)) := by
    simpa only [hv₀] using h₀
  have hc₁ : Filter.Tendsto (fun n => corner1 (s n))
      Filter.atTop (nhds (γ u₁)) := by
    simpa only [hv₁] using h₁
  have hc₂ : Filter.Tendsto (fun n => corner2 (s n))
      Filter.atTop (nhds (γ u₂)) := by
    simpa only [hv₂] using h₂
  have hc₃ : Filter.Tendsto (fun n => corner3 (s n))
      Filter.atTop (nhds (γ u₃)) := by
    simpa only [hv₃] using h₃
  exact varying_curve_square_limit γ s p hs u₀ u₁ u₂ u₃
    hc₀ hc₁ hc₂ hc₃ δ hδ hbound

end SquarePeg
