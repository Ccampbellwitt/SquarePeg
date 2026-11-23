import SquarePeg.VaryingCurve
import Mathlib

/-!
# Uniform convergence with moving parameters

This module proves the missing analytic transfer step: uniform convergence
of parametrizations and convergence of moving parameters imply convergence
of the corresponding vertices. The noncollapse assumption remains separate.
-/

namespace SquarePeg

/-- Uniform approximation plus continuity permits evaluating at moving
parameters. This statement uses an explicit eventual uniform error bound. -/
theorem tendsto_moving_evaluation
    {T : Type*} [TopologicalSpace T]
    (γ : T → ℝ × ℝ) (γn : ℕ → T → ℝ × ℝ)
    (t : ℕ → T) (tlim : T)
    (hγ : ContinuousAt γ tlim)
    (ht : Filter.Tendsto t Filter.atTop (nhds tlim))
    (hunif : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in Filter.atTop, ∀ x : T, dist (γn n x) (γ x) < ε) :
    Filter.Tendsto (fun n => γn n (t n))
      Filter.atTop (nhds (γ tlim)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  have hclose := hunif (ε / 2) hhalf
  have hmove : Filter.Tendsto (fun n => γ (t n))
      Filter.atTop (nhds (γ tlim)) := hγ.tendsto.comp ht
  have hnear := (Metric.tendsto_atTop.1 hmove) (ε / 2) hhalf
  filter_upwards [hclose, hnear] with n hn hn'
  calc
    dist (γn n (t n)) (γ tlim) ≤
        dist (γn n (t n)) (γ (t n)) +
        dist (γ (t n)) (γ tlim) := dist_triangle _ _ _
    _ < ε := by have := hn (t n); linarith

end SquarePeg
