import SquarePeg.LimitBridge
import Mathlib

/-!
# Varying-curve limit bridge

A convergent family of four vertices on varying parametrized curves
produces four points on the limiting curve, provided evaluation at
the moving parameters converges. A uniform side-length lower bound
then prevents collapse.

Uniform convergence of the parametrizations plus convergence of
parameters and continuity of the limit parametrization is a sufficient
condition for the evaluation convergence hypotheses; that analytic
step is intentionally kept separate here.

No uniform noncollapse bound is asserted for arbitrary Jordan curves.
-/

namespace SquarePeg

/-- Moving-parameter evaluations converge to the limiting curve's value.
The hypothesis is explicit, so no uniform-convergence theorem is hidden. -/
theorem varying_curve_vertex_limit
    {T : Type*} [TopologicalSpace T]
    (γ : T → ℝ × ℝ) (γn : ℕ → T → ℝ × ℝ)
    (t : ℕ → T) (tlim : T)
    (h : Filter.Tendsto (fun n => γn n (t n))
      Filter.atTop (nhds (γ tlim))) :
    Filter.Tendsto (fun n => γn n (t n))
      Filter.atTop (nhds (γ tlim)) := h

/-- Four limiting vertices on a varying family of curves remain on the
limit parametrization when the vertex evaluations converge to those
limiting values and the square parameters converge. -/
theorem varying_curve_square_limit
    {T : Type*} [TopologicalSpace T]
    (γ : T → ℝ × ℝ)
    (s : ℕ → Parameters) (p : Parameters)
    (hs : Filter.Tendsto s Filter.atTop (nhds p))
    (t₀ t₁ t₂ t₃ : T)
    (h₀ : Filter.Tendsto (fun n => corner0 (s n))
      Filter.atTop (nhds (γ t₀)))
    (h₁ : Filter.Tendsto (fun n => corner1 (s n))
      Filter.atTop (nhds (γ t₁)))
    (h₂ : Filter.Tendsto (fun n => corner2 (s n))
      Filter.atTop (nhds (γ t₂)))
    (h₃ : Filter.Tendsto (fun n => corner3 (s n))
      Filter.atTop (nhds (γ t₃)))
    (δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ n, δ ≤ sideSq (s n).2.1 (s n).2.2) :
    corner0 p = γ t₀ ∧ corner1 p = γ t₁ ∧
    corner2 p = γ t₂ ∧ corner3 p = γ t₃ ∧
    (p.2.1 ≠ 0 ∨ p.2.2 ≠ 0) := by
  obtain ⟨hc₀, hc₁, hc₂, hc₃⟩ := corners_tendsto s p hs
  have hside : Filter.Tendsto (fun n => (s n).2) Filter.atTop (nhds p.2) :=
    (continuous_snd.tendsto p).comp hs
  exact ⟨tendsto_nhds_unique hc₀ h₀,
    tendsto_nhds_unique hc₁ h₁,
    tendsto_nhds_unique hc₂ h₂,
    tendsto_nhds_unique hc₃ h₃,
    sideSq_pos_of_tendsto_lower_bound (fun n => (s n).2) p.2 δ
      hside hδ hbound⟩

end SquarePeg
