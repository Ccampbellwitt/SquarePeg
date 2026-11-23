import SquarePeg.ConditionalExtraction
import SquarePeg.Approximation
import Mathlib

/-!
# Subsequence extraction on uniformly approximating curves

This combines bounded square parameters with the existing moving-curve
limit theorem. Four vertex parameter sequences are assumed convergent,
and a uniform positive squared-side lower bound is assumed. Neither
assumption is derived for arbitrary Jordan curves.
-/

namespace SquarePeg

/-- A bounded sequence of squares inscribed in uniformly approximating
parametrized curves has a nondegenerate limit square on the target curve,
provided the vertex parameters converge and sides do not collapse. -/
theorem moving_curve_nondegenerate_subsequence
    {T : Type*} [TopologicalSpace T]
    (γ : T → ℝ × ℝ) (γn : ℕ → T → ℝ × ℝ)
    (hγ : Continuous γ)
    (hunif : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in Filter.atTop, ∀ x : T, dist (γn n x) (γ x) < ε)
    (s : ℕ → Parameters) (A B U V δ : ℝ)
    (hbox : ∀ n, s n ∈ parameterBox A B U V)
    (hδ : 0 < δ)
    (hbound : ∀ n, δ ≤ sideSq (s n).2.1 (s n).2.2)
    (t₀ t₁ t₂ t₃ : ℕ → T) (u₀ u₁ u₂ u₃ : T)
    (ht₀ : Filter.Tendsto t₀ Filter.atTop (nhds u₀))
    (ht₁ : Filter.Tendsto t₁ Filter.atTop (nhds u₁))
    (ht₂ : Filter.Tendsto t₂ Filter.atTop (nhds u₂))
    (ht₃ : Filter.Tendsto t₃ Filter.atTop (nhds u₃))
    (hv₀ : ∀ n, corner0 (s n) = γn n (t₀ n))
    (hv₁ : ∀ n, corner1 (s n) = γn n (t₁ n))
    (hv₂ : ∀ n, corner2 (s n) = γn n (t₂ n))
    (hv₃ : ∀ n, corner3 (s n) = γn n (t₃ n)) :
    ∃ p ∈ parameterBox A B U V,
      corner0 p = γ u₀ ∧ corner1 p = γ u₁ ∧
      corner2 p = γ u₂ ∧ corner3 p = γ u₃ ∧
      (p.2.1 ≠ 0 ∨ p.2.2 ≠ 0) := by
  obtain ⟨p, hp, k, hk, hlim, _⟩ :=
    parameterBox_nondegenerate_subsequence s A B U V δ hbox hδ hbound
  have hktop : Filter.Tendsto k Filter.atTop Filter.atTop :=
    hk.tendsto_atTop
  have hunifk : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in Filter.atTop, ∀ x : T,
        dist (γn (k n) x) (γ x) < ε := by
    intro ε hε
    exact hktop.eventually (hunif ε hε)
  have hresult := square_limit_of_uniform_approximation
    γ (fun n => γn (k n)) hγ hunifk (s ∘ k) p hlim
    (t₀ ∘ k) (t₁ ∘ k) (t₂ ∘ k) (t₃ ∘ k)
    u₀ u₁ u₂ u₃
    (ht₀.comp hktop) (ht₁.comp hktop)
    (ht₂.comp hktop) (ht₃.comp hktop)
    (fun n => hv₀ (k n)) (fun n => hv₁ (k n))
    (fun n => hv₂ (k n)) (fun n => hv₃ (k n))
    δ hδ (fun n => hbound (k n))
  exact ⟨p, hp, hresult⟩

end SquarePeg
