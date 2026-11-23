import SquarePeg.ConditionalExtraction
import Mathlib

/-!
# Closed-curve subsequential limit bridge

A sequence of square configurations with all four corners on a fixed
closed set has a subsequential limit with all corners on that set.
A uniform positive squared-side bound makes the limit nondegenerate.

This theorem does not assert that arbitrary Jordan curves admit such
a uniform positive bound.
-/

namespace SquarePeg

/-- Closedness transfers four-corner incidence to a nondegenerate
subsequential limit, conditional on boundedness and noncollapse. -/
theorem closed_set_nondegenerate_square_limit
    (C : Set (ℝ × ℝ)) (hC : IsClosed C)
    (s : ℕ → Parameters) (A B U V δ : ℝ)
    (hbox : ∀ n, s n ∈ parameterBox A B U V)
    (hδ : 0 < δ)
    (hbound : ∀ n, δ ≤ sideSq (s n).2.1 (s n).2.2)
    (h₀ : ∀ n, corner0 (s n) ∈ C)
    (h₁ : ∀ n, corner1 (s n) ∈ C)
    (h₂ : ∀ n, corner2 (s n) ∈ C)
    (h₃ : ∀ n, corner3 (s n) ∈ C) :
    ∃ p ∈ parameterBox A B U V,
      corner0 p ∈ C ∧ corner1 p ∈ C ∧
      corner2 p ∈ C ∧ corner3 p ∈ C ∧
      (p.2.1 ≠ 0 ∨ p.2.2 ≠ 0) := by
  obtain ⟨p, hp, k, hk, hlim, hnonzero⟩ :=
    parameterBox_nondegenerate_subsequence s A B U V δ hbox hδ hbound
  have hc := corners_tendsto (s ∘ k) p hlim
  have hp₀ : corner0 p ∈ C :=
    hC.mem_of_tendsto hc.1 (Filter.Eventually.of_forall (fun n => h₀ (k n)))
  have hp₁ : corner1 p ∈ C :=
    hC.mem_of_tendsto hc.2.1 (Filter.Eventually.of_forall (fun n => h₁ (k n)))
  have hp₂ : corner2 p ∈ C :=
    hC.mem_of_tendsto hc.2.2.1 (Filter.Eventually.of_forall (fun n => h₂ (k n)))
  have hp₃ : corner3 p ∈ C :=
    hC.mem_of_tendsto hc.2.2.2 (Filter.Eventually.of_forall (fun n => h₃ (k n)))
  exact ⟨p, hp, hp₀, hp₁, hp₂, hp₃, hnonzero⟩

end SquarePeg
