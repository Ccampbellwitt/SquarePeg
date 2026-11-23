import SquarePeg.LocalCollapseLocation
import Mathlib

/-!
# The exceptional locus for square collapse

This module packages the local graph obstruction into a pointwise
regularity predicate for a *sequence* of approximating curves.
Any limit point of a collapsing nondegenerate square family must
lie outside this regular locus. No claim is made that every point
of an arbitrary Jordan curve is regular.
-/

namespace SquarePeg

def UniformChartRegularAt (C : ℕ → Set Point) (p : Point) : Prop :=
  ∃ (region : Set Point) (L : ℝ),
    IsOpen region ∧ p ∈ region ∧ L < 1 ∧
      (∀ᶠ n in Filter.atTop, LocallyGraphLipschitz (C n) region L)

def UniformChartExceptional (C : ℕ → Set Point) : Set Point :=
  {p | ¬ UniformChartRegularAt C p}

theorem square_collapse_limit_mem_exceptional
    (C : ℕ → Set Point) (p : Point)
    (a b u v : ℕ → ℝ)
    (h0C : ∀ᶠ n in Filter.atTop,
      vertex0 (a n) (b n) (u n) (v n) ∈ C n)
    (h1C : ∀ᶠ n in Filter.atTop,
      vertex1 (a n) (b n) (u n) (v n) ∈ C n)
    (h3C : ∀ᶠ n in Filter.atTop,
      vertex3 (a n) (b n) (u n) (v n) ∈ C n)
    (ht0 : Filter.Tendsto
      (fun n => vertex0 (a n) (b n) (u n) (v n))
      Filter.atTop (nhds p))
    (ht1 : Filter.Tendsto
      (fun n => vertex1 (a n) (b n) (u n) (v n))
      Filter.atTop (nhds p))
    (ht3 : Filter.Tendsto
      (fun n => vertex3 (a n) (b n) (u n) (v n))
      Filter.atTop (nhds p))
    (hnonzero : ∀ᶠ n in Filter.atTop,
      u n ≠ 0 ∨ v n ≠ 0) :
    p ∈ UniformChartExceptional C := by
  intro hregular
  obtain ⟨region, L, hopen, hp, hL, hgraph⟩ := hregular
  exact no_square_collapse_at_uniform_chart_point
    C region p a b u v L hopen hp hL hgraph
    h0C h1C h3C ht0 ht1 ht3 hnonzero

end SquarePeg
