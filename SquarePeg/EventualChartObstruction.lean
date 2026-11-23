import SquarePeg.LocalGraph
import Mathlib

/-!
# Eventual local chart obstruction

The local graph exclusion remains valid when its hypotheses hold only
eventually along an approximation sequence. This is a conditional
obstruction, not a uniform noncollapse theorem for arbitrary Jordan curves.
-/

namespace SquarePeg

/-- No sequence of nondegenerate inscribed squares can eventually have
three relevant vertices in a uniformly flat chart. The chart hypotheses
need hold only eventually, not for every index. -/
theorem no_eventual_squares_in_uniform_graph_chart
    (C : ℕ → Set Point) (region : Set Point)
    (a b u v : ℕ → ℝ) (L : ℝ)
    (hL : L < 1)
    (hgraph : ∀ᶠ n in Filter.atTop,
      LocallyGraphLipschitz (C n) region L)
    (h0 : ∀ᶠ n in Filter.atTop,
      vertex0 (a n) (b n) (u n) (v n) ∈ C n ∩ region)
    (h1 : ∀ᶠ n in Filter.atTop,
      vertex1 (a n) (b n) (u n) (v n) ∈ C n ∩ region)
    (h3 : ∀ᶠ n in Filter.atTop,
      vertex3 (a n) (b n) (u n) (v n) ∈ C n ∩ region)
    (hnonzero : ∀ᶠ n in Filter.atTop,
      u n ≠ 0 ∨ v n ≠ 0) : False := by
  have hall : ∀ᶠ (_n : ℕ) in Filter.atTop, False := by
    filter_upwards [hgraph, h0, h1, h3, hnonzero]
      with n hg hzero hone hthree hnz
    exact no_square_on_small_lipschitz_graph
      (C n ∩ region) (a n) (b n) (u n) (v n) L
      hg hL hzero hone hthree hnz
  obtain ⟨n, hn⟩ := hall.exists
  exact hn

end SquarePeg
