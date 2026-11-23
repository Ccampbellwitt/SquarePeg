import SquarePeg.Lipschitz
import Mathlib

/-!
# Local graph exclusion

The graph barrier can be applied locally: if a region of a curve obeys
one common Lipschitz estimate with constant L < 1, no nondegenerate
square can have its base and two adjacent vertices in that region.

This is a conditional local obstruction, not a universal lower bound
for arbitrary Jordan curves or their approximations.
-/

namespace SquarePeg

/-- A Lipschitz estimate restricted to points of a curve inside a region. -/
def LocallyGraphLipschitz (C region : Set Point) (L : ℝ) : Prop :=
  GraphLipschitz (C ∩ region) L

/-- A nondegenerate square cannot have three relevant vertices inside a
single local chart satisfying a slope bound strictly below one. -/
theorem no_square_in_local_graph_chart
    (C region : Set Point) (a b u v L : ℝ)
    (hgraph : LocallyGraphLipschitz C region L)
    (hL : L < 1)
    (h0C : vertex0 a b u v ∈ C)
    (h1C : vertex1 a b u v ∈ C)
    (h3C : vertex3 a b u v ∈ C)
    (h0R : vertex0 a b u v ∈ region)
    (h1R : vertex1 a b u v ∈ region)
    (h3R : vertex3 a b u v ∈ region)
    (hnonzero : u ≠ 0 ∨ v ≠ 0) : False := by
  apply no_square_on_small_lipschitz_graph (C ∩ region) a b u v L hgraph hL
  · exact ⟨h0C, h0R⟩
  · exact ⟨h1C, h1R⟩
  · exact ⟨h3C, h3R⟩
  · exact hnonzero

/-- A whole family of nondegenerate squares cannot be contained in
the same local chart if every approximating curve satisfies the same
Lipschitz bound there. -/
theorem no_family_of_squares_in_uniform_graph_chart
    (C : ℕ → Set Point) (region : Set Point)
    (a b u v : ℕ → ℝ) (L : ℝ)
    (hgraph : ∀ n, LocallyGraphLipschitz (C n) region L)
    (hL : L < 1)
    (h0 : ∀ n, vertex0 (a n) (b n) (u n) (v n) ∈ C n ∩ region)
    (h1 : ∀ n, vertex1 (a n) (b n) (u n) (v n) ∈ C n ∩ region)
    (h3 : ∀ n, vertex3 (a n) (b n) (u n) (v n) ∈ C n ∩ region)
    (hnonzero : ∀ n, u n ≠ 0 ∨ v n ≠ 0) : False := by
  have h := no_square_on_small_lipschitz_graph
    (C 0 ∩ region) (a 0) (b 0) (u 0) (v 0) L
    (hgraph 0) hL (h0 0) (h1 0) (h3 0) (hnonzero 0)
  exact h

end SquarePeg
