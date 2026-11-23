import SquarePeg.Geometry
import Mathlib

/-!
# A Lipschitz-graph obstruction to nondegenerate squares

For a graph with Lipschitz constant L < 1, perpendicular sides of a
square cannot both connect points of the graph unless both side-vector
components vanish. The argument uses only three square vertices.
-/

namespace SquarePeg

/-- Pairwise vertical displacement is bounded by L times horizontal displacement. -/
def GraphLipschitz (S : Set Point) (L : ℝ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, |p.y - q.y| ≤ L * |p.x - q.x|

/-- Two perpendicular side inequalities force the side vector to vanish. -/
theorem perpendicular_bounds_force_zero (u v L : ℝ)
    (hL : L < 1)
    (hu : |u| ≤ L * |v|)
    (hv : |v| ≤ L * |u|) : u = 0 ∧ v = 0 := by
  have hsum : |u| + |v| ≤ L * (|u| + |v|) := by
    nlinarith [hu, hv]
  have hnonneg : 0 ≤ |u| + |v| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hzero : |u| + |v| = 0 := by
    by_contra hn
    have hpos : 0 < |u| + |v| := lt_of_le_of_ne hnonneg (Ne.symm hn)
    have hstrict : L * (|u| + |v|) < 1 * (|u| + |v|) :=
      mul_lt_mul_of_pos_right hL hpos
    nlinarith
  have hu0 : |u| = 0 := by
    have hunonneg : 0 ≤ |u| := abs_nonneg u
    have hvnonneg : 0 ≤ |v| := abs_nonneg v
    linarith
  have hv0 : |v| = 0 := by
    have hunonneg : 0 ≤ |u| := abs_nonneg u
    linarith
  exact ⟨abs_eq_zero.mp hu0, abs_eq_zero.mp hv0⟩

/-- No nondegenerate square has even these three vertices on a graph of slope < 1. -/
theorem no_square_on_small_lipschitz_graph
    (S : Set Point) (a b u v L : ℝ)
    (hgraph : GraphLipschitz S L)
    (hL : L < 1)
    (h0 : vertex0 a b u v ∈ S)
    (h1 : vertex1 a b u v ∈ S)
    (h3 : vertex3 a b u v ∈ S)
    (hnonzero : u ≠ 0 ∨ v ≠ 0) : False := by
  have h01 := hgraph (vertex1 a b u v) h1 (vertex0 a b u v) h0
  have h03 := hgraph (vertex3 a b u v) h3 (vertex0 a b u v) h0
  have hv : |v| ≤ L * |u| := by
    simpa [GraphLipschitz, vertex0, vertex1] using h01
  have hu : |u| ≤ L * |v| := by
    simpa [GraphLipschitz, vertex0, vertex3, abs_neg] using h03
  obtain ⟨rfl, rfl⟩ := perpendicular_bounds_force_zero u v L hL hu hv
  rcases hnonzero with h | h <;> exact h rfl

end SquarePeg
