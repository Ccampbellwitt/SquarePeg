import SquarePeg.SideLength
import Mathlib

/-!
# Quantitative noncollapse estimates

A positive lower bound for squared side length prevents both components
of the side vector from being simultaneously small. Conversely, if both
components are small in squared magnitude, the square is small.

These estimates isolate the quantitative hypothesis needed for a later
compactness argument. They do not produce that hypothesis for arbitrary
Jordan curves.
-/

namespace SquarePeg

/-- Componentwise squared bounds control squared side length. -/
theorem sideSq_le_of_component_sq_le (u v δ : ℝ)
    (hu : u ^ 2 ≤ δ) (hv : v ^ 2 ≤ δ) :
    sideSq u v ≤ 2 * δ := by
  unfold sideSq
  linarith

/-- A large square must have at least one large squared side component. -/
theorem component_sq_large_of_sideSq_gt (u v δ : ℝ)
    (h : 2 * δ < sideSq u v) :
    δ < u ^ 2 ∨ δ < v ^ 2 := by
  by_contra hn
  push_neg at hn
  have hbound := sideSq_le_of_component_sq_le u v δ hn.1 hn.2
  linarith

/-- A positive squared side-length lower bound excludes degeneration. -/
theorem nondegenerate_of_sideSq_lower_bound (u v δ : ℝ)
    (hδ : 0 < δ) (h : δ ≤ sideSq u v) :
    u ≠ 0 ∨ v ≠ 0 := by
  apply (sideSq_pos_iff u v).mp
  linarith

/-- If both squared components vanish in the limit of an estimate,
    no fixed positive lower bound on squared side length can hold. -/
theorem no_lower_bound_of_small_components (u v δ : ℝ)
    (hδ : 0 < δ)
    (hu : u ^ 2 ≤ δ / 4)
    (hv : v ^ 2 ≤ δ / 4) :
    sideSq u v < δ := by
  unfold sideSq
  linarith

end SquarePeg
