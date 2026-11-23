import SquarePeg.SideLength
import Mathlib

/-!
# Normalization of nondegenerate squares

A positive scale turns a square with side vector (u,v) into a
square with side vector (u/s,v/s). Choosing s² = u²+v²
gives squared side length one. This algebraic normalization does
not assert compactness or regularity of the rescaled curves.
-/

namespace SquarePeg

/-- Translate by the base vertex and divide by a positive scale. -/
noncomputable def normalizePoint (a b scale : ℝ) (p : Point) : Point :=
  ⟨(p.x - a) / scale, (p.y - b) / scale⟩

theorem normalize_vertex0 (a b u v scale : ℝ) (hs : scale ≠ 0) :
    normalizePoint a b scale (vertex0 a b u v) =
      vertex0 0 0 (u / scale) (v / scale) := by
  apply Point.mk.injEq.mpr
  constructor <;> simp [normalizePoint, vertex0]

theorem normalize_vertex1 (a b u v scale : ℝ) (hs : scale ≠ 0) :
    normalizePoint a b scale (vertex1 a b u v) =
      vertex1 0 0 (u / scale) (v / scale) := by
  apply Point.mk.injEq.mpr
  constructor <;> simp [normalizePoint, vertex1] <;> ring

theorem normalize_vertex2 (a b u v scale : ℝ) (hs : scale ≠ 0) :
    normalizePoint a b scale (vertex2 a b u v) =
      vertex2 0 0 (u / scale) (v / scale) := by
  apply Point.mk.injEq.mpr
  constructor <;> dsimp [normalizePoint, vertex2] <;> ring

theorem normalize_vertex3 (a b u v scale : ℝ) (hs : scale ≠ 0) :
    normalizePoint a b scale (vertex3 a b u v) =
      vertex3 0 0 (u / scale) (v / scale) := by
  apply Point.mk.injEq.mpr
  constructor <;> dsimp [normalizePoint, vertex3] <;> ring

theorem normalized_sideSq_one (u v scale : ℝ)
    (hs : scale ≠ 0) (hscale : scale ^ 2 = sideSq u v) :
    sideSq (u / scale) (v / scale) = 1 := by
  calc
    sideSq (u / scale) (v / scale) = sideSq u v / scale ^ 2 := by
      unfold sideSq
      ring
    _ = 1 := by
      rw [← hscale]
      exact div_self (pow_ne_zero 2 hs)

end SquarePeg
