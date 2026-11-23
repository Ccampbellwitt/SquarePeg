import SquarePeg.Geometry
import Mathlib

/-!
# Side lengths and degeneracy of parametrized squares

The square's side vector is (u,v). Its squared side length is u² + v².
The two diagonals have equal squared length, twice the squared side length.

These elementary identities supply a nondegeneracy quantity for later
compactness arguments. They do not establish a uniform positive lower
bound for squares on approximating Jordan curves.
-/

namespace SquarePeg

/-- Squared Euclidean distance between two planar points. -/
def distSq (p q : Point) : ℝ :=
  (p.x - q.x) ^ 2 + (p.y - q.y) ^ 2

/-- The squared side length of a parametrized square. -/
def sideSq (u v : ℝ) : ℝ := u ^ 2 + v ^ 2

theorem side01_sq (a b u v : ℝ) :
    distSq (vertex0 a b u v) (vertex1 a b u v) = sideSq u v := by
  dsimp [distSq, sideSq, vertex0, vertex1]
  ring

theorem side12_sq (a b u v : ℝ) :
    distSq (vertex1 a b u v) (vertex2 a b u v) = sideSq u v := by
  dsimp [distSq, sideSq, vertex1, vertex2]
  ring

theorem side23_sq (a b u v : ℝ) :
    distSq (vertex2 a b u v) (vertex3 a b u v) = sideSq u v := by
  dsimp [distSq, sideSq, vertex2, vertex3]
  ring

theorem side30_sq (a b u v : ℝ) :
    distSq (vertex3 a b u v) (vertex0 a b u v) = sideSq u v := by
  dsimp [distSq, sideSq, vertex3, vertex0]
  ring

theorem diagonal02_sq (a b u v : ℝ) :
    distSq (vertex0 a b u v) (vertex2 a b u v) = 2 * sideSq u v := by
  dsimp [distSq, sideSq, vertex0, vertex2]
  ring

theorem diagonal13_sq (a b u v : ℝ) :
    distSq (vertex1 a b u v) (vertex3 a b u v) = 2 * sideSq u v := by
  dsimp [distSq, sideSq, vertex1, vertex3]
  ring

theorem sideSq_nonneg (u v : ℝ) : 0 ≤ sideSq u v := by
  unfold sideSq
  positivity

theorem sideSq_eq_zero_iff (u v : ℝ) :
    sideSq u v = 0 ↔ u = 0 ∧ v = 0 := by
  unfold sideSq
  constructor
  · intro h
    have hu : u ^ 2 = 0 := by nlinarith [sq_nonneg v]
    have hv : v ^ 2 = 0 := by nlinarith [sq_nonneg u]
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem sideSq_pos_iff (u v : ℝ) :
    0 < sideSq u v ↔ u ≠ 0 ∨ v ≠ 0 := by
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have hz : sideSq u v = 0 := (sideSq_eq_zero_iff u v).2 hn
    linarith
  · intro h
    have hne : sideSq u v ≠ 0 := by
      intro hz
      exact h.elim (fun hu => hu ((sideSq_eq_zero_iff u v).1 hz).1)
        (fun hv => hv ((sideSq_eq_zero_iff u v).1 hz).2)
    exact lt_of_le_of_ne (sideSq_nonneg u v) (Ne.symm hne)

end SquarePeg
