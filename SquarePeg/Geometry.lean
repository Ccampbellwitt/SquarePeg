import Mathlib

/-!
# Algebraic square detector

A square is parametrized by a base vertex (a,b) and a side vector (u,v).
The counterclockwise quarter-turn of (u,v) is (-v,u).
These identities are purely algebraic; no Jordan-curve theorem is claimed.
-/

namespace SquarePeg

structure Point where
  x : ℝ
  y : ℝ

def vertex0 (a b u v : ℝ) : Point := ⟨a, b⟩
def vertex1 (a b u v : ℝ) : Point := ⟨a + u, b + v⟩
def vertex2 (a b u v : ℝ) : Point := ⟨a + u - v, b + v + u⟩
def vertex3 (a b u v : ℝ) : Point := ⟨a - v, b + u⟩

def detectorAx (p₀ p₁ p₂ p₃ : Point) : ℝ :=
  p₀.x + p₂.x - p₁.x - p₃.x

def detectorAy (p₀ p₁ p₂ p₃ : Point) : ℝ :=
  p₀.y + p₂.y - p₁.y - p₃.y

def detectorBx (p₀ p₁ p₂ p₃ : Point) : ℝ :=
  p₂.x - p₀.x - (p₃.y - p₁.y)

def detectorBy (p₀ p₁ p₂ p₃ : Point) : ℝ :=
  p₂.y - p₀.y + (p₃.x - p₁.x)

theorem square_detector_Ax_zero (a b u v : ℝ) :
    detectorAx (vertex0 a b u v) (vertex1 a b u v)
      (vertex2 a b u v) (vertex3 a b u v) = 0 := by
  dsimp [detectorAx, vertex0, vertex1, vertex2, vertex3]
  ring

theorem square_detector_Ay_zero (a b u v : ℝ) :
    detectorAy (vertex0 a b u v) (vertex1 a b u v)
      (vertex2 a b u v) (vertex3 a b u v) = 0 := by
  dsimp [detectorAy, vertex0, vertex1, vertex2, vertex3]
  ring

theorem square_detector_Bx_zero (a b u v : ℝ) :
    detectorBx (vertex0 a b u v) (vertex1 a b u v)
      (vertex2 a b u v) (vertex3 a b u v) = 0 := by
  dsimp [detectorBx, vertex0, vertex1, vertex2, vertex3]
  ring

theorem square_detector_By_zero (a b u v : ℝ) :
    detectorBy (vertex0 a b u v) (vertex1 a b u v)
      (vertex2 a b u v) (vertex3 a b u v) = 0 := by
  dsimp [detectorBy, vertex0, vertex1, vertex2, vertex3]
  ring

end SquarePeg
