import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Local orientations for the side, diagonal and middle triangle counts.
The normal rows use the actual tangent vectors, with no unit-speed hypothesis.
The passage to degree on a window is in the accompanying research note. -/

namespace SquarePeg.OrientedWindow

section Order

variable {ι : Type*} [LinearOrder ι]

def rise (x y : ι) : ℤ := if x < y then 1 else 0

/-- Signed choice between the ABC and CBA sections. -/
def middle (x y z : ι) : ℤ :=
  if x < y ∧ y < z then 1 else if y < x ∧ z < y then -1 else 0

theorem middle_eq {x y z : ι} (h : x ≠ y) (k : y ≠ z) :
    middle x y z = rise x y + rise y z - 1 := by
  rcases lt_or_gt_of_ne h with a|a <;> rcases lt_or_gt_of_ne k with b|b <;>
    simp [middle, rise, a, b, not_lt_of_ge a.le, not_lt_of_ge b.le]

theorem opposite {x y : ι} (h : x ≠ y) : rise x y + rise y x = 1 := by
  rcases lt_or_gt_of_ne h with a|a <;> simp [rise, a, not_lt_of_ge a.le]

/-- Sum over all cyclic reindexings of one geometric square.
No agreement between geometric and parameter order is required. -/
theorem orbit_sum {a b c d : ι}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    middle a b d - middle b c a + middle c d b - middle d a c =
    rise a b - rise b c + rise c d - rise d a := by
  rw [middle_eq hab hbd, middle_eq hbc hac.symm,
    middle_eq hcd hbd.symm, middle_eq hda hac]
  linarith only [opposite hac, opposite hbd]

end Order

open Complex
noncomputable section

/-- Scaled left normal to x evaluated on y. -/
def det (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

/-- Four tangent velocities are listed in counterclockwise vertex order. -/
def side (a b c d : ℂ) : ℝ :=
  det d ((1 - I) * a) * det c ((1 + I) * b) - det d (I * b) * det c (-I * a)

def diagonal (a b c d : ℂ) : ℝ :=
  let α := (1 + I) / 2
  let β := (1 - I) / 2
  det a (β * b) * det c (β * d) - det a (α * d) * det c (α * b)

/-- Determinant with a complex equation followed by a real residual.
The arguments give the three complex and then the three real entries. -/
def jac (x y z : ℂ) (u v w : ℝ) : ℝ :=
  u * det y z - v * det x z + w * det x y

def triangle (a b c d : ℂ) : ℝ :=
  jac ((I - 1) * a) (-I * b) d (-det c a) (det c b) (det c d)

theorem side_rotate (a b c d : ℂ) : side b c d a = -side a b c d := by
  simp [side, det]
  ring

theorem diagonal_eq (a b c d : ℂ) : 2 * diagonal a b c d = side a b c d := by
  simp [side, diagonal, det]
  ring

theorem triangle_eq (a b c d : ℂ) : triangle a b c d = -side a b c d := by
  simp [side, triangle, jac, det]
  ring

/-- At A(s), B(s+th), C(s+h) take the columns in order s,t,h. -/
theorem abc (x y z : ℂ) (u v w h t : ℝ) :
    jac (x+y+z) (h*y) (t*y+z) (u+v+w) (h*v) (t*v+w) =
    h * jac x y z u v w := by
  simp [jac, det]
  ring

/-- At A(s+h), B(s+th), C(s) the h-column changes. -/
theorem cba (x y z : ℂ) (u v w h t : ℝ) :
    jac (x+y+z) (h*y) (x+t*y) (u+v+w) (h*v) (u+t*v) =
    -h * jac x y z u v w := by
  simp [jac, det]
  ring

end
end SquarePeg.OrientedWindow
