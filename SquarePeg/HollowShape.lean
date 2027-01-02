import SquarePeg.HollowPitch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Outermost corner of an inscribed square

Use squared radius and signed area about the center. At an outermost
corner the two incident sides turn in opposite angular directions.
This is a statement about the actual points, with no winding inputs.
-/

noncomputable section
namespace SquarePeg.Hollow
open Real

abbrev V := ℝ × ℝ

def level (x : V) : ℝ := x.1^2 + x.2^2

def cross (x y : V) : ℝ := x.1*y.2 - x.2*y.1

def point (f : ℝ → ℝ) (a : ℝ) : V :=
  (√(1+a) * cos (f a), √(1+a) * sin (f a))

/-- A, B, D, C in positive cyclic order. -/
structure Quad (x y z t : V) : Prop where
  ne : x ≠ y
  zx : z.1 = x.1 - (y.2-x.2)
  zy : z.2 = x.2 + (y.1-x.1)
  tx : t.1 = y.1 - (y.2-x.2)
  ty : t.2 = y.2 + (y.1-x.1)

variable {x y z t : V} {f : ℝ → ℝ} {a b c d : ℝ}

theorem Quad.next (h : Quad x y z t) : Quad y t x z := by
  obtain ⟨hn,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨?_,by linarith,by linarith,by linarith,by linarith⟩
  intro e
  apply hn
  rw [← e] at h₃ h₄
  exact Prod.ext (by linarith) (by linarith)

theorem Quad.sum (h : Quad x y z t) : level x + level t = level y + level z := by
  unfold level
  rw [h.zx,h.zy,h.tx,h.ty]
  ring

theorem Quad.side_pos (h : Quad x y z t) : 0 < level (y-x) := by
  simp only [level,Prod.fst_sub,Prod.snd_sub]
  by_cases he : y.1 = x.1
  · have h' : y.2 ≠ x.2 := fun e => h.ne (Prod.ext he e).symm
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h'))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) (sq_nonneg _)

theorem Quad.lower (h : Quad x y z t) :
    level x - level z = 2 * cross x y - level (y-x) := by
  simp only [level,cross,Prod.fst_sub,Prod.snd_sub,h.zx,h.zy]
  ring

theorem Quad.upper (h : Quad x y z t) :
    level x - level y = -2 * cross x z - level (y-x) := by
  simp only [level,cross,Prod.fst_sub,Prod.snd_sub,h.zx,h.zy]
  ring

theorem level_point (f : ℝ → ℝ) (ha : 0 < a) : level (point f a) = 1 + a := by
  simp only [point,level,mul_pow,sq_sqrt (show 0 ≤ 1+a by linarith)]
  rw [← mul_add,cos_sq_add_sin_sq,mul_one]

theorem cross_point (f : ℝ → ℝ) (a b : ℝ) :
    cross (point f a) (point f b) = -(√(1+a)*√(1+b)) * sin (f a - f b) := by
  simp only [cross,point,sin_sub]
  ring

end SquarePeg.Hollow
