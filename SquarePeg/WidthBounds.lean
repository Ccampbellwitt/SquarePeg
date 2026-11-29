import SquarePeg.Geometry
import SquarePeg.SideLength
import Mathlib

/-!
# Width of a square and of a right isosceles triangle

For a unit direction `(p, q)`, write `projDir p q P = p * P.x + q * P.y` for the projection of
`P` onto that direction.

* `square_width_ge`: a square with side vector `(u, v)` has width at least its side length
  `√(u² + v²)` in every direction, so a set lying in a strip of width `w` contains no square
  of side `≥ w` (`side_lt_of_square_in_strip`). This is the geometric fact that
  `Flatness.lean` records as not yet formalized.
* `right_isosceles_width_ge`: the three vertices `vertex0, vertex1, vertex3` (a right isosceles
  triangle with legs equal to the side) have width at least `side / √2` in every direction,
  stated without division as `side ≤ √2 · width`. The bound is sharp: `(u, v) = (1, 0)` and
  direction `(1, 1) / √2`.
* `right_isosceles_far_from_level`: for every level `h`, one of those three vertices projects
  at distance at least `side / (2√2)` from `h`.

These are statements about one square. They do not assert anything about Jordan curves.
-/

namespace SquarePeg

/-- Projection of a point onto the direction `(p, q)`. -/
def projDir (p q : ℝ) (P : Point) : ℝ := p * P.x + q * P.y

/-- The four vertices of the square with base vertex `(a, b)` and side vector `(u, v)`. -/
def squareVertices (a b u v : ℝ) : Set Point :=
  {vertex0 a b u v, vertex1 a b u v, vertex2 a b u v, vertex3 a b u v}

/-- The right isosceles triangle `vertex0, vertex1, vertex3` of that square. -/
def rightIsoscelesVertices (a b u v : ℝ) : Set Point :=
  {vertex0 a b u v, vertex1 a b u v, vertex3 a b u v}

lemma projDir_vertex1_sub (p q a b u v : ℝ) :
    projDir p q (vertex1 a b u v) - projDir p q (vertex0 a b u v) = p * u + q * v := by
  simp only [projDir, vertex0, vertex1]; ring

lemma projDir_vertex3_sub (p q a b u v : ℝ) :
    projDir p q (vertex3 a b u v) - projDir p q (vertex0 a b u v) = q * u - p * v := by
  simp only [projDir, vertex0, vertex3]; ring

lemma projDir_vertex2_sub (p q a b u v : ℝ) :
    projDir p q (vertex2 a b u v) - projDir p q (vertex0 a b u v) =
      (p * u + q * v) + (q * u - p * v) := by
  simp only [projDir, vertex0, vertex2]; ring

/-- For a unit direction, the two projected side components recover the squared side. -/
lemma projDir_components_sq (p q u v : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) :
    (p * u + q * v) ^ 2 + (q * u - p * v) ^ 2 = sideSq u v := by
  unfold sideSq; linear_combination (u ^ 2 + v ^ 2) * hpq

lemma sqrt_sum_sq_le_abs_add (x y : ℝ) : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
  have h : x ^ 2 + y ^ 2 ≤ (|x| + |y|) ^ 2 := by
    nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y,
      mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  calc Real.sqrt (x ^ 2 + y ^ 2) ≤ Real.sqrt ((|x| + |y|) ^ 2) := Real.sqrt_le_sqrt h
    _ = |x| + |y| := Real.sqrt_sq (add_nonneg (abs_nonneg x) (abs_nonneg y))

lemma sqrt_sum_sq_le_sqrt_two_mul (x y m : ℝ) (hm : 0 ≤ m) (h : x ^ 2 + y ^ 2 ≤ 2 * m ^ 2) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ Real.sqrt 2 * m := by
  calc Real.sqrt (x ^ 2 + y ^ 2) ≤ Real.sqrt (2 * m ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt 2 * m := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hm]

/-- **Square width.** In every unit direction, some two vertices of a square project at
distance at least the side length `√(u² + v²)`. -/
theorem square_width_ge (a b u v p q : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) :
    ∃ P ∈ squareVertices a b u v, ∃ Q ∈ squareVertices a b u v,
      Real.sqrt (sideSq u v) ≤ projDir p q Q - projDir p q P := by
  set x := p * u + q * v with hx
  set y := q * u - p * v with hy
  have key : Real.sqrt (sideSq u v) ≤ |x| + |y| := by
    rw [← projDir_components_sq p q u v hpq]; exact sqrt_sum_sq_le_abs_add x y
  have e1 : projDir p q (vertex1 a b u v) - projDir p q (vertex0 a b u v) = x :=
    projDir_vertex1_sub p q a b u v
  have e2 : projDir p q (vertex2 a b u v) - projDir p q (vertex0 a b u v) = x + y :=
    projDir_vertex2_sub p q a b u v
  have e3 : projDir p q (vertex3 a b u v) - projDir p q (vertex0 a b u v) = y :=
    projDir_vertex3_sub p q a b u v
  rcases le_or_lt 0 x with h1 | h1 <;> rcases le_or_lt 0 y with h2 | h2
  · refine ⟨vertex0 a b u v, by simp [squareVertices], vertex2 a b u v,
      by simp [squareVertices], ?_⟩
    rw [abs_of_nonneg h1, abs_of_nonneg h2] at key; linarith
  · refine ⟨vertex3 a b u v, by simp [squareVertices], vertex1 a b u v,
      by simp [squareVertices], ?_⟩
    rw [abs_of_nonneg h1, abs_of_neg h2] at key; linarith
  · refine ⟨vertex1 a b u v, by simp [squareVertices], vertex3 a b u v,
      by simp [squareVertices], ?_⟩
    rw [abs_of_neg h1, abs_of_nonneg h2] at key; linarith
  · refine ⟨vertex2 a b u v, by simp [squareVertices], vertex0 a b u v,
      by simp [squareVertices], ?_⟩
    rw [abs_of_neg h1, abs_of_neg h2] at key; linarith

/-- **Strip exclusion.** If all four vertices of a square lie in the strip
`c ≤ projDir p q P < c + w`, then the side length is less than `w`. -/
theorem side_lt_of_square_in_strip (a b u v p q c w : ℝ) (hpq : p ^ 2 + q ^ 2 = 1)
    (hS : ∀ P ∈ squareVertices a b u v, c ≤ projDir p q P ∧ projDir p q P < c + w) :
    Real.sqrt (sideSq u v) < w := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := square_width_ge a b u v p q hpq
  have := hS P hP
  have := hS Q hQ
  linarith

/-- **Right-isosceles width.** In every unit direction, two of the three vertices
`vertex0, vertex1, vertex3` project at distance at least `side / √2`, i.e.
`side ≤ √2 · (projection difference)`. -/
theorem right_isosceles_width_ge (a b u v p q : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) :
    ∃ P ∈ rightIsoscelesVertices a b u v, ∃ Q ∈ rightIsoscelesVertices a b u v,
      Real.sqrt (sideSq u v) ≤ Real.sqrt 2 * (projDir p q Q - projDir p q P) := by
  set x := p * u + q * v with hx
  set y := q * u - p * v with hy
  have hs : sideSq u v = x ^ 2 + y ^ 2 := (projDir_components_sq p q u v hpq).symm
  have e1 : projDir p q (vertex1 a b u v) - projDir p q (vertex0 a b u v) = x :=
    projDir_vertex1_sub p q a b u v
  have e3 : projDir p q (vertex3 a b u v) - projDir p q (vertex0 a b u v) = y :=
    projDir_vertex3_sub p q a b u v
  rcases le_total |y| |x| with hxy | hxy
  · have hm : Real.sqrt (sideSq u v) ≤ Real.sqrt 2 * |x| := by
      rw [hs]; exact sqrt_sum_sq_le_sqrt_two_mul x y |x| (abs_nonneg x)
        (by nlinarith [sq_abs x, sq_abs y, abs_nonneg y])
    rcases le_or_lt 0 x with h1 | h1
    · refine ⟨vertex0 a b u v, by simp [rightIsoscelesVertices], vertex1 a b u v,
        by simp [rightIsoscelesVertices], ?_⟩
      rw [abs_of_nonneg h1] at hm; rw [e1]; exact hm
    · refine ⟨vertex1 a b u v, by simp [rightIsoscelesVertices], vertex0 a b u v,
        by simp [rightIsoscelesVertices], ?_⟩
      rw [abs_of_neg h1] at hm
      rw [show projDir p q (vertex0 a b u v) - projDir p q (vertex1 a b u v) = -x by linarith]
      exact hm
  · have hm : Real.sqrt (sideSq u v) ≤ Real.sqrt 2 * |y| := by
      rw [hs]; exact sqrt_sum_sq_le_sqrt_two_mul x y |y| (abs_nonneg y)
        (by nlinarith [sq_abs x, sq_abs y, abs_nonneg x])
    rcases le_or_lt 0 y with h1 | h1
    · refine ⟨vertex0 a b u v, by simp [rightIsoscelesVertices], vertex3 a b u v,
        by simp [rightIsoscelesVertices], ?_⟩
      rw [abs_of_nonneg h1] at hm; rw [e3]; exact hm
    · refine ⟨vertex3 a b u v, by simp [rightIsoscelesVertices], vertex0 a b u v,
        by simp [rightIsoscelesVertices], ?_⟩
      rw [abs_of_neg h1] at hm
      rw [show projDir p q (vertex0 a b u v) - projDir p q (vertex3 a b u v) = -y by linarith]
      exact hm

/-- For every level `h`, one of the vertices `vertex0, vertex1, vertex3` projects at distance
at least `side / (2√2)` from `h`, stated as `side ≤ 2√2 · |projection - h|`. -/
theorem right_isosceles_far_from_level (a b u v p q h : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) :
    ∃ P ∈ rightIsoscelesVertices a b u v,
      Real.sqrt (sideSq u v) ≤ 2 * Real.sqrt 2 * |projDir p q P - h| := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := right_isosceles_width_ge a b u v p q hpq
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  by_contra hcon
  push_neg at hcon
  have hp := hcon P hP
  have hq := hcon Q hQ
  have tri : projDir p q Q - projDir p q P ≤ |projDir p q P - h| + |projDir p q Q - h| := by
    have := le_abs_self (projDir p q Q - h)
    have := neg_abs_le (projDir p q P - h)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left tri h2]

end SquarePeg
