import Mathlib

namespace SquarePeg

/-! Algebraic foundations for phases 168–175 and 186–192.
The normalized lift and its inverse metric bound are not yet formalized
as maps; the reconstruction estimate explicitly assumes that bound. -/

theorem chord_complex_square_energy (a b : ℝ) :
    (a^2-b^2)^2+(2*a*b)^2=(a^2+b^2)^2 := by ring

theorem chord_complex_square_dot (a b c d : ℝ) :
    (a^2-b^2)*(c^2-d^2)+4*a*b*c*d =
      2*(a*c+b*d)^2-(a^2+b^2)*(c^2+d^2) := by ring

theorem chord_angular_energy (r s q : ℝ) :
    r^2/2+s^2/2+r*s*(2*q^2-1) =
      (r-s)^2/2+2*r*s*q^2 := by ring

theorem chord_angular_length_bound (r s q E : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : (r-s)^2/2+2*r*s*q^2 ≤ E) :
    (r-s)^2 ≤ 2*E := by
  have hn : 0 ≤ 2*r*s*q^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) hs) (sq_nonneg q)
  linarith only [h, hn]

theorem chord_reconstruction_coordinate
    (a b c d : ℝ) :
    (a+c)^2+(b+d)^2 ≤ 3*(a^2+b^2+(c^2+d^2)/2) := by
  calc
    (a+c)^2+(b+d)^2 =
        3*(a^2+b^2+(c^2+d^2)/2) -
          ((2*a-c)^2+(2*b-d)^2)/2 := by ring
    _ ≤ _ := sub_le_self _ (div_nonneg
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))

theorem chord_reconstruction_from_bound
    (a b c d E : ℝ) (h : c^2+d^2 ≤ 2*E) :
    (a+c)^2+(b+d)^2 ≤ 3*(a^2+b^2+E) := by
  have h' := chord_reconstruction_coordinate a b c d
  linarith only [h, h']

theorem chord_rectangle_side_energy (a b c d : ℝ) :
    (a-c)^2+(b-d)^2+((a+c)^2+(b+d)^2) =
      2*(a^2+b^2+c^2+d^2) := by ring

theorem chord_rectangle_side_difference (a b c d : ℝ) :
    (a-c)^2+(b-d)^2-((a+c)^2+(b+d)^2) =
      -4*(a*c+b*d) := by ring

theorem chord_rectangle_side_exchange (a b c d : ℝ) :
    (c+a)^2+(d+b)^2-((c-a)^2+(d-b)^2) =
      -((a-c)^2+(b-d)^2-((a+c)^2+(b+d)^2)) := by ring

theorem chord_rectangle_equal_sides_dot (a b c d : ℝ)
    (h : (a-c)^2+(b-d)^2=(a+c)^2+(b+d)^2) :
    a*c+b*d=0 := by
  have h' := chord_rectangle_side_difference a b c d
  linarith only [h, h']

end SquarePeg
