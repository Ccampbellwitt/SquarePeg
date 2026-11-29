import Mathlib

namespace SquarePeg

-- A and B are half-diagonal lengths; q is normalized diagonal imbalance.
theorem rhombus_energy_factor (A B : ℝ) :
    (A^2+B^2)^2-(A^2-B^2)^2=4*A^2*B^2 := by ring

theorem rhombus_normalized_energy (A B q : ℝ)
    (h : q*(A^2+B^2)=A^2-B^2) :
    (A^2+B^2)^2*(1-q^2)=4*A^2*B^2 := by
  calc
    _ = (A^2+B^2)^2-(q*(A^2+B^2))^2 := by ring
    _ = _ := by rw [h]; ring

-- x,y are the components of a unit strip normal in the diagonal basis.
theorem rhombus_strip_squared (A B b x y : ℝ)
    (hn : x^2+y^2=1)
    (hx : (A*x)^2 ≤ b^2) (hy : (B*y)^2 ≤ b^2) :
    A^2*B^2 ≤ b^2*(A^2+B^2) := by
  have h1 := mul_le_mul_of_nonneg_right hx (sq_nonneg B)
  have h2 := mul_le_mul_of_nonneg_right hy (sq_nonneg A)
  calc
    A^2*B^2 = (A*x)^2*B^2+(B*y)^2*A^2 := by
      calc
        _ = A^2*B^2*1 := by ring
        _ = A^2*B^2*(x^2+y^2) := by rw [hn]
        _ = _ := by ring
    _ ≤ b^2*(A^2+B^2) := by nlinarith only [h1,h2]

theorem rhombus_strip_imbalance (A B b r q : ℝ)
    (hr : 0 < r) (he : A^2+B^2=r^2)
    (hq : q*(A^2+B^2)=A^2-B^2)
    (hb : A^2*B^2 ≤ b^2*(A^2+B^2)) :
    r^2*(1-q^2) ≤ 4*b^2 := by
  have h := rhombus_normalized_energy A B q hq
  rw [he] at h hb
  apply le_of_not_gt
  intro hn
  have hp := mul_pos (sub_pos.mpr hn) (pow_pos hr 2)
  nlinarith only [h,hb,hp]

theorem rhombus_flatness_excludes_zero (r b q : ℝ)
    (h : r^2*(1-q^2) ≤ 4*b^2) (hf : 4*b^2 < r^2) :
    q ≠ 0 := by
  intro hz
  rw [hz] at h
  nlinarith only [h,hf]

theorem rhombus_strip_sharp_witness (A B r : ℝ)
    (hr : r ≠ 0) (he : A^2+B^2=r^2) :
    (B/r)^2+(A/r)^2=1 ∧ A*(B/r)=B*(A/r) := by
  constructor
  · field_simp [hr]
    nlinarith only [he]
  · ring

end SquarePeg
