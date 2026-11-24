import Mathlib

namespace SquarePeg

theorem projection_energy (a b u v : ℝ) (hn : a^2+b^2=1) :
    (a*u+b*v)^2+(-a*v+b*u)^2=u^2+v^2 := by
  calc
    _ = (a^2+b^2)*(u^2+v^2) := by ring
    _ = _ := by rw [hn, one_mul]

theorem strip_radius_bound (A B s e : ℝ)
    (hs : 0 ≤ s) (he : 0 ≤ e)
    (henergy : A^2+B^2=s^2)
    (hp : (A+B)^2 ≤ (2*e)^2)
    (hm : (A-B)^2 ≤ (2*e)^2) :
    s/2 ≤ e := by
  have h : s^2 ≤ (2*e)^2 := by nlinarith
  by_contra hbad
  have hlt : 2*e < s := by linarith
  have hpos : 0 < s+2*e := by linarith
  nlinarith [mul_pos (sub_pos.mpr hlt) hpos]

theorem adjacent_collision_energy (a b c d : ℝ) :
    a^2+b^2+c^2+d^2=(a-c)^2+(b-d)^2+2*(a*c+b*d) := by ring

theorem collision_residual_bound (R : ℝ)
    (hR : 0 ≤ R) (h : 1 ≤ R^2+2*R) :
    Real.sqrt 2 - 1 ≤ R := by
  have hs : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  by_contra hn
  have hl : R+1 < Real.sqrt 2 := by linarith
  have hp : 0 < Real.sqrt 2 + (R+1) := by linarith
  nlinarith [mul_pos (sub_pos.mpr hl) hp]

theorem linear_square_coordinates
    (x0 y0 x1 y1 x2 y2 x3 y3 : ℝ)
    (h1 : x2-x1+(y1-y0)=0)
    (h2 : y2-y1-(x1-x0)=0)
    (h3 : x3-x0+(y1-y0)=0)
    (h4 : y3-y0-(x1-x0)=0) :
    x2=x1-(y1-y0) ∧ y2=y1+(x1-x0) ∧
    x3=x0-(y1-y0) ∧ y3=y0+(x1-x0) := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cyclic_midpoint_sign (p q r z : ℝ) :
    q+z-r-p = -(p+r-q-z) := by ring

theorem cyclic_diagonal_energy_sign (p q r z : ℝ) :
    (q-z)^2-(r-p)^2 = -((p-r)^2-(q-z)^2) := by ring

theorem cyclic_dot_sign (p q r z : ℝ) :
    (q-z)*(r-p) = -((p-r)*(q-z)) := by ring

end SquarePeg
