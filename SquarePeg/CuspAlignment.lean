import Mathlib

namespace SquarePeg

theorem directional_cross_product (u v q s t : ℝ)
    (h : u - v = q * (t*v - s*u)) :
    u*(1+q*s) = v*(1+q*t) := by
  nlinarith only [h]

theorem corrected_width (w H s q : ℝ)
    (h : w = H - q*s*w) : H = (1+s*q)*w := by
  nlinarith only [h]

theorem displacement_step (l m e z : ℝ)
    (h : l-m ≤ z) (hz : z ≤ e) : l-m ≤ e := by
  linarith

theorem quadratic_width_bound (L a e : ℝ)
    (he : 0 < 1-e^2) (h : L ≤ e^2*L+2*e^2*a) :
    L ≤ (2*e^2*a)/(1-e^2) := by
  apply (le_div_iff₀ he).2
  nlinarith only [h]

theorem centerline_defect (h0 h1 h2 h3 w0 w1 w2 w3 : ℝ) :
    (h1-h0) - ((w3-h3/2)-(w1-h1/2)-(w2-h2/2)+(w0-h0/2)) =
    ((h1-h0)+(h3-h2))/2 - (w3-w1-w2+w0) := by
  ring

theorem alignment_polynomial (q s : ℝ) :
    (1+q^2)*(1+s^2)-(1+q*s)^2 = (q-s)^2 := by
  ring

theorem alignment_normalized (q s : ℝ) :
    1+q^2-(1+q*s)^2/(1+s^2) = (q-s)^2/(1+s^2) := by
  have h : 1+s^2 ≠ 0 := by positivity
  field_simp [h]
  <;> ring

theorem alignment_upper (q s : ℝ) :
    (1+q*s)^2 ≤ (1+q^2)*(1+s^2) := by
  nlinarith only [alignment_polynomial q s, sq_nonneg (q-s)]

theorem cusp_contact_upper (a L d e : ℝ)
    (hL : L ≤ 2*e*a/(1-e^2)) (hd : d ≤ e*L)
    (he : 0 ≤ e) (he' : e < 1) :
    a+L+d ≤ (1+e)*a/(1-e) := by
  have hp : 0 < 1-e^2 := by nlinarith
  have h := (le_div_iff₀ hp).1 hL
  apply (le_div_iff₀ (show 0 < 1-e by linarith)).2
  have h1 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1-e by linarith)
  nlinarith only [h, h1]

end SquarePeg
