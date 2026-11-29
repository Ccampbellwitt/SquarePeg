import Mathlib

namespace SquarePeg

theorem signed_contact_cross (w v m s t : ℝ)
    (h : w - v = m * (t * v - s * w)) :
    w * (1 + m * s) = v * (1 + m * t) := by
  linarith [h]

theorem signed_contact_quadratic (s t : ℝ) :
    (1+s^2)*(1+t^2) = (1+s*t)^2+(s-t)^2 := by
  ring

theorem signed_contact_width (H K L M d : ℝ)
    (h : K*M-H*L=d*L) :
    K*M=(H+d)*L := by
  linarith [h]

theorem signed_contact_coupling (k j d m s t : ℝ)
    (h : (k+d)*(1+m*t) ≤ j*(1+m*s)) :
    d*(1+m*t) ≤ (j-k)*(1+m*t)+j*m*(s-t) := by
  nlinarith [h]

theorem signed_contact_normalization (H L r s : ℝ)
    (h : H=L+r*s*L) : H=(1+r*s)*L := by
  linarith [h]

theorem signed_contact_boundary (a b c d : ℝ) :
    (b-a)+(d-c)=(d-a)+(b-c) := by
  ring

theorem signed_contact_displacement (D e q f L : ℝ)
    (he : 0 ≤ e) (hD : D ≤ 2*e*|q|)
    (hq : |q| ≤ f*L) : D ≤ 2*e*f*L := by
  calc
    D ≤ 2*e*|q| := hD
    _ ≤ 2*e*(f*L) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 2*e*f*L := by ring

theorem signed_contact_mixed_numerator (m r s t : ℝ) :
    (1+m*s)*(1+r*t)-(1+m*t)*(1+r*s)=(m-r)*(s-t) := by
  ring

end SquarePeg
