import SquarePeg.ConnectorPocketTransport

namespace SquarePeg

/-- Coordinate inversion for the moving reference disk. -/
theorem movingDisk_inverse (a b h e1 e2 : ℝ)
    (hx : a+e1-e2=0) (hy : -h+e1+b-a=0) :
    a=e2-e1 ∧ b=h+e2-2*e1 := by
  constructor <;> linarith

theorem movingDisk_contact_localization (a b h e1 e2 : ℝ)
    (hh : 0 < h) (he1 : |e1| ≤ h/10) (he2 : |e2| ≤ h/10)
    (ha : a=e2-e1) (hb : b=h+e2-2*e1) :
    a^2+(-h+e1)^2 < 4*h^2 ∧ b^2+(-h+e2)^2 < 4*h^2 := by
  have h1 := abs_le.mp he1
  have h2 := abs_le.mp he2
  have hA : 0 ≤ (h/5-a)*(h/5+a) :=
    mul_nonneg (by linarith [h1.1,h1.2,h2.1,h2.2]) (by linarith [h1.1,h1.2,h2.1,h2.2])
  have hB : 0 ≤ (13*h/10-b)*(13*h/10+b) :=
    mul_nonneg (by linarith [h1.1,h1.2,h2.1,h2.2]) (by linarith [h1.1,h1.2,h2.1,h2.2])
  have hE1 : 0 ≤ (11*h/10-(-h+e1))*(11*h/10+(-h+e1)) :=
    mul_nonneg (by linarith [h1.1,h1.2]) (by linarith [h1.1,h1.2])
  have hE2 : 0 ≤ (11*h/10-(-h+e2))*(11*h/10+(-h+e2)) :=
    mul_nonneg (by linarith [h2.1,h2.2]) (by linarith [h2.1,h2.2])
  have hp : 0 < h^2 := by positivity
  constructor <;> nlinarith

theorem movingDisk_noncollapse (a b h e1 e2 : ℝ)
    (hh : 0 < h) (he1 : |e1| ≤ h/10)
    (ha : a=e2-e1) (hb : b=h+e2-2*e1) :
    0 < 9*h/10 ∧ 9*h/10 ≤ b-a := by
  have h1 := abs_le.mp he1
  constructor <;> linarith [h1.2]

theorem movingDisk_fourth_error (h e1 e2 : ℝ)
    (hh : 0 ≤ h) (he1 : |e1| ≤ h/10) (he2 : |e2| ≤ h/10) :
    ((h-e1)-h)^2+(e2-e1)^2 ≤ h^2/20 := by
  have h1 := abs_le.mp he1
  have h2 := abs_le.mp he2
  have hA : 0 ≤ (h/10-e1)*(h/10+e1) :=
    mul_nonneg (by linarith [h1.1,h1.2]) (by linarith [h1.1,h1.2])
  have hB : 0 ≤ (h/5-(e2-e1))*(h/5+(e2-e1)) :=
    mul_nonneg (by linarith [h1.1,h1.2,h2.1,h2.2]) (by linarith [h1.1,h1.2,h2.1,h2.2])
  nlinarith

end SquarePeg
