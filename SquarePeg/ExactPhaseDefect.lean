import SquarePeg.PairedPocketContinuation

namespace SquarePeg

/-- Imaginary numerator of the alternating complex product for square vertices. -/
theorem exactPhase_imag_product (x y u v : ℝ) :
    (2*x*y-2*u*v)*(x^2-y^2+u^2-v^2) -
      (x^2-y^2-u^2+v^2)*(2*x*y+2*u*v) =
      4*(x*u+y*v)*(y*u-x*v) := by ring

/-- Opposite-radius differences give the same imaginary numerator. -/
theorem exactPhase_radius_product (x y u v : ℝ) :
    (((x+u)^2+(y+v)^2)-((x-u)^2+(y-v)^2)) *
      (((x-v)^2+(y+u)^2)-((x+v)^2+(y-u)^2)) / 4 =
      4*(x*u+y*v)*(y*u-x*v) := by ring

theorem exactPhase_increment_product (X a b : ℝ) :
    (X-(X+a+b))*((X+a)-(X+b))/4 = (b^2-a^2)/4 := by ring

theorem exactPhase_radius_balance (x y u v : ℝ) :
    (x^2+y^2)+((x+u-v)^2+(y+v+u)^2) =
      ((x+u)^2+(y+v)^2)+((x-v)^2+(y+u)^2) := by ring

/-- Equal lattice offsets leave the difference of phase corrections. -/
theorem exactPhase_equal_lattice (k a b A d e1 e3 p1 p3 : ℝ)
    (ha : k*(a-A)=d+p1-e1) (hb : k*(b-A)=d+p3-e3) :
    k*(b-a)=p3-p1+e1-e3 := by linarith

theorem exactPhase_difference_factor (a b : ℝ) :
    b^2-a^2=(b-a)*(b+a) := by ring

theorem exactPhase_contact_cancel (k x X a b x1 x3 e1 e2 e3 d p1 p2 p3 : ℝ) :
    (k*(x-X-a-b)+e2-d-p2) -
      (k*(x1-X-a)+e1-d-p1) -
      (k*(x3-X-b)+e3-d-p3) -
      (d+e2-e1-e3-(p2-p1-p3)) = k*(x-x1-x3+X) := by ring

theorem exactPhase_margin (d e T lo hi : ℝ)
    (he : |e| ≤ d) (hlo : lo+d < T) (hhi : T+d < hi) :
    lo+e-T < 0 ∧ 0 < hi+e-T := by
  have h := abs_le.mp he
  constructor <;> linarith

end SquarePeg
