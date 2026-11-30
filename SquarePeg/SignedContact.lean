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


namespace SquarePeg

/-- The affine shift and narrow scale can be built directly into
the four squared radii of an actual square. -/
theorem adaptive_spiral_square_radii (x y q e l t u v : ℝ)
    (hm : x^2+y^2+q^2=e+l*t)
    (hu : 2*x*q=l*u) (hv : 2*y*q=l*v) :
    (x+q)^2+y^2=e+l*(t+u) ∧
    x^2+(y+q)^2=e+l*(t+v) ∧
    (x-q)^2+y^2=e+l*(t-u) ∧
    x^2+(y-q)^2=e+l*(t-v) := by
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [hm,hu,hv]

/-- The exponential tangent has a nonzero differential rank
coefficient at every point. Its derivatives are supplied explicitly. -/
theorem exponential_spiral_rank (t : ℝ) :
    (-Real.exp (-t))*(-Real.exp (-t))-2*(Real.exp (-t))^2 < 0 := by
  have h := sq_pos_of_pos (Real.exp_pos (-t))
  nlinarith only [h]

/-- A narrow relative radial window bounds the physical square
circumradius whenever the large-root square model is used. -/
theorem adaptive_spiral_radius_bounds (e m q2 root : ℝ)
    (he : 0 < e) (hm1 : e/2 ≤ m) (hm2 : m ≤ 2*e)
    (hr1 : 0 ≤ root) (hr2 : root ≤ m)
    (hq : q2=(m+root)/2) :
    e/4 ≤ q2 ∧ q2 ≤ 2*e := by
  constructor <;> linarith only [hm1,hm2,hr1,hr2,hq]

/-- Quantitative reciprocal control used in the self-neglecting
scale argument. -/
theorem adaptive_scale_reciprocal_error (v d : ℝ)
    (hd : 0 ≤ d) (hd2 : d ≤ 1/2) (hv : |v-1| ≤ d) :
    |1/v-1| ≤ 2*d := by
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  have hp : 0 < v := by linarith
  have h1 : 1/2 ≤ v := by linarith
  have hh := mul_nonneg hd (show 0 ≤ 2*v-1 by linarith)
  apply abs_le.mpr
  constructor
  · have h : -2*d*v ≤ 1-v := by nlinarith only [hu,hh]
    have h' := (le_div_iff₀ hp).2 h
    rw [sub_div,div_self (ne_of_gt hp)] at h'
    linarith only [h']
  · have h : 1-v ≤ 2*d*v := by nlinarith only [hl,hh]
    have h' := (div_le_iff₀ hp).2 h
    rw [sub_div,div_self (ne_of_gt hp)] at h'
    linarith only [h']

end SquarePeg
