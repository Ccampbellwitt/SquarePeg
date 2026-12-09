import SquarePeg.ExactCompletionPropagation

namespace SquarePeg

/-- In units of pi/3, the alternating two-arm phase lattice misses 3. -/
theorem spiralCap_phase_lattice_gap (k j : ℤ)
    (hl : -2 ≤ j) (hu : j ≤ 2) :
    6*k+j ≤ 2 ∨ 4 ≤ 6*k+j := by omega

/-- The alternating radial squares of any square cancel. -/
theorem spiralCap_radius_alternation (x y u v : ℝ) :
    ((x+u)^2+(y+v)^2) - ((x-v)^2+(y+u)^2) +
    ((x-u)^2+(y-v)^2) - ((x+v)^2+(y-u)^2) = 0 := by ring

/-- The cap construction uses two perpendicular equal-length side vectors. -/
theorem spiralCap_perpendicular (y d : ℝ) :
    (-y)*(-d)+d*(-y)=0 := by ring

theorem spiralCap_equal_sides (y d : ℝ) :
    (-y)^2+d^2=(-d)^2+(-y)^2 := by ring

/-- Two exact graph equations certify all four square contacts, including the cap. -/
theorem spiralCap_contacts (x xNext xInner y d : ℝ)
    (h1 : y=x-xNext) (h2 : d=xNext-xInner) :
    x-d=xInner+y ∧ x-y-d=xInner ∧ y+d-y=d := by
  constructor
  · linarith
  constructor <;> linarith

/-- The second-order vertical displacement coefficient. -/
theorem spiralCap_vertical_positive (c : ℝ) (hc : 0<c) :
    0<c+c^2/2 := by positivity

/-- The leading third-order connector margin is positive, not zero. -/
theorem spiralCap_cubic_coefficient (c : ℝ) :
    c*(c+c^2/2)-c^3/2=c^2 := by ring

/-- A cubic margin with fourth-order error is strictly positive at small pitch. -/
theorem spiralCap_margin (c p K e : ℝ) (hc : 0<c) (hp : 0<p)
    (he : |e|≤K*p^4) (hsmall : K*p<c^2) :
    0<c^2*p^3+e := by
  have hmul := mul_lt_mul_of_pos_right hsmall (show 0<p^3 by positivity)
  have hlo := (abs_le.mp he).1
  nlinarith

/-- The shifted inner contact changes the cubic coefficient by minus ell. -/
theorem spiralCap_shifted_coefficient (c ell : ℝ) :
    c*(c+c^2/2+ell)-c^3/2-(1+c)*ell=c^2-ell := by ring

/-- Uniform positive cubic coefficient across the corrected cap strip. -/
theorem spiralCap_strip_coefficient (c ell : ℝ)
    (hl : -(c^2/4)≤ell) (hu : ell≤c^2/4) :
    3*c^2/4≤c^2-ell ∧ c^2-ell≤5*c^2/4 := by
  constructor <;> linarith

/-- Exact square algebra for a displaced connector contact. -/
theorem spiralCap_shifted_contacts (x xNext xInner y d ell : ℝ)
    (h1 : ell=y+xNext-x) (h2 : d=xNext-xInner) :
    x-d=xInner+y-ell ∧ y+d+xNext-x=d+ell ∧
    (xNext-x)*(-d)+d*(xNext-x)=0 := by
  constructor
  · linarith
  constructor
  · linarith
  · ring

end SquarePeg
