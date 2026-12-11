import SquarePeg.SpiralCompletionLocus

namespace SquarePeg

/-- Exact cardinal-coordinate square equations imply the diagonal identities. -/
theorem annular_four_contact (r0 r1 r2 r3 t0 t1 t2 t3 : ℝ)
    (hr : r0+r2=r1+r3)
    (h2 : t2=t0+r3-r1)
    (h1 : t1=t0+(r3-r1-r0+r2)/2)
    (h3 : t3=t0+(r3-r1+r0-r2)/2) :
    r0-r2 = -t1+t3 ∧ t0-t2 = r1-r3 ∧
    -t1-t3 = -(t0+t2) ∧ 2+r1+r3=2+r0+r2 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem annular_diagonal_lower (r0 r2 A : ℝ)
    (h0 : -A ≤ r0) (h2 : -A ≤ r2) :
    2*(1-A) ≤ 2+r0+r2 := by linarith

/-- Wide-gap phase coefficients give a strict radial cap contact. -/
theorem annular_wide_phase (c pi : ℝ)
    (hp : 0 < pi) (hl : pi/2 < c) (hu : c < pi) :
    0 < 2*c-pi ∧ 2*c-pi < c := by
  constructor <;> linarith

theorem annular_wider_phase (c pi : ℝ)
    (hp : 0 < pi) (hl : pi < c) (hu : c < 2*pi) :
    0 < c-pi ∧ c-pi < c := by
  constructor <;> linarith

/-- The narrow phase lattice cannot meet the closed cap interval. -/
theorem annular_narrow_phase (j k : ℤ) (hl : -1 ≤ j) (hu : j ≤ 2) :
    6*k+j-3 < 0 ∨ 1 < 6*k+j-3 := by omega

theorem annular_radial_clearance (a b z delta : ℝ)
    (ha : a+delta ≤ z) (hb : z+delta ≤ b) :
    2*delta ≤ b-a := by linarith

theorem annular_escape_cost (R r : ℝ)
    (hR : 0 ≤ R) (h : r ≤ R/2) :
    R^2/4 ≤ (R-r)^2 := by
  have h1 : 0 ≤ R-r-R/2 := by linarith
  have h2 : 0 ≤ R-r+R/2 := by linarith
  nlinarith [mul_nonneg h1 h2]

theorem annular_relative_clearance_cost (R delta k : ℝ)
    (hR : 0 ≤ R) (hk : 0 ≤ k) (h : k*R ≤ delta) :
    4*k^2*R^2 ≤ 4*delta^2 := by
  have hn : 0 ≤ k*R := mul_nonneg hk hR
  have h1 : 0 ≤ delta-k*R := by linarith
  have h2 : 0 ≤ delta+k*R := by linarith
  nlinarith [mul_nonneg h1 h2]

/-- Weighted polar crossing error is small compared to a persistent defect. -/
theorem annular_weighted_transfer_budget (eta rho C W pi : ℝ)
    (hp : 0 < pi) (hr : 0 ≤ rho) (hpi : 1 ≤ pi)
    (h : 2*eta-rho^2 ≤ 2*pi*(W+(8*C+4)*rho^2)) :
    eta ≤ pi*(W+(8*C+5)*rho^2) := by
  have hh := mul_nonneg (show 0 ≤ pi-1 by linarith) (sq_nonneg rho)
  nlinarith

/-- Removing two terminal representatives costs at most eight radius squares. -/
theorem annular_run_loss (W S a b rho : ℝ)
    (ha : a ≤ 4*rho^2) (hb : b ≤ 4*rho^2)
    (h : W ≤ S+a+b) : W-8*rho^2 ≤ S := by linarith

/-- Combined scalar budget after endpoint transport and three terminal losses. -/
theorem annular_signed_run_dichotomy (E rho C A T V : ℝ)
    (h₁ : E-(8*C+13)*rho^2 ≤ A+4*rho*V)
    (h₂ : A-12*rho^2 ≤ T) :
    E-(8*C+25)*rho^2 ≤ T+4*rho*V := by
  linarith

/-- At least one term bears half of any positive combined budget. -/
theorem annular_budget_alternative (E T U : ℝ)
    (h : E ≤ T+U) : E/2 ≤ T ∨ E/2 ≤ U := by
  by_cases ht : E/2 ≤ T
  · exact Or.inl ht
  · exact Or.inr (by linarith)

end SquarePeg
