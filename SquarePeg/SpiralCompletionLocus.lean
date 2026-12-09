import SquarePeg.SpiralOuterCap

namespace SquarePeg

/-- Multiplication by a complex scalar commutes with the quarter turn. -/
theorem spiralLocus_quarter_turn (a b x y : ℝ) :
    a*(-y)-b*x = -(b*x+a*y) ∧ b*(-y)+a*x = a*x-b*y := by
  constructor <;> ring

/-- Similarities multiply squared side lengths by their squared scale. -/
theorem spiralLocus_scale_norm (a b x y : ℝ) :
    (a*x-b*y)^2+(b*x+a*y)^2 = (a^2+b^2)*(x^2+y^2) := by ring

theorem spiralLocus_positive_side (a b x y : ℝ)
    (hs : 0 < a^2+b^2) (hv : 0 < x^2+y^2) :
    0 < (a*x-b*y)^2+(b*x+a*y)^2 := by
  rw [spiralLocus_scale_norm]
  exact mul_pos hs hv

/-- Every translated triple of arm parameters stays on the finite arms. -/
theorem spiralLocus_parameter_window (t lo hi T s : ℝ)
    (hl : lo ≤ s) (hh : s ≤ hi) (htl : -lo ≤ t)
    (hth : t ≤ T-hi) : 0 ≤ s+t ∧ s+t ≤ T := by
  constructor <;> linarith

/-- A connector's logarithmic phase endpoints bracket the completion phase. -/
theorem spiralLocus_phase_bracket (p c k h : ℝ)
    (hp : 0 < p) (hk : 0 ≤ k) (hl : 0 < h) (hu : h < p*c) :
    0 < h ∧ h < p*c+p*k := by
  have hpk := mul_nonneg (le_of_lt hp) hk
  constructor <;> linarith

/-- Positive gap cannot collapse under bounded horizontal errors. -/
theorem spiralLocus_gap_noncollapse (m e l d : ℝ)
    (hm : 0 < m-e) (hl : l^2 < 1)
    (h : m-e-l^2*|d| ≤ d) : 0 < d := by
  by_contra hn
  have hd : d ≤ 0 := le_of_not_gt hn
  rw [abs_of_nonpos hd] at h
  have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-l^2 by linarith) hd
  nlinarith

/-- The signed-crossing budget implies the weaker integer-safe winding bound. -/
theorem spiralLocus_imbalance_budget (eta rho C H : ℝ)
    (hr : 0 < rho)
    (h : eta-rho^2/2 ≤ 2*rho*(rho+2*rho*H+2*C*rho)) :
    eta ≤ 4*rho^2*(H+C+1) := by
  have hsq : 0 ≤ rho^2 := sq_nonneg rho
  nlinarith

end SquarePeg
