import SquarePeg.PhaseRankWinding

namespace SquarePeg

/-! Scalar certificates for the connector-continuation audit. The geometric
degree and compactness arguments are paper-level in the companion note. -/

theorem connectorAudit_radius_sum (x y r : ℝ) :
    ((x-y-r)/2)^2+((y-r+x)/2)^2+
    ((x+y+r)/2)^2+((y-r-x)/2)^2=x^2+y^2+r^2 := by ring

theorem connectorAudit_radius_diff (x y r : ℝ) :
    ((x+y+r)/2)^2+((y-r-x)/2)^2-
    (((x-y-r)/2)^2+((y-r+x)/2)^2)=2*r*x := by ring

theorem connectorAudit_radial_faces (a e h2 p m n : ℝ)
    (he : 0 < e) (hp : 0 ≤ p) (hph : p ≤ h2)
    (hm : a-e ≤ m) (hm' : m ≤ a+e)
    (hn : a-e ≤ n) (hn' : n ≤ a+e) :
    p+(2*a-h2-3*e)-m-n ≤ -e ∧
    e ≤ p+(2*a+3*e)-m-n := by constructor <;> linarith

theorem connectorAudit_positive_projection (r x m n e : ℝ)
    (h : 0 < 2*r*x-(n-m)) (hmn : -2*e ≤ n-m) :
    -2*e < 2*r*x := by linarith

theorem connectorAudit_negative_projection (r x m n e : ℝ)
    (h : 2*r*x-(n-m) < 0) (hmn : n-m ≤ 2*e) :
    2*r*x < 2*e := by linarith

theorem connectorAudit_phase_range (b0 b1 d0 d1 c : ℝ)
    (h : |(b1-d1)-(b0-d0)| ≤ c) :
    |b1-b0| ≤ |d1-d0|+c := by
  calc
    |b1-b0| = |(d1-d0)+((b1-d1)-(b0-d0))| := by
      congr 1
      ring
    _ ≤ |d1-d0|+|(b1-d1)-(b0-d0)| := abs_add_le _ _
    _ ≤ |d1-d0|+c := add_le_add_left h _

theorem connectorAudit_outer_band (a h2 e : ℝ) :
    (2*a-h2/2)-(h2/2+3*e)=2*a-h2-3*e ∧
    (2*a-h2/2)+(h2/2+3*e)=2*a+3*e := by constructor <;> ring

theorem connectorAudit_collinear_adjacent (x y : ℝ) (hx : 0 ≤ x)
    (hxy : x ≤ y) : (y-x)^2 ≤ y^2-x^2 := by
  have h := mul_nonneg hx (sub_nonneg.mpr hxy)
  nlinarith only [h]

theorem connectorAudit_collinear_diagonal (x y : ℝ) :
    ((x+y)/2)^2+((y-x)/2)^2 =
    ((x+y)/2)^2+((x-y)/2)^2 := by ring

theorem connectorAudit_opposite_radius (a e m n p : ℝ)
    (hm : a-e ≤ m) (hm' : m ≤ a+e)
    (hn : a-e ≤ n) (hn' : n ≤ a+e)
    (hp : a-e ≤ p) (hp' : p ≤ a+e) :
    a-3*e ≤ m+n-p ∧ m+n-p ≤ a+3*e := by
  constructor <;> linarith

theorem connectorAudit_balance_shift (x0 x1 x2 x3 x4 : ℝ) :
    x2+x4-x1-x3 = -(x1+x3-x0-x2)+(x4-x0) := by ring

theorem connectorAudit_orbit_flux_count (A m N : ℝ)
    (h : (N+1)*m ≤ A) (hm : 0 < m) :
    N+1 ≤ A/m := by
  exact (le_div_iff₀ hm).2 h

end SquarePeg
