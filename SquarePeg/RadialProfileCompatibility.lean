import SquarePeg.AreaVariationPocketBudget

namespace SquarePeg

theorem radialProfile_adjacent_integrand (a b u : ℝ)
    (h : 0 ≤ a*u+2*b) :
    (2:ℝ)/3 * (2*a*u+b) ≤ 2*(a*u+b) := by linarith

theorem radialProfile_weighted_contraction (x L M : ℝ)
    (hx : 0 ≤ x) (h : 3*L ≤ 5*M) :
    6*(x*L) ≤ 5*(2*x*M) := by
  nlinarith [mul_nonneg hx (show 0 ≤ 5*M-3*L by linarith)]

theorem radialProfile_midpoint (x y m X Y M : ℝ)
    (h : x+y=2*m) (preserve : x+y-2*m=0 → X+Y-2*M=0) :
    M=(X+Y)/2 := by
  have h0 : x+y-2*m=0 := by linarith
  have h1 := preserve h0
  linarith

theorem radialProfile_reflection_gap (u v b : ℝ)
    (hb : b<u) (hv : u-b<v-u) : u<2*u-b ∧ 2*u-b<v := by
  constructor <;> linarith

theorem radialProfile_center_error (d r s e R : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hR : 0 ≤ R)
    (he : 0 ≤ e) (h1 : r ≤ R) (h2 : s ≤ R)
    (h : d ≤ e*(r*s)) : d ≤ e*(R*R) := by
  have h3 := mul_le_mul h1 h2 hs hR
  exact h.trans (mul_le_mul_of_nonneg_left h3 he)

theorem radialProfile_record_bound (A B : ℝ)
    (h : B ≤ A) : 2*B ≤ 2*A := by linarith

end SquarePeg
