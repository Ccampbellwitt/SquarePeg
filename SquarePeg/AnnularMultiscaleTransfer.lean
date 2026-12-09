import SquarePeg.SpiralCompletionLocus

namespace SquarePeg

/-- A radial excursion of at least half the maximal radius pays a quadratic cost. -/
theorem annularTurn_escape_cost (R r V : ℝ)
    (hR : 0 ≤ R) (hr : r ≤ R/2) (hV : (R-r)^2 ≤ V) :
    R^2/4 ≤ V := by
  have h1 : 0 ≤ R-r-R/2 := by linarith
  have h2 : 0 ≤ R-r+R/2 := by linarith
  have hm := mul_nonneg h1 h2
  nlinarith

/-- A short closure cannot evade a positive completion clearance. -/
theorem annularTurn_clearance_cost (d delta V : ℝ)
    (hd : 0 ≤ delta) (h : 2*delta ≤ d) (hV : d^2 ≤ V) :
    4*delta^2 ≤ V := by
  have h1 : 0 ≤ d-2*delta := by linarith
  have h2 : 0 ≤ d+2*delta := by linarith
  have hm := mul_nonneg h1 h2
  nlinarith

theorem annularTurn_cost_dichotomy (R delta V : ℝ)
    (h : R^2/4 ≤ V ∨ 4*delta^2 ≤ V) :
    min (R^2/4) (4*delta^2) ≤ V := by
  rcases h with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans h

/-- A relative clearance bound implies a scale-weighted cost. -/
theorem annularTurn_relative_cost (R delta k V : ℝ)
    (hR : 0 ≤ R) (hk : 0 ≤ k) (hd : 0 ≤ delta)
    (hrel : k^2*R^2 ≤ 2*delta^2)
    (h : min (R^2/4) (4*delta^2) ≤ V) :
    min (1/4) (2*k^2)*R^2 ≤ V := by
  have h1 := mul_le_mul_of_nonneg_right
    (min_le_left (1/4 : ℝ) (2*k^2)) (sq_nonneg R)
  have h2 := mul_le_mul_of_nonneg_right
    (min_le_right (1/4 : ℝ) (2*k^2)) (sq_nonneg R)
  have h3 : min (1/4) (2*k^2)*R^2 ≤ R^2/4 := by linarith
  have h4 : min (1/4) (2*k^2)*R^2 ≤ 4*delta^2 := by nlinarith
  exact (le_min h3 h4).trans h

/-- The square radial balance and tangential equations are exact. -/
theorem annularTurn_linear_contacts (r0 r1 r2 r3 t0 t1 t2 t3 : ℝ)
    (h0 : r0+r2=r1+r3)
    (h2 : t2=t0+r3-r1)
    (h1 : 2*t1=2*t0+r3-r1-r0+r2)
    (h3 : 2*t3=2*t0+r3-r1+r0-r2) :
    r0-r2=t3-t1 ∧ t0-t2=r1-r3 ∧ t1+t3=t0+t2 ∧
      r0+r2=r1+r3 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · exact h0

/-- Two opposite boundary contacts give a protected diagonal projection. -/
theorem annularTurn_diagonal_bound (r0 r2 A : ℝ)
    (h0 : -A ≤ r0) (h2 : -A ≤ r2) :
    2*(1-A) ≤ 2+r0+r2 := by linarith

/-- Losing at most one unit of winding in the Jordan-region comparison. -/
theorem annularTurn_index_transfer (i j : ℝ) (h : |i-j| ≤ 1) :
    |i| - 1 ≤ |j| := by
  have ht := abs_add (i-j) j
  have he : i-j+j=i := by ring
  rw [he] at ht
  linarith

/-- Packing N-1 protected gaps gives the finite-scale clearance inequality. -/
theorem annularTurn_clearance_packing (N delta r R : ℝ)
    (hN : 1 ≤ N) (hd : 0 ≤ delta)
    (h : 2*(N-1)*delta ≤ R-r) :
    2*N*delta ≤ R-r+2*delta := by nlinarith

end SquarePeg
