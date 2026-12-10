import SquarePeg.DiagonalParityBridge

namespace SquarePeg

/-- At an acute middle vertex, the consecutive secants can be written
    as a leg and the negative of that leg plus a perpendicular leg. -/
theorem triangleBarrier_acute_dot (x y : ℝ) :
    x*(-x-y)+y*(-y+x) = -(x^2+y^2) := by ring

/-- A quarter-turned pair of legs contained in a strip of width w
    has squared side length at most 2 w². -/
theorem triangleBarrier_strip (x y w : ℝ)
    (hx : x^2 ≤ w^2) (hy : y^2 ≤ w^2) :
    x^2+y^2 ≤ 2*w^2 := by linarith

/-- Ordered projections along one coordinate force a strict extremum
    along the perpendicular coordinate when consecutive secants are obtuse. -/
theorem triangleBarrier_transverse_turn (u₁ u₂ v₁ v₂ : ℝ)
    (hu : 0 ≤ u₁*u₂) (h : u₁*u₂+v₁*v₂ < 0) :
    v₁*v₂ < 0 := by linarith

/-- For a 135-degree turn, ordered horizontal projections imply that
    both transverse magnitudes are at least their horizontal magnitudes. -/
theorem triangleBarrier_cone_slopes (x₁ x₂ y₁ y₂ : ℝ)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (h : y₁*y₂-x₁*x₂=x₁*y₂+x₂*y₁) :
    x₁ ≤ y₁ ∧ x₂ ≤ y₂ := by
  constructor
  · by_contra hn
    have hn' : y₁ < x₁ := lt_of_not_ge hn
    have hp := mul_pos (sub_pos.mpr hn') hy₂
    have hq := mul_nonneg hx₂ (add_nonneg hx₁ (le_of_lt hy₁))
    nlinarith
  · by_contra hn
    have hn' : y₂ < x₂ := lt_of_not_ge hn
    have hp := mul_pos (sub_pos.mpr hn') hy₁
    have hq := mul_nonneg hx₁ (add_nonneg hx₂ (le_of_lt hy₂))
    nlinarith

/-- A lower supporting cone of slope 1/2 excludes a strict peak
    whose transverse decrease is at least its horizontal displacement. -/
theorem triangleBarrier_cone_exclusion (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 < y)
    (hs : x ≤ y) (hc : y ≤ x/2) : False := by linarith

/-- Additive chord-defect cost for an acute-middle triangle.
    k = sqrt(2), with its defining identities passed explicitly. -/
theorem triangleBarrier_length_cost (k s L p : ℝ)
    (hk : 0 ≤ k-1) (hprod : (k-1)*(1+k)=1)
    (hL : (1+k)*s ≤ L) (hp : p ≤ s) :
    (2-k)*L ≤ L-p := by
  have h : s ≤ (k-1)*L := calc
    s = (k-1)*((1+k)*s) := by rw [← mul_assoc, hprod, one_mul]
    _ ≤ (k-1)*L := mul_le_mul_of_nonneg_left hL hk
  linarith

/-- A defect budget with covering multiplicity two leaves a barrier
    interval whenever three defect lengths fit within the local radius. -/
theorem triangleBarrier_budget (R d I : ℝ)
    (hR : 3*d < R) (hI : I = R-d) :
    2*d < I := by linarith

/-- Two tangent disks force an anchored triangle to have a positive
    scale, once the elementary strip and projection bounds are applied. -/
theorem triangleBarrier_disk_cutoff (r s : ℝ)
    (hr : 0 < r) (hs : 0 < s) (h : r*s ≤ 4*s^2) :
    r ≤ 4*s := by
  by_contra hn
  have hn' : 4*s < r := lt_of_not_ge hn
  have hp := mul_pos (sub_pos.mpr hn') hs
  nlinarith

/-- A forbidden boundary exit is excluded by a strict diameter bound. -/
theorem triangleBarrier_exit (d r a b : ℝ)
    (hd : d < r/2) (hsep : r/2 ≤ a-b) (hdiam : a-b ≤ d) :
    False := by linarith

/-- An acute-middle triangle with nondecreasing or nonincreasing
    transverse projections must reverse the perpendicular projection
    with product at most minus its squared side length. -/
theorem triangleBarrier_quantitative_reversal (u₁ u₂ v₁ v₂ s : ℝ)
    (h : u₁*u₂+v₁*v₂ = -s^2) (hv : 0 ≤ v₁*v₂) :
    u₁*u₂ ≤ -s^2 := by linarith

/-- If the quantitative reversal is absent, the transverse increments
    are strictly opposite in sign. -/
theorem triangleBarrier_strict_extremum (u₁ u₂ v₁ v₂ s : ℝ)
    (h : u₁*u₂+v₁*v₂ = -s^2) (hu : -s^2 < u₁*u₂) :
    v₁*v₂ < 0 := by linarith

end SquarePeg
