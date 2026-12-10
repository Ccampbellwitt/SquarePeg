import SquarePeg.GracefulPotentialCollar

namespace SquarePeg

/-- Pointwise signed-area integrand cancellation for a moving square.
    The primed coordinates stand for derivatives. -/
theorem missingCorner_area_integrand
    (ex ey ux uy dex dey dux duy : ℝ) :
    (ex*dey-ey*dex) +
      ((ex+ux-uy)*(dey+duy+dux)-(ey+uy+ux)*(dex+dux-duy)) =
    ((ex+ux)*(dey+duy)-(ey+uy)*(dex+dux)) +
      ((ex-uy)*(dey+dux)-(ey+ux)*(dex-duy)) := by
  ring

/-- Quarter turns preserve the chord-area integrand. -/
theorem missingCorner_quarter_area (ux uy dx dy : ℝ) :
    (-uy)*dx-ux*(-dy)=ux*dy-uy*dx := by
  ring

/-- Quarter turns preserve squared chord length. -/
theorem missingCorner_quarter_norm (ux uy : ℝ) :
    (-uy)^2+ux^2=ux^2+uy^2 := by ring

/-- Two successive exact, equally oriented right-isosceles triangles
    sharing the ordered edge C,T complete the same square. -/
theorem missingCorner_edge_gluing
    (ex ey cx cy tx ty wx wy : ℝ)
    (htx : tx=cx-(cy-ey)) (hty : ty=cy+(cx-ex))
    (hwx : wx=tx-(ty-cy)) (hwy : wy=ty+(tx-cx)) :
    wx=ex-(cy-ey) ∧ wy=ey+(cx-ex) := by
  constructor <;> linarith

/-- The missing corner differs from the anchor by the rotated first edge. -/
theorem missingCorner_noncollapse
    (ux uy : ℝ) (h : 0 < ux^2+uy^2) :
    0 < (-uy)^2+ux^2 := by nlinarith

/-- A long trapezoid whose first edge has positive lower length bound
    has bounded aspect parameter when the long edge is bounded. -/
theorem missingCorner_lambda_bound
    (s lo lam D : ℝ) (hlo : 0 < lo) (hs : lo ≤ s)
    (hlam : 0 ≤ lam) (hD : lam*s ≤ D) :
    lam ≤ D/lo := by
  apply (le_div_iff₀ hlo).2
  exact le_trans (mul_le_mul_of_nonneg_left hs hlam) hD

/-- Four quarter-rotated contributions of a winding difference telescope. -/
theorem missingCorner_quarter_orbit_cancel (a b c d : ℤ) :
    (a-b)+(b-c)+(c-d)+(d-a)=0 := by ring

/-- At the zero scalar defect the long side is the missing square edge. -/
theorem missingCorner_trapezoid_zero (ex ey ux uy lam : ℝ)
    (h : lam-1=0) :
    ex-lam*uy=ex-uy ∧ ey+lam*ux=ey+ux := by
  have hl : lam=1 := by linarith
  subst lam
  constructor <;> ring

end SquarePeg
