import SquarePeg.GenuineBaseExcursion

namespace SquarePeg

/-- Chord diameter controlled by endpoint displacements. -/
theorem pairedPocket_chord_bound (w a b L : ℝ)
    (h : L ≤ w+a+b) (ha : a ≤ b) : L ≤ w+2*b := by linarith

/-- Opposite completion signs require clearance on both sides. -/
theorem pairedPocket_signed_clearance (x y mu L : ℝ)
    (hx : x ≤ -mu) (hy : mu ≤ y) (hL : y-x ≤ L) :
    2*mu ≤ L := by linarith

/-- If three contacts are genuine, a short chord cannot supply a distant fourth. -/
theorem pairedPocket_half_chord (a b w mu : ℝ)
    (h : a+b ≤ w) (ha : mu ≤ a) (hb : mu ≤ b) : 2*mu ≤ w := by
  linarith

/-- An odd total cannot split into two equal integer degrees. -/
theorem pairedPocket_odd_split (d e k : ℤ)
    (h : d+e = 2*k+1) (he : d=e) : False := by omega

/-- Center escape bound from perpendicular opposite-contact inequalities. -/
theorem pairedPocket_radial_bound (r x y s delta : ℝ)
    (hx : 2*r*x ≤ s-1+delta) (hy : 2*r*y ≤ 1+delta-s) :
    r*(x+y) ≤ delta := by linarith

/-- Normalized bad-crosscut integral estimate (scalar budget). -/
theorem pairedPocket_bad_budget (D eps eta B : ℝ)
    (he : 0 < eta) (hB : eta*B ≤ 2*D^2)
    (hscale : eta*eps = 8*D^2) : B ≤ eps/4 := by
  by_contra hn
  have hp : 0 < eta*(B-eps/4) := mul_pos he (by linarith)
  nlinarith

/-- Local energy/displacement Cauchy estimate, scalar form. -/
theorem pairedPocket_energy_bound (A B C E : ℝ)
    (h : A^2 ≤ B*E) (hB : B ≤ C) (hE : 0 ≤ E) :
    A^2 ≤ C*E :=
  h.trans (mul_le_mul_of_nonneg_right hB hE)

end SquarePeg
