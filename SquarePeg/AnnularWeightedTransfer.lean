import SquarePeg.SpiralCompletionLocus

namespace SquarePeg

/-- An exact linear radial balance identity for the four-contact coordinates. -/
theorem annularTransfer_radial_balance (r0 r1 r2 r3 : ℝ)
    (h : r0+r2=r1+r3) : r0=r1+r3-r2 := by linarith

/-- Squared radii differ by at most twice the outer radius times radial displacement. -/
theorem annularTransfer_weight_difference (x y L : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hLx : x ≤ L) (hLy : y ≤ L) :
    |x^2-y^2| ≤ 2*L*|x-y| := by
  rw [show x^2-y^2=(x-y)*(x+y) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hy)]
  calc
    |x-y|*(x+y) ≤ |x-y|*(2*L) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = 2*L*|x-y| := by ring

/-- Same-sign crossing weights are paid for by the squared maximum radius. -/
theorem annularTransfer_same_sign_budget (x y R : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxR : x ≤ R) (hyR : y ≤ R) :
    x^2+y^2 ≤ 2*R^2 := by
  have hR : 0 ≤ R := le_trans hx hxR
  have h1 := mul_nonneg (sub_nonneg.mpr hxR) (add_nonneg hR hx)
  have h2 := mul_nonneg (sub_nonneg.mpr hyR) (add_nonneg hR hy)
  nlinarith

/-- A narrow turn either yields a square or pays the completion-clearance cost. -/
theorem annularTransfer_turn_budget (R r d delta V : ℝ)
    (hR : 0 ≤ R) (hd : 0 ≤ d) (hdelta : 0 ≤ delta)
    (hwide : r < R/2 → (R-r)^2 ≤ V)
    (hnarrow : R/2 ≤ r → 2*delta ≤ d ∧ d^2 ≤ V) :
    min (R^2/4) (4*delta^2) ≤ V := by
  by_cases h : r < R/2
  · have hp := mul_nonneg (show 0 ≤ R-r-R/2 by linarith)
        (show 0 ≤ R-r+R/2 by linarith)
    have hb : R^2/4 ≤ V := by nlinarith [hwide h]
    exact le_trans (min_le_left _ _) hb
  · obtain ⟨h1,h2⟩ := hnarrow (le_of_not_gt h)
    have hp := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ d+2*delta by linarith)
    have hb : 4*delta^2 ≤ V := by nlinarith
    exact le_trans (min_le_right _ _) hb

/-- A relative clearance bound controls the cost at the radius scale. -/
theorem annularTransfer_relative_budget (R k delta V : ℝ)
    (hR : 0 ≤ R) (hk : 0 ≤ k) (hd : 0 ≤ delta)
    (hrel : k*R ≤ delta)
    (hV : min (R^2/4) (4*delta^2) ≤ V) :
    min (R^2/4) (4*(k*R)^2) ≤ V := by
  have hp := mul_nonneg (sub_nonneg.mpr hrel)
    (add_nonneg hd (mul_nonneg hk hR))
  have h : 4*(k*R)^2 ≤ 4*delta^2 := by nlinarith
  exact le_trans (min_le_min (le_refl _) h) hV

/-- Radial separation with clearance on both sides of a gap. -/
theorem annularTransfer_gap_clearance (a b c d : ℝ)
    (ha : d ≤ c-a) (hb : d ≤ b-c) : 2*d ≤ b-a := by linarith

/-- Escape from a nested radial interval costs two squared increments. -/
theorem annularTransfer_escape_cost (h x y : ℝ)
    (hh : 0 ≤ h) (hx : h ≤ x) (hy : h ≤ y) :
    2*h^2 ≤ x^2+y^2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x+h by linarith)
  have h2 := mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y+h by linarith)
  nlinarith

end SquarePeg
