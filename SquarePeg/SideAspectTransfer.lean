import Mathlib
/-! Scalar support and aspect bounds; actual degree is paper-level. -/
namespace SquarePeg.SideAspectTransfer
theorem high_box_bounds {d r d0 D ρ σ : ℝ}
    (hd : 0 < d) (hD : d ≤ D) (hr : d0 ≤ r)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (he : r = ρ*d) (hσ : σ*d ≤ D) (hσ0 : 0 ≤ σ) :
    d0 ≤ d ∧ d0 ≤ ρ*D ∧ σ*d0 ≤ D := by
  have h1 : ρ*d ≤ 1*d := mul_le_mul_of_nonneg_right hρ1 hd.le
  have h2 : ρ*d ≤ ρ*D := mul_le_mul_of_nonneg_left hD hρ.le
  have h3 : d0 ≤ d := by linarith
  have h4 : σ*d0 ≤ σ*d := mul_le_mul_of_nonneg_left h3 hσ0
  exact ⟨h3, by linarith, h4.trans hσ⟩

theorem support_prediction_beyond {x p w a ρ σ : ℝ}
    (hx : x < p) (hρ : 0 < ρ) (hσ : ρ < σ)
    (hp : p = x+ρ*a) (hw : w = x+σ*a) : p < w := by
  have ha : 0 < a := by
    by_contra! h
    have hn : ρ*a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ.le h
    linarith
  have hg : 0 < (σ-ρ)*a := mul_pos (sub_pos.mpr hσ) ha
  nlinarith

theorem aspect_corner {Y X P Z A R : ℂ} {σ : ℝ}
    (hp : P = X+A) (hr : R = Y+A)
    (hz : Z = Y+(σ : ℂ)*A) :
    P = X+R-Y ∧ Z-R = ((σ : ℂ)-1)*A := by
  constructor
  · rw [hp, hr]
    ring
  · rw [hz, hr]
    ring

theorem extended_leg {d σ : ℝ} (hd : 0 < d) (hσ : 1 < σ) :
    0 < (σ-1)*d := mul_pos (sub_pos.mpr hσ) hd
end SquarePeg.SideAspectTransfer
