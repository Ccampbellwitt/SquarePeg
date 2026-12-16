import SquarePeg.ShiftPin

/-!
# The diagonal between the two opposite-arm hits

The two intersections lie on rotations of the same straight segment.
The new predictions are its midpoint between the parameters and a
short perpendicular vector. The arm order determines which is which.
-/

noncomputable section
namespace SquarePeg.RotatedContacts
open ShiftPin Set

def line (y d : ℂ) (t : ℝ) := y + t * d

theorem completion (y d : ℂ) (t q : ℝ) :
    α * (α * line y d t) + β * (β * line y d q) =
      Complex.I * ((t : ℂ) - q) * d / 2 ∧
    β * (α * line y d t) + α * (β * line y d q) = line y d ((t+q)/2) := by
  unfold line α β
  push_cast
  constructor
  · linear_combination ((2*y + (t:ℂ)*d + (q:ℂ)*d)/4) * Complex.I_sq
  · linear_combination (-(2*y + (t:ℂ)*d + (q:ℂ)*d)/4) * Complex.I_sq

/-- The two genuine points stay far apart despite arbitrarily small
source chords. Use the midpoint and the perpendicular displacement
to avoid spending the source error twice. -/
theorem diagonal_lower (y d : ℂ) {t q : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) :
    ‖y‖ - ‖d‖ ≤ ‖α * line y d t - β * line y d q‖ := by
  let z : ℂ := ((t:ℂ) + q) / 2 - Complex.I * ((t:ℂ) - q) / 2
  have zbound : ‖z‖ ≤ 1 := by
    have hz : Complex.normSq z = (t^2 + q^2) / 2 := by
      simp [z, Complex.normSq_apply, div_eq_mul_inv]
      ring
    have lo : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
    have hi : q^2 ≤ 1 := by nlinarith [hq.1,hq.2]
    nlinarith [Complex.sq_norm z]
  rw [show α * line y d t - β * line y d q = Complex.I * (y + z*d) by
    unfold z line α β
    linear_combination (((t:ℂ) - q) * d / 2) * Complex.I_sq,
    norm_mul, Complex.norm_I, one_mul]
  have hle : ‖z*d‖ ≤ ‖d‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) zbound
  have h := norm_sub_norm_le y (-(z*d))
  rw [norm_neg,sub_neg_eq_add] at h
  linarith

end SquarePeg.RotatedContacts
