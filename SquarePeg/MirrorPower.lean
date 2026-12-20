import SquarePeg.MirrorPhysical

/-!
# The radial test from the very same argument

The two poles have equal modulus. One real functional of the
undivided angle vector is exactly the power relative to that circle,
up to a fixed positive factor. No monotonicity of radius is needed.
-/
noncomputable section
namespace SquarePeg.Mirror
open Real Set Encounter
open scoped ComplexConjugate unitInterval

theorem power {R : ℂ} (h : ‖R‖ = 1) (Z : ℂ) :
    ((1-R)*cross P (P*R) Z).re = (1-R.re) * (‖Z‖^2 - 2) := by
  have e := Complex.normSq_eq_norm_sq R
  rw [h,Complex.normSq_apply] at e
  simp [Complex.sq_norm,Complex.normSq_apply,P,cross,Complex.mul_re,Complex.mul_im]
  linear_combination (Z.re + Z.im - 2) * e

theorem Reading.factor_pos (d : Reading) : 0 < 1 - d.R.re := by
  have h := Complex.normSq_eq_norm_sq d.R
  rw [d.unit,Complex.normSq_apply] at h
  have k := Complex.normSq_pos.mpr (sub_ne_zero.mpr d.ne)
  simp [Complex.normSq_apply] at k
  nlinarith

end SquarePeg.Mirror
