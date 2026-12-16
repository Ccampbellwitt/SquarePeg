import SquarePeg.ClampedChord

/-! Signed eighth-turn readings at a genuine square corner. -/
namespace SquarePeg.Hull
open Real AlignedIncidence

private theorem rotated_bearing {z : ℂ} (hz : z ≠ 0) (θ : ℝ) :
    bearing ((Circle.exp θ : ℂ)*z) = Circle.exp θ * bearing z := by
  have rad (w : ℂ) : (‖w‖ : ℂ) * (bearing w : ℂ) = w :=
    Complex.norm_mul_exp_arg_mul_I w
  apply Circle.ext
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  rw [Circle.coe_mul, mul_left_comm _ (Circle.exp θ : ℂ), rad]
  simpa only [norm_mul, Circle.norm_coe, one_mul] using rad ((Circle.exp θ : ℂ)*z)

private theorem eighth {z : ℂ} (hz : z ≠ 0) :
    bearing (z + Complex.I*z) = Circle.exp (π/4) * bearing z := by
  have e : (Circle.exp (π/4) : ℂ)*z =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ)*(z + Complex.I*z) := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  rw [← rotated_bearing hz,e]
  unfold bearing
  rw [Complex.arg_real_mul _ (by positivity : 0 < Real.sqrt 2 / 2)]

theorem ratio_C {C D P : ℂ} (ne : C ≠ P) (hd : D = C+Complex.I*(C-P)) :
    bearing (D-P) / bearing (D-C) = Circle.exp (2*π*(-1/8)) := by
  have h := rotated_bearing (sub_ne_zero.mpr ne) (π/2)
  rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I] at h
  rw [show D-P = C-P + Complex.I*(C-P) by rw [hd]; ring,
    show D-C = Complex.I*(C-P) by rw [hd]; ring, eighth (sub_ne_zero.mpr ne), h,
    mul_div_mul_right_eq_div, ← Circle.exp_sub]
  congr 1
  ring

theorem ratio_B {B C D P : ℂ} (ne : C ≠ P) (hb : B = P+Complex.I*(C-P))
    (hd : D = C+Complex.I*(C-P)) :
    bearing (D-P) / bearing (D-B) = Circle.exp (2*π*(1/8)) := by
  rw [show D-P = C-P + Complex.I*(C-P) by rw [hd]; ring,
    show D-B = C-P by rw [hd,hb]; ring, eighth (sub_ne_zero.mpr ne),
    mul_div_cancel_right, show 2*π*(1/8) = π/4 by ring]

end SquarePeg.Hull
