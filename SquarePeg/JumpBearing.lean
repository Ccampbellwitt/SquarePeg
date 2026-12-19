import SquarePeg.ChordEighth

/-! Signed bearing ratios at the two side predictions and the left
diagonal prediction of an ordered chord. -/
namespace SquarePeg.SidePasting
open Real AlignedIncidence
open Complex (I)

variable {U V E F G : ℂ}

private theorem twice (z : ℂ) : bearing (2*z) = bearing z := by
  unfold bearing
  simpa using congrArg Circle.exp (Complex.arg_real_mul z (by norm_num : (0:ℝ) < 2))

private theorem ratio_plus {z : ℂ} (h : z ≠ 0) :
    bearing (z+I*z) / bearing z = Circle.exp (2*π*(1/8)) := by
  simpa using Hull.ratio_B (C := z) (P := 0) (B := 0+I*(z-0))
    (D := z+I*(z-0)) h rfl rfl

private theorem identity (z : ℂ) : (z-I*z)+I*(z-I*z) = 2*z := by
  rw [mul_sub,← mul_assoc I I,Complex.I_mul_I]
  ring

private theorem minus_ne {z : ℂ} (h : z ≠ 0) : z-I*z ≠ 0 := by
  intro e
  have he := identity z
  rw [e,mul_zero,add_zero] at he
  exact mul_ne_zero (by norm_num) h he.symm

private theorem plus_ne {z : ℂ} (h : z ≠ 0) : z+I*z ≠ 0 := by
  rw [← one_add_mul]
  apply mul_ne_zero _ h
  intro e
  have := congrArg Complex.re e
  simp at this

private theorem ratio_minus {z : ℂ} (h : z ≠ 0) :
    bearing (z-I*z) / bearing z = Circle.exp (2*π*(-1/8)) := by
  have e := ratio_plus (minus_ne h)
  rw [identity,twice] at e
  rw [show 2*π*(-1/8) = -(2*π*(1/8)) by ring,Circle.exp_neg,← e,inv_div]

theorem E_ne (ne : U ≠ V) (he : E = U+I*(V-U)) : E ≠ U ∧ E ≠ V := by
  constructor
  · apply sub_ne_zero.mp
    rw [he,add_sub_cancel_left]
    exact mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr ne.symm)
  · apply sub_ne_zero.mp
    rw [show E-V = U-V-I*(U-V) by rw [he]; ring]
    exact minus_ne (sub_ne_zero.mpr ne)

theorem F_ne (ne : U ≠ V) (hf : F = V+I*(V-U)) : F ≠ U ∧ F ≠ V := by
  constructor
  · apply sub_ne_zero.mp
    rw [show F-U = V-U+I*(V-U) by rw [hf]; ring]
    exact plus_ne (sub_ne_zero.mpr ne.symm)
  · apply sub_ne_zero.mp
    rw [hf,add_sub_cancel_left]
    exact mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr ne.symm)

private theorem G_left (hg : G = U+(1+I)*(V-U)/2) :
    2*(G-U) = V-U+I*(V-U) := by rw [hg]; ring

private theorem G_right (hg : G = U+(1+I)*(V-U)/2) :
    2*(G-V) = U-V-I*(U-V) := by rw [hg]; ring

theorem G_ne (ne : U ≠ V) (hg : G = U+(1+I)*(V-U)/2) : G ≠ U ∧ G ≠ V := by
  constructor
  · intro h
    exact plus_ne (sub_ne_zero.mpr ne.symm) ((G_left hg).symm.trans (by rw [h]; ring))
  · intro h
    exact minus_ne (sub_ne_zero.mpr ne) ((G_right hg).symm.trans (by rw [h]; ring))

theorem bearing_E (ne : U ≠ V) (he : E = U+I*(V-U)) :
    bearing (E-V) / bearing (U-V) = Circle.exp (2*π*(-1/8)) := by
  rw [show E-V = U-V-I*(U-V) by rw [he]; ring]
  exact ratio_minus (sub_ne_zero.mpr ne)

theorem bearing_F (ne : U ≠ V) (hf : F = V+I*(V-U)) :
    bearing (F-U) / bearing (V-U) = Circle.exp (2*π*(1/8)) := by
  rw [show F-U = V-U+I*(V-U) by rw [hf]; ring]
  exact ratio_plus (sub_ne_zero.mpr ne.symm)

theorem bearing_G (ne : U ≠ V) (hg : G = U+(1+I)*(V-U)/2) :
    bearing (G-U) / bearing (V-U) = Circle.exp (2*π*(1/8)) := by
  rw [← twice (G-U), G_left hg]
  exact ratio_plus (sub_ne_zero.mpr ne.symm)

theorem bearing_GV (ne : U ≠ V) (hg : G = U+(1+I)*(V-U)/2) :
    bearing (G-V) / bearing (U-V) = Circle.exp (2*π*(-1/8)) := by
  rw [← twice (G-V), G_right hg]
  exact ratio_minus (sub_ne_zero.mpr ne)

end SquarePeg.SidePasting
