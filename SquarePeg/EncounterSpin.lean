import SquarePeg.EncounterScale

/-! Signed angular estimates and half-integer levels. -/
noncomputable section
namespace SquarePeg.Encounter
open Real Set AlignedIncidence
open scoped ComplexConjugate

def Spin (z : ℂ) (t : ℝ) := (‖z‖:ℂ) * (Circle.exp (2*π*t) : ℂ) = z

namespace Spin
variable {z w : ℂ} {t u : ℝ}

theorem of_bearing (h : Circle.exp (2*π*t) = bearing z) : Spin z t := by
  unfold Spin
  rw [h]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem mul (a : Spin z t) (b : Spin w u) : Spin (z*w) (t+u) := by
  unfold Spin
  rw [norm_mul,Complex.ofReal_mul,mul_add,Circle.exp_add,Circle.coe_mul,
    mul_mul_mul_comm,a,b]

theorem star (a : Spin z t) : Spin (conj z) (-t) := by
  unfold Spin at *
  have h := congrArg (starRingEnd ℂ) a
  simpa [Circle.coe_exp,Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,map_ofNat,Complex.exp_neg] using h

theorem shift (h : Spin z t) (n : ℤ) : Spin z (t-n) := by
  unfold Spin
  rw [mul_sub,Circle.exp_sub,Circle.exp_two_pi_mul_int,div_one]
  exact h

theorem imag (h : Spin z t) : z.im = ‖z‖ * sin (2*π*t) := by
  unfold Spin at h
  rw [Circle.coe_exp] at h
  simpa only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.exp_ofReal_mul_I_im,zero_mul,add_zero] using (congrArg Complex.im h).symm

theorem real (h : Spin z t) : z.re = ‖z‖ * cos (2*π*t) := by
  unfold Spin at h
  rw [Circle.coe_exp] at h
  simpa only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero] using (congrArg Complex.re h).symm

theorem large (h : Spin z t) (re : z.re < 0) : 1/4 < |t| := by
  by_contra! k
  have a := abs_le.mp k
  have b := mul_le_mul_of_nonneg_left a.1 pi_pos.le
  have c := mul_le_mul_of_nonneg_left a.2 pi_pos.le
  have p := cos_nonneg_of_mem_Icc (show 2*π*t ∈ Icc (-(π/2)) (π/2) by
    constructor <;> linarith)
  rw [h.real] at re
  exact not_le.mpr re (mul_nonneg (norm_nonneg _) p)

theorem upper (h : Spin z t) (l : 0 ≤ t) (r : t ≤ 1/2) : 0 ≤ z.im := by
  rw [h.imag]
  exact mul_nonneg (norm_nonneg _) (sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left r pi_pos.le]))

theorem lower (h : Spin z t) (l : -(1/2) ≤ t) (r : t ≤ 0) : z.im ≤ 0 := by
  have e := h.star.upper (by linarith) (by linarith)
  simpa using e

theorem half {n : ℤ} (h : Spin z ((1/2:ℝ)+n)) : z = -(‖z‖:ℂ) := by
  have b := h.shift n
  rw [add_sub_cancel_right] at b
  unfold Spin at b
  rw [show 2*π*(1/2) = π by ring,Circle.coe_exp,Complex.exp_pi_mul_I,mul_neg_one] at b
  exact b.symm

/-- With more than half a turn, missing all strictly intermediate
half-integers forces both endpoint imaginary signs, including equality. -/
theorem cut (a : Spin z t) (b : Spin w u) (gap : 1/2 < u-t)
    (no : ¬ ∃ n : ℤ, t < 1/2+n ∧ 1/2+(n:ℝ) < u) :
    z.im ≤ 0 ∧ 0 ≤ w.im := by
  let n := ⌊t+1/2⌋
  have l : (n:ℝ) ≤ t+1/2 := Int.floor_le _
  have r : t+1/2 < (n:ℝ)+1 := Int.lt_floor_add_one _
  have hi : u ≤ 1/2+(n:ℝ) := le_of_not_gt fun k => no ⟨n,by linarith,k⟩
  exact ⟨(a.shift n).lower (by linarith) (by linarith),
    (b.shift n).upper (by linarith) (by linarith)⟩

end Spin
end SquarePeg.Encounter
