import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The angular chamber for three equal sides

Put Q=0 and C=1 by a direct similarity. The remaining marked
vertices B and M are on the unit circles about Q and C. All
length conclusions below are in units of the common side.
-/

noncomputable section
namespace SquarePeg.ThreeSides
open Real

def gap (u v : ℝ) : ℂ := 1 - (Circle.exp (-v) : ℂ) - (Circle.exp u : ℂ)

theorem gap_re (u v : ℝ) : (gap u v).re = 1 - cos v - cos u := by
  simp only [gap,Circle.coe_exp,Complex.sub_re,Complex.one_re,
    Complex.exp_ofReal_mul_I_re,cos_neg]

theorem gap_im (u v : ℝ) :
    (gap u v).im = 2 * sin ((v-u)/2) * cos ((u+v)/2) := by
  simp only [gap,Circle.coe_exp,Complex.sub_im,Complex.one_im,
    Complex.exp_ofReal_mul_I_im,sin_neg]
  rw [zero_sub,neg_neg,sin_sub_sin,add_comm v u]

theorem gap_identity (u v : ℝ) :
    1 - ‖gap u v‖ ^ 2 =
    4 * cos ((u+v)/2) * (cos ((u-v)/2) - cos ((u+v)/2)) := by
  have im : (gap u v).im = sin v - sin u := by
    rw [gap_im,sin_sub_sin,add_comm v u]
  rw [Complex.sq_norm,Complex.normSq_apply,gap_re,im]
  have h := cos_two_mul ((u+v)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_add] at h
  nlinarith [sin_sq_add_cos_sq u,sin_sq_add_cos_sq v,cos_add_cos u v]

/-- In the open angular triangle the fourth side is shorter. At the
closed rhombus edge its direction and length are fixed. -/
theorem inner {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u+v < π) :
    ‖gap u v‖ < 1 := by
  have ht : 0 < cos ((u+v)/2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
  have hc : cos ((u+v)/2) < cos ((u-v)/2) := by
    rw [← cos_abs ((u-v)/2)]
    apply cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
    rw [abs_lt]
    constructor <;> linarith
  have pos := mul_pos (mul_pos (show (0:ℝ) < 4 by norm_num) ht) (sub_pos.mpr hc)
  rw [← gap_identity] at pos
  nlinarith

theorem rhombus {u v : ℝ} (h : u+v = π) : gap u v = 1 := by
  apply Complex.ext
  · rw [gap_re,show v = π - u by linarith,cos_pi_sub,Complex.one_re]
    ring
  · rw [gap_im,h,cos_pi_div_two,Complex.one_im,mul_zero]

/-- In the interior a real fourth edge must come from the symmetric
line. Its sign distinguishes an ordinary from a crossed trapezoid. -/
theorem symmetric {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u+v < π)
    (im : (gap u v).im = 0) :
    v = u ∧ (0 < (gap u v).re ↔ π/3 < u) ∧ ((gap u v).re < 0 ↔ u < π/3) := by
  have ht : 0 < cos ((u+v)/2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
  rw [gap_im] at im
  have z := (mul_eq_zero.mp ((mul_eq_zero.mp im).resolve_right ht.ne')).resolve_left
    (by norm_num : (2:ℝ) ≠ 0)
  have eq : v = u := by
    rcases lt_trichotomy v u with lt | eq | gt
    · have hp := sin_pos_of_pos_of_lt_pi (x := -((v-u)/2)) (by linarith) (by linarith)
      rw [sin_neg,z] at hp
      linarith
    · exact eq
    · exact False.elim ((sin_pos_of_pos_of_lt_pi (x := (v-u)/2)
        (by linarith) (by linarith)).ne' z)
  subst v
  refine ⟨rfl,?_⟩
  rw [gap_re]
  rcases lt_trichotomy u (π/3) with lt | eq | gt
  · have t := cos_lt_cos_of_nonneg_of_le_pi hu.le (by linarith [pi_pos]) lt
    constructor <;> constructor <;> intro <;> linarith [cos_pi_div_three]
  · rw [eq,cos_pi_div_three]
    constructor <;> constructor <;> intro <;> linarith
  · have t := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith) gt
    constructor <;> constructor <;> intro <;> linarith [cos_pi_div_three]

end SquarePeg.ThreeSides
