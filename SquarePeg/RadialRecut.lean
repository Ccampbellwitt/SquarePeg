import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal excesses in physical coordinates

The two cut charts use the same four points. On a face the new base
is a quarter-turn of the old base. The equalities of the residuals
hold also away from their common zero, as needed for changing charts
in the signed degree computation.
-/

noncomputable section
namespace SquarePeg.Recut
open Complex

def left (B Q M : ℂ) (x : ℝ) : ℂ := Q - B + (I + x * (1 + I)) * (M - B)
def right (B C M : ℂ) (y : ℝ) : ℂ := C - M + (I - y * (1 - I)) * (M - B)

private theorem rot (z : ℂ) : I * (I * z) = -z := by
  rw [← mul_assoc,I_mul_I,neg_one_mul]

/-- Recut from the face y=0 to x'=0. The real orientation of
the two complex equations is preserved by this triangular change
and the swap of the two complex blocks. -/
theorem face_residuals (B Q C M : ℂ) (x : ℝ) :
    left M B C 0 = I * right B C M 0 ∧
    right M Q C x = left B Q M x - (1 + x) * (1 - I) * right B C M 0 := by
  simp only [left,right,ofReal_zero,zero_mul,add_zero,sub_zero]
  constructor
  · rw [mul_add,rot]
    ring
  · have e : (1 - I) * (I * (M - B)) = (1 + I) * (M - B) := by
      rw [sub_mul,one_mul,rot]
      ring
    rw [mul_assoc (1 + (x:ℂ)) (1-I),mul_add (1-I),e]
    ring

/-- Contact, orientation of the new directed base, and base length
are simultaneous. No inference between two distinct carrier tests
is made from equality of lengths. -/
theorem same_marks {B Q C M : ℂ} {x : ℝ}
    (hl : left B Q M x = 0) (hr : right B C M 0 = 0) :
    left M B C 0 = 0 ∧ right M Q C x = 0 ∧
    C - M = -I * (M - B) ∧ ‖C - M‖ = ‖M - B‖ := by
  have h : C - M = -I * (M - B) := by
    simp only [right,ofReal_zero,zero_mul,sub_zero] at hr
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left hr
  rw [(face_residuals B Q C M x).1,(face_residuals B Q C M x).2,hl,hr]
  exact ⟨mul_zero _,by simp,h,by rw [h,norm_mul,norm_neg,norm_I,one_mul]⟩

/-- Factoring out the directed first diagonal's reference vector
gives the two coordinates of the midpoint difference. The argument
runs through a quarter-circle when the two excesses trade places. -/
theorem midpoint_factor {B Q C M : ℂ} {x y : ℝ}
    (hl : left B Q M x = 0) (hr : right B C M y = 0) :
    B + C - Q - M = ((y:ℂ) + x * I) * ((1-I) * (M-B)) := by
  have e : I * ((1-I) * (M-B)) = (1+I) * (M-B) := by
    rw [← mul_assoc,mul_sub I 1 I,mul_one,I_mul_I]
    ring
  rw [add_mul,mul_assoc (x:ℂ) I,e]
  unfold left at hl
  unfold right at hr
  linear_combination (norm := ring) hr - hl

private theorem diag_bound (z v a : ℂ) (ha : ‖a‖^2 = 2)
    (t : ℝ) (ht : 0 ≤ t) (h : z = (1+t) * a * v) :
    2 * ‖v‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have p : 0 ≤ 1+t := by linarith
  rw [h,norm_mul,norm_mul,← ofReal_one,← ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg p,mul_pow,mul_pow,ha]
  nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (1+t)^2 by nlinarith)
    (sq_nonneg ‖v‖)]

/-- Both physical diagonals stay strictly above the carrier length
when the side length is in the upper band. -/
theorem diagonal_protection {B Q C M : ℂ} {x y e : ℝ}
    (hl : left B Q M x = 0) (hr : right B C M y = 0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (band : e^2 < 2 * ‖M - B‖^2) :
    e < ‖C - B‖ ∧ e < ‖M - Q‖ := by
  have b₁ : C - B = (1 + (y:ℂ)) * (1-I) * (M-B) := by
    unfold right at hr
    linear_combination (norm := ring) hr
  have b₂ : M - Q = (1 + (x:ℂ)) * (1+I) * (M-B) := by
    unfold left at hl
    linear_combination (norm := ring) -hl
  have h₁ := diag_bound _ _ _ (by norm_num [Complex.sq_norm, normSq_apply]) y hy b₁
  have h₂ := diag_bound _ _ _ (by norm_num [Complex.sq_norm, normSq_apply]) x hx b₂
  constructor <;> nlinarith [norm_nonneg (C-B),norm_nonneg (M-Q)]

end SquarePeg.Recut
