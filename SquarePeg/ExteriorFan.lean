import SquarePeg.ExteriorFrame
import SquarePeg.GridCube

/-! A continuous fan of exterior rays, including the two support tangents. -/
noncomputable section
namespace SquarePeg.Support
open Set
open scoped unitInterval

variable (n : Circle) (Q : ℂ)

/-- A parabolic arc of directions in coordinates relative to the outward normal. -/
def fan (R : ℝ) (t r : I) : ℂ :=
  let u := 2 * (t : ℝ) - 1
  Q + (n : ℂ) * ((2 * R * (r : ℝ) : ℝ) : ℂ) *
    (((1 - u^2 : ℝ) : ℂ) + Complex.I * (u : ℂ))

theorem fan_cont (R : ℝ) : Continuous (fun p : I × I => fan n Q R p.1 p.2) := by
  unfold fan
  fun_prop

@[simp] theorem fan_zero (R : ℝ) (t : I) : fan n Q R t 0 = Q := by
  simp [fan]

private theorem fan_coord (R : ℝ) (t r : I) :
    (fan n Q R t r - Q) / (n : ℂ) =
      ((2 * R * (r : ℝ) : ℝ) : ℂ) *
        (((1 - (2 * (t : ℝ) - 1)^2 : ℝ) : ℂ) +
          Complex.I * ((2 * (t : ℝ) - 1 : ℝ) : ℂ)) := by
  unfold fan
  dsimp only
  rw [add_sub_cancel_left, mul_assoc, mul_div_cancel_left₀ _ n.coe_ne_zero]

private theorem fan_depth (R : ℝ) (t r : I) :
    depth n (fan n Q R t r - Q) = 2 * R * (r : ℝ) * (1 - (2 * (t : ℝ) - 1)^2) := by
  rw [depth, fan_coord]
  simp [pow_two]

variable {R : ℝ}

theorem fan_far (hR : 0 < R) (t : I) : R ≤ ‖fan n Q R t 1 - Q‖ := by
  let u := 2 * (t : ℝ) - 1
  let z := (((1 - u^2 : ℝ) : ℂ) + Complex.I * (u : ℂ))
  have hz : 1 / 2 ≤ ‖z‖ := by
    have h : ‖z‖ ^ 2 = (1 - u^2)*(1 - u^2) + u*u := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [z, pow_two]
    nlinarith [sq_nonneg (u^2 - 1/2), norm_nonneg z]
  have he : ‖fan n Q R t 1 - Q‖ = 2 * R * ‖z‖ := by
    have e := congrArg norm (fan_coord n Q R t 1)
    rw [norm_div, Circle.norm_coe, div_one, norm_mul, Complex.norm_real] at e
    simpa [Real.norm_eq_abs, abs_of_pos hR, z, u] using e
  rw [he]
  nlinarith

theorem fan_out (hR : 0 < R) (t r : I) : 0 ≤ depth n (fan n Q R t r - Q) := by
  rw [fan_depth]
  have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1)^2 := by
    nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)]
  exact mul_nonneg (mul_nonneg (by positivity) r.property.1) ht

theorem fan_strict (hR : 0 < R) {t r : I} (ht : t ∈ Ioo (0:I) 1) (hr : 0 < r) :
    0 < depth n (fan n Q R t r - Q) := by
  rw [fan_depth]
  have h0 : 0 < (t : ℝ) := ht.1
  have h1 : (t : ℝ) < 1 := ht.2
  have h2 : 0 < (r : ℝ) := hr
  have h3 : 0 < 1 - (2 * (t : ℝ) - 1)^2 := by
    nlinarith [mul_pos h0 (sub_pos.mpr h1)]
  positivity

theorem fan_low (hR : 0 < R) {r : I} (hr : 0 < r) :
    depth n (fan n Q R 0 r - Q) = 0 ∧ ((fan n Q R 0 r - Q) / (n : ℂ)).im < 0 := by
  have hp : 0 < (r : ℝ) := hr
  rw [fan_depth, fan_coord]
  norm_num
  nlinarith [mul_pos hR hp]

theorem fan_high (hR : 0 < R) {r : I} (hr : 0 < r) :
    depth n (fan n Q R 1 r - Q) = 0 ∧ 0 < ((fan n Q R 1 r - Q) / (n : ℂ)).im := by
  have hp : 0 < (r : ℝ) := hr
  rw [fan_depth, fan_coord]
  norm_num
  nlinarith [mul_pos hR hp]

end SquarePeg.Support
