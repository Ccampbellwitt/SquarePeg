import SquarePeg.Trapezoid

/-!
# A lower bound for every projection of the terminal trapezoid

The two diagonals have the same length and are perpendicular. In
any direction one projects to at least half the sum of the bases.
Every pairwise distance is strictly less than that sum.
-/

noncomputable section
namespace SquarePeg.TrapezoidWidth
open Set Real InvariantFour BalancedContinuum Trapezoid
variable {γ : ℝ → ℂ} {β η : ℝ} {q : Four}

/-- Diameter of the four vertices, in the order A,B,D,C. -/
def diameter (q : Four) : ℝ :=
  max (max ‖firstDiag q‖ ‖secondDiag q‖)
    (max (max ‖outer q‖ ‖Trapezoid.inner q‖)
      (max ‖q.1.2-q.1.1‖ ‖q.2.2-q.2.1‖))

def spread (q : Four) (w : ℂ) : ℝ :=
  max |(w * firstDiag q).re| |(w * secondDiag q).re|

private theorem equal_pair (x y : ℂ) (e : ‖x‖^2 - ‖y‖^2 = 0)
    (h : x.re*y.re + x.im*y.im = 0) :
    x.re^2 + y.re^2 = ‖x‖^2 := by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply] at e
  have k : (x.re^2 + y.re^2 - x.im^2 - y.im^2)^2 +
      (2 * (x.re*x.im + y.re*y.im))^2 = 0 := by
    linear_combination
      ((x.re*x.re + x.im*x.im) - (y.re*y.re + y.im*y.im)) * e +
      (4 * (x.re*y.re + x.im*y.im)) * h
  have z : x.re^2 + y.re^2 - x.im^2 - y.im^2 = 0 := by
    apply sq_eq_zero_iff.mp
    linarith only [k,sq_nonneg (2 * (x.re*x.im + y.re*y.im)),
      sq_nonneg (x.re^2 + y.re^2 - x.im^2 - y.im^2)]
  rw [Complex.sq_norm,Complex.normSq_apply]
  linarith only [e,z]

private theorem identity (x y w : ℂ) (e : ‖x‖^2 - ‖y‖^2 = 0)
    (h : x.re*y.re + x.im*y.im = 0) :
    2 * ((w*x).re^2 + (w*y).re^2) = (‖w‖ * ‖x+y‖)^2 := by
  have ew : ‖w*x‖^2 - ‖w*y‖^2 = 0 := by
    rw [norm_mul,norm_mul,mul_pow,mul_pow]
    linear_combination ‖w‖^2 * e
  have hw : (w*x).re*(w*y).re + (w*x).im*(w*y).im = 0 := by
    simp only [Complex.mul_re,Complex.mul_im]
    linear_combination (w.re^2+w.im^2) * h
  have a : ‖x+y‖^2 = 2 * ‖x‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im] at e ⊢
    linear_combination 2 * h - e
  rw [equal_pair _ _ ew hw,norm_mul,mul_pow,mul_pow,a]
  ring

theorem projection (h : Fits γ β η q) (t : Target q) (w : ℂ) :
    ‖w‖ * ‖K q‖ ≤ 2 * spread q w := by
  have e : 2 * ((w * firstDiag q).re^2 + (w * secondDiag q).re^2) =
      (‖w‖ * ‖K q‖)^2 :=
    identity (firstDiag q) (secondDiag q) w h.ray.1 t.1
  have a : |(w * firstDiag q).re| ≤ spread q w := le_max_left _ _
  have b : |(w * secondDiag q).re| ≤ spread q w := le_max_right _ _
  have aa := pow_le_pow_left₀ (abs_nonneg _) a 2
  have bb := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at aa bb
  exact le_of_sq_le_sq (by linarith only [aa,bb,e])
    (mul_nonneg (by norm_num) ((abs_nonneg _).trans a))

private theorem half_bound {z x y : ℂ} (e : 2*z = x+y)
    (k : ‖y‖ < ‖x‖) : ‖z‖ < ‖x‖ := by
  have u := norm_add_le x y
  rw [← e,norm_mul] at u
  have two : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [two] at u
  linarith only [u,k]

theorem diameter_lt (h : Fits γ β η q) (t : Target q) :
    diameter q < ‖K q‖ := by
  have hk := norm_pos_iff.mpr h.nonzero
  have e : ‖firstDiag q‖^2 - ‖secondDiag q‖^2 = 0 := h.ray.1
  have dot : (firstDiag q).re*(secondDiag q).re + (firstDiag q).im*(secondDiag q).im = 0 :=
    t.1
  have a : ‖K q‖^2 = 2 * ‖firstDiag q‖^2 := by
    unfold K
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im] at e ⊢
    linear_combination 2 * dot - e
  have b : ‖H q‖ = ‖K q‖ := by
    have s : ‖H q‖^2 = ‖K q‖^2 := by linarith only [(geometry q).2,t.1]
    exact le_antisymm (le_of_sq_le_sq s.le hk.le) (le_of_sq_le_sq s.ge (norm_nonneg _))
  have k : ‖defect q‖ < ‖H q‖ := by
    rw [b]
    exact (div_lt_one hk).mp h.tilt.2
  have l : 2*(q.1.2-q.1.1) = H q + defect q := by
    unfold H firstDiag secondDiag defect
    ring
  have r : 2*(q.2.1-q.2.2) = H q + -defect q := by
    unfold H firstDiag secondDiag defect
    ring
  obtain ⟨_,_,_,i,j⟩ := bases h
  have small := mul_lt_mul_of_pos_right h.tilt.2 hk
  unfold diameter
  simp only [max_lt_iff]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · exact (sq_lt_sq₀ (norm_nonneg _) hk.le).mp (by linarith only [a,sq_pos_of_pos hk])
  · exact (sq_lt_sq₀ (norm_nonneg _) hk.le).mp (by linarith only [a,e,sq_pos_of_pos hk])
  · linarith only [i,hk,mul_nonneg h.tilt.1 hk.le]
  · linarith only [j,small]
  · exact (half_bound l k).trans_eq b
  · rw [norm_sub_rev]
    exact (half_bound r (by rw [norm_neg]; exact k)).trans_eq b

/-- At least one diagonal projects to strictly more than half the
four-point diameter in each unit direction. -/
theorem wide (h : Fits γ β η q) (t : Target q) (w : ℂ) (hw : w ≠ 0) :
    ‖w‖ * diameter q < 2 * spread q w :=
  (mul_lt_mul_of_pos_left (diameter_lt h t) (norm_pos_iff.mpr hw)).trans_le (projection h t w)

end SquarePeg.TrapezoidWidth
end
