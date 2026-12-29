import SquarePeg.NestedChain

/-! # Every angle of a genuine child is nonobtuse -/
noncomputable section
namespace SquarePeg.Nested
open Set SidePasting Transport

variable {γ : ℝ → ℂ} {a : Sectors γ} {j : Test} {p : Plane}

def bendDot (U V W : ℂ) := (V-U).re * (W-V).re + (V-U).im * (W-V).im

private theorem triangle_aux (H X Y : ℂ) (eq : bendDot H X Y = 0) :
    bendDot H X Y ≤ 0 ∧ bendDot H Y X ≤ 0 ∧ bendDot X H Y ≤ 0 ∧ dist H X ≤ dist H Y := by
  refine ⟨eq.le,?_,?_,?_⟩
  · have e : bendDot H Y X = -bendDot H X Y - (Y.re-X.re)^2 - (Y.im-X.im)^2 := by
      simp only [bendDot,Complex.sub_re,Complex.sub_im]; ring
    rw [e,eq]
    linarith [sq_nonneg (Y.re-X.re),sq_nonneg (Y.im-X.im)]
  · have e : bendDot X H Y = -bendDot H X Y - (X.re-H.re)^2 - (X.im-H.im)^2 := by
      simp only [bendDot,Complex.sub_re,Complex.sub_im]; ring
    rw [e,eq]
    linarith [sq_nonneg (X.re-H.re),sq_nonneg (X.im-H.im)]
  rw [dist_eq_norm_sub,dist_eq_norm_sub,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [bendDot,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at eq ⊢
  nlinarith only [eq,sq_nonneg (Y.re-X.re),sq_nonneg (Y.im-X.im)]

theorem triangle_dots (h : Calibrated a) (w : wing j) (m : p ∈ live j γ) :
    let H := γ (base j p)
    let X := γ (leg j p)
    let Y := γ (reading j a p)
    bendDot H X Y ≤ 0 ∧ bendDot H Y X ≤ 0 ∧ bendDot X H Y ≤ 0 ∧ dist H X ≤ dist H Y := by
  apply triangle_aux
  rw [← (read _ h m).2.1,formula h w]
  rcases w with rfl|rfl <;>
    norm_num [bendDot,factor,Test.sign,Complex.mul_re,Complex.mul_im] <;> ring

end SquarePeg.Nested
end
