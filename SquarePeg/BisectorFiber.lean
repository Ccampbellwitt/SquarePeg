import Mathlib

/-! Algebra of the actual bisector-marker fiber. The arc-isotopy
and degree/excision proofs are paper geometry. -/
namespace SquarePeg.BisectorFiber

theorem residual_dot (mx my zx zy xx xy : ℝ) :
    (mx-zx)^2+(my-zy)^2 - ((mx-xx)^2+(my-xy)^2) =
      2*(mx*(xx-zx)+my*(xy-zy)) + (zx^2+zy^2)-(xx^2+xy^2) := by
  ring

/-- Squared distance on the chord, at equal distance to its endpoints,
forces the interpolation parameter of the opposite endpoint to be zero. -/
theorem chord_parameter_zero {d s : ℝ} (hd : 0 < d)
    (hs : 0 ≤ s) (hu : s ≤ 1)
    (heq : (1-s)^2*d = d) : s = 0 := by
  have he : ((1-s)^2-1)*d = 0 := by
    calc
      ((1-s)^2-1)*d = (1-s)^2*d-d := by ring
      _ = 0 := by rw [heq]; ring
  have h : (1-s)^2-1 = 0 :=
    (mul_eq_zero.mp he).resolve_right hd.ne'
  nlinarith [mul_nonneg hs (sub_nonneg.mpr hu)]

theorem exact_split {a b m u v : ℤ}
    (ha : a = m+u) (hb : b = -m+v) :
    (u = 0 ∧ v = 0) ↔ (a = m ∧ b = -m) := by omega

end SquarePeg.BisectorFiber
