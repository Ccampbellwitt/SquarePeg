import Mathlib
namespace SquarePeg

theorem polygon_parity_triangle_det (k : ℝ) :
    (-1 : ℝ)*(-1-k) + k = 1+2*k := by ring

theorem polygon_parity_triangle_contact (a s k : ℝ)
    (h₁ : a=k*s) (h₂ : a+s+k*s=1) :
    (1+2*k)*s=1 := by nlinarith

theorem polygon_parity_triangle_unique (s t k : ℝ)
    (hk : 0 < 1+2*k)
    (hs : (1+2*k)*s=1) (ht : (1+2*k)*t=1) :
    s=t := by
  apply mul_left_cancel₀ (ne_of_gt hk)
  linarith

theorem polygon_parity_contact_monotone (x y e k : ℝ)
    (h : x < y) (he : 0 < 1-e^2)
    (hk : (1-e^2)*(y-x) ≤ k) : 0 < k := by
  exact lt_of_lt_of_le (mul_pos he (sub_pos.mpr h)) hk

theorem polygon_parity_interp_positive (x y t : ℝ)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 < (1-t)*x+t*y := by
  rcases eq_or_lt_of_le ht with h | h
  · simp [← h, hx]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) hx.le) (mul_pos h hy)

theorem polygon_parity_interp_error (t : ℝ) :
    t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]

theorem polygon_parity_quadratic_zero (l t : ℝ)
    (hl : -1 < l) (hu : l < 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : 2*l+t*l^2=0) : l=0 := by
  have hp : 0 < 2+t*l := by
    nlinarith [mul_nonneg ht (show 0 ≤ l+1 by linarith)]
  have hz : l*(2+t*l)=0 := by nlinarith
  exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt hp)

theorem polygon_parity_three : (3 : ZMod 2)=1 := by decide

end SquarePeg
