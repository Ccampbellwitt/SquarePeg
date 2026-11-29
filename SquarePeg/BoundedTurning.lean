import Mathlib

namespace SquarePeg

theorem rhombus_diameter_energy (A B : ℝ) :
    4 * max (A^2) (B^2) =
      2 * (A^2+B^2+|A^2-B^2|) := by
  rcases le_total (A^2) (B^2) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem rhombus_turning_imbalance (A B r q K : ℝ)
    (hr : 0 < r) (he : A^2+B^2=r^2)
    (hq : q*r^2=A^2-B^2)
    (hd : 4*max (A^2) (B^2) ≤ K^2*r^2) :
    2*(1+|q|) ≤ K^2 := by
  have h := rhombus_diameter_energy A B
  rw [he, ← hq, abs_mul, abs_of_nonneg (sq_nonneg r)] at h
  apply le_of_not_gt
  intro hn
  have hp := mul_pos (sub_pos.mpr hn) (pow_pos hr 2)
  nlinarith only [h,hd,hp]

theorem rhombus_turning_excludes (q K : ℝ)
    (h : 2*(1+|q|) ≤ K^2) (hk : K^2 < 2) : False := by
  linarith [abs_nonneg q]

theorem rhombus_turning_q_bound (q K : ℝ)
    (h : 2*(1+|q|) ≤ K^2) : |q| ≤ K^2/2-1 := by
  linarith

theorem rhombus_combined_obstruction (r b q K : ℝ)
    (hs : r^2*(1-q^2) ≤ 4*b^2)
    (ht : 2*(1+|q|) ≤ K^2) :
    r^2*K^2*(4-K^2) ≤ 16*b^2 := by
  have h1 : 0 ≤ K^2/2-1-|q| := by linarith
  have h2 : 0 ≤ K^2/2-1+|q| := by linarith [abs_nonneg q]
  have h3 := mul_nonneg h1 h2
  have ha : |q|^2=q^2 := sq_abs q
  have h4 : 0 ≤ (K^2/2-1)^2-q^2 := by nlinarith only [h3,ha]
  have h5 := mul_nonneg h4 (sq_nonneg r)
  nlinarith only [h5,hs]

end SquarePeg
