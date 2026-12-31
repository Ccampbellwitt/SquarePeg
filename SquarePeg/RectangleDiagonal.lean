import Mathlib
/-! Scalar identities used in rectangle diagonal insertion and retargeting.
Geometric degree and winding topology remain paper-level. -/
namespace SquarePeg.RectangleDiagonal
theorem all_level_count {a : ℤ} (ha : a ≠ 0) :
    (if 0 < a then a else -a-1) +
    (if 0 < a then a-1 else -a) = 2*|a|-1 := by
  by_cases h : 0 < a
  · simp [h, abs_of_pos h] <;> omega
  · have hn : a < 0 := by omega
    simp [h, abs_of_neg hn] <;> omega

theorem strict_inner_combo {p y l : ℝ}
    (hy : y < p) (hl : l < 1) :
    (1-l)*y+l*p < p := by
  have hm : 0 < (1-l)*(p-y) := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hy)
  nlinarith

theorem reciprocal_product {P Y X Z : ℂ}
    (h : P+Y = X+Z) : (X-P)*(Z-P) = (X-Y)*(Z-Y) := by
  have hx : X-P = -(Z-Y) := by linear_combination -h
  have hz : Z-P = -(X-Y) := by linear_combination -h
  rw [hx,hz]
  ring

theorem local_jacobian (w h : ℝ) :
    (-1)*((-1)*h-(-1)*(h-w)) - (h+w) = -h := by ring

theorem graph_determinant_negative {e1 e3 x z : ℝ}
    (h1 : 0 < e1) (h3 : 0 < e3) (hx : 0 < x) (hz : z < 0) :
    e1*z-e3*x < 0 := by
  have hp : 0 < e3*x := mul_pos h3 hx
  have hn : e1*z < 0 := mul_neg_of_pos_of_neg h1 hz
  linarith

theorem retarget_graph {P X Z Y : ℂ} {L : ℝ}
    (h : X+Z=P+(P+(L : ℂ)*(Y-P))) :
    (X-P)+(Z-P)=(L : ℂ)*(Y-P) := by
  linear_combination h

theorem retarget_one_collapse {r t L : ℝ}
    (hr : 0 < r) (hL : 0 < L) (ht : t = L*r) :
    0 < t := by rw [ht]; exact mul_pos hL hr

end SquarePeg.RectangleDiagonal
