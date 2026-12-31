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

/-- Equal adjacent legs give perpendicular diagonals. -/
theorem rhombus_diagonal_dot {x₁ x₂ z₁ z₂ : ℝ}
    (h : x₁^2+x₂^2=z₁^2+z₂^2) :
    (x₁+z₁)*(x₁-z₁)+(x₂+z₂)*(x₂-z₂)=0 := by
  nlinarith

/-- At the zero-angle limit, a beyond marker does not coalesce with the legs. -/
theorem beyond_zero_angle_separation {s l : ℝ} (hs : 0 < s) (hl : 1 ≤ l) :
    s < 2*l*s := by
  have h := mul_nonneg (sub_nonneg.mpr hl) hs.le
  nlinarith

/-- Two strictly inward exposing readings cannot be antipodal about P. -/
theorem no_antipodal_exposing {p x z : ℝ} (hx : x < p) (hz : z < p) :
    x+z ≠ 2*p := by
  intro h
  linarith

/-- Cross marks on equal legs have the same radius exactly at equal fractions. -/
theorem equal_fraction_of_positive_leg {s u v : ℝ} (hs : 0 < s) :
    s*u=s*v ↔ u=v := by
  constructor
  · intro h
    have h0 : s*(u-v)=0 := by nlinarith
    rcases mul_eq_zero.mp h0 with hz | hz
    · exact False.elim ((ne_of_gt hs) hz)
    · exact sub_eq_zero.mp hz
  · intro h
    rw [h]

theorem rhombus_diagonal_difference (vx vy ux uy : ℝ) :
    (vx+ux)^2+(vy+uy)^2-((vx-ux)^2+(vy-uy)^2)=4*(vx*ux+vy*uy) := by ring

theorem rhombus_diagonal_floor {vx vy ux uy : ℝ}
    (heq : ux^2+uy^2=vx^2+vy^2) (hdot : 0≤vx*ux+vy*uy) :
    2*(vx^2+vy^2)≤(vx+ux)^2+(vy+uy)^2 := by nlinarith

/-- Shape-defect identity for the explicit local parallelogram model. -/
theorem local_shape_defect_D (s t : ℝ) :
    (1+s+s^2)^2+(-s+s^2)^2-((t+t^2)^2+(1-t+t^2)^2)
      = (s+t)*(2+(s-t)*(4+2*(s^2+t^2))) := by ring

theorem local_shape_defect_T (s t : ℝ) :
    (1+s+s^2)*(t+t^2)+(-s+s^2)*(1-t+t^2)
      = t-s+(s+t)^2+2*s^2*t^2 := by ring

/-- Positive unequal antipodal legs place the fourth mark inside the longer leg. -/
theorem collinear_wall_interval {s t : ℝ} (ht : 0 < t) (hst : t < s) :
    0 < s-t ∧ s-t < s := by constructor <;> linarith

/-- Interior interpolation keeps the predicted point strictly bracketed. -/
theorem outer_retarget_bracket {x t l : ℝ} (hxt : x < t) (hl : 0 < l) (hh : l < 1) :
    x < x+l*(t-x) ∧ x+l*(t-x) < t := by
  have h₁ := mul_pos hl (sub_pos.mpr hxt)
  have h₂ := mul_pos (sub_pos.mpr hh) (sub_pos.mpr hxt)
  constructor <;> nlinarith

/-- Extension past the outer mark keeps both actual marks before prediction. -/
theorem outer_retarget_beyond {x t l : ℝ} (hxt : x < t) (hl : 1 < l) :
    t < x+l*(t-x) := by
  have h := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hxt)
  nlinarith

end SquarePeg.RectangleDiagonal
