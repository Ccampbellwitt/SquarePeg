import SquarePeg.GlobalWindingRadialBalance

namespace SquarePeg

/-! Exact algebra for the intrinsic-distance and power-spiral arguments.
The analytic conformal, approximation and asymptotic steps are in the note. -/

theorem spiral_completion_side_sq (a b : ℝ) :
    ((a+b)/2)^2+((b-a)/2)^2=(a^2+b^2)/2 := by ring

theorem spiral_completion_side_dot (a b : ℝ) :
    ((a+b)/2)*((a-b)/2)+((b-a)/2)*((a+b)/2)=0 := by ring

theorem spiral_completion_noncollapse (a b : ℝ)
    (h : 0 < a^2+b^2) :
    0 < ((a+b)/2)^2+((b-a)/2)^2 := by
  rw [spiral_completion_side_sq]
  linarith

theorem spiral_first_order_norm (u k : ℝ) :
    ((k-u)/2)^2+((-u-k)/2)^2=(u^2+k^2)/2 := by ring

theorem spiral_first_order_nonzero (u k : ℝ) (hk : 0 < k) :
    0 < ((k-u)/2)^2+((-u-k)/2)^2 := by
  rw [spiral_first_order_norm]
  nlinarith [sq_nonneg u]

theorem spiral_first_order_separation (k : ℝ) :
    ((k-0)/2)^2+((-0-k)/2)^2 <
    ((k-1)/2)^2+((-1-k)/2)^2 := by nlinarith

theorem intrinsic_area_budget (A K w D : ℝ)
    (h : 2*A ≤ K*w*D) (hK : 0 ≤ K) (hw : 0 ≤ w) (hD : 0 ≤ D) :
    A ≤ K*w*D/2 := by linarith

theorem intrinsic_distance_lower (A K w D e : ℝ)
    (h : 2*A ≤ K*w*D) (he : e ≤ A) (hK : 0 < K) (hw : 0 < w) :
    2*e/(K*w) ≤ D := by
  apply (div_le_iff₀ (mul_pos hK hw)).2
  linarith

theorem intrinsic_bounded_contradiction (A K w D M e : ℝ)
    (h : 2*A ≤ K*w*D) (he : e ≤ A) (hK : 0 ≤ K)
    (hw : 0 ≤ w) (hD : D ≤ M) (hs : K*w*M < 2*e) : False := by
  have hmul := mul_le_mul_of_nonneg_left hD (mul_nonneg hK hw)
  linarith

theorem boundary_edge_perturbation (x y a b : ℝ) :
    (x+a)^2+(y+b)^2 ≤ 2*(x^2+y^2)+2*(a^2+b^2) := by
  nlinarith [sq_nonneg (x-a), sq_nonneg (y-b)]

theorem boundary_area_expansion (x y X Y a b c d : ℝ) :
    (x+a)*(Y+d)-(y+b)*(X+c)-(x*Y-y*X) =
      (a*Y-b*X)+(x*d-y*c)+(a*d-b*c) := by ring

theorem boundary_det_bound (x y a b : ℝ) :
    (x*b-y*a)^2 ≤ (x^2+y^2)*(a^2+b^2) := by
  nlinarith [sq_nonneg (x*a+y*b)]

theorem cusp_no_peak_then_trough (y0 y1 y2 y3 : ℝ)
    (h01 : y0 < y1) (h12 : y2 < y1) (h23 : y2 < y3)
    (h : y1 ≤ max y0 y2) : False := by
  rcases le_total y0 y2 with hle | hle
  · rw [max_eq_right hle] at h
    linarith
  · rw [max_eq_left hle] at h
    linarith

theorem cusp_no_trough_then_peak (y0 y1 y2 y3 : ℝ)
    (h01 : y1 < y0) (h12 : y1 < y2) (h23 : y3 < y2)
    (h : y2 ≤ max y1 y3) : False := by
  rcases le_total y1 y3 with hle | hle
  · rw [max_eq_right hle] at h
    linarith
  · rw [max_eq_left hle] at h
    linarith

end SquarePeg
