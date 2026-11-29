import Mathlib

namespace SquarePeg

theorem cusp_width_lower (H l e : ℝ)
    (h : |l-H| ≤ e^2*l) :
    H ≤ (1+e^2)*l := by
  have hh := (abs_le.mp h).1
  nlinarith only [hh]

theorem cusp_width_upper (H l e : ℝ)
    (h : |l-H| ≤ e^2*l) :
    (1-e^2)*l ≤ H := by
  have hh := (abs_le.mp h).2
  nlinarith only [hh]

theorem cusp_fixed_point_unique (x y k : ℝ)
    (hk : k < 1) (h : |x-y| ≤ k*|x-y|) : x = y := by
  by_contra hn
  have hp : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hh := mul_pos (sub_pos.mpr hk) hp
  nlinarith only [hh,h]

theorem cusp_square_components (l d k h : ℝ)
    (hl : 0 < l) (hh : 0 < h)
    (he : l^2+d^2=k^2+h^2) (hp : l*k=d*h) :
    h = l ∧ k = d := by
  have h1 : l^2*k^2=d^2*h^2 := by
    calc
      _ = (l*k)^2 := by ring
      _ = (d*h)^2 := by rw [hp]
      _ = _ := by ring
  have h2 := congrArg (fun x : ℝ => l^2*x) he
  change l^2*(l^2+d^2) = l^2*(k^2+h^2) at h2
  have h3 : (l^2+d^2)*(l^2-h^2)=0 := by
    calc
      _ = l^2*(l^2+d^2) - l^2*(k^2+h^2) + (l^2*k^2-d^2*h^2) := by ring
      _ = 0 := by rw [h2, h1]; ring
  have h4 : 0 < l^2+d^2 := by positivity
  have h5 := (mul_eq_zero.mp h3).resolve_left (ne_of_gt h4)
  have hf : (l-h)*(l+h)=0 := by nlinarith only [h5]
  have hs : l+h ≠ 0 := ne_of_gt (add_pos hl hh)
  have hz := (mul_eq_zero.mp hf).resolve_right hs
  have h6 : h = l := (sub_eq_zero.mp hz).symm
  subst h
  constructor
  · rfl
  · have h7 : l*(k-d)=0 := by nlinarith only [hp]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h7).resolve_left (ne_of_gt hl))

theorem cusp_quadratic_span (A B l : ℝ)
    (h : A-B=2*A*B*l) (hab : A*B ≤ 0)
    (hl : 0 < l) (hAB : B < A) : False := by
  have hn := mul_nonpos_of_nonpos_of_nonneg hab (le_of_lt hl)
  nlinarith only [h,hn,hAB]

theorem cusp_quadratic_span_positive (A B l : ℝ)
    (h : A-B=2*A*B*l) (hab : 0 < A*B) :
    l = (A-B)/(2*A*B) := by
  apply (eq_div_iff (show 2*A*B ≠ 0 by
    have hp : 0 < 2*A*B := by nlinarith only [hab]
    exact ne_of_gt hp)).2
  nlinarith only [h]

theorem cusp_relative_growth (H l e M D : ℝ)
    (hl : 0 < l) (hH : 0 < H) (he : 0 ≤ e)
    (hM : 0 ≤ M) (hk : 0 < 1-e^2)
    (hw : (1-e^2)*l ≤ H)
    (hd : |D| ≤ M*e*l^2) :
    |D| * (1-e^2) ≤ M*e*l*H := by
  have h1 := mul_le_mul_of_nonneg_right hd (le_of_lt hk)
  have h2 := mul_le_mul_of_nonneg_left hw (show 0 ≤ M*e*l by positivity)
  nlinarith only [h1,h2]

theorem cusp_log_step (x y C v : ℝ)
    (h : x ≤ y+C*v) : y ≥ x-C*v := by linarith

theorem cusp_log_budget (x y z C v w : ℝ)
    (h1 : y ≥ x-C*v) (h2 : z ≥ y-C*w) :
    z ≥ x-C*(v+w) := by linarith

end SquarePeg
