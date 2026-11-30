import Mathlib

namespace SquarePeg

/-! Scalar supporting estimates for conformal signed-area control.
The analytic hypotheses are supplied by the paper-level argument. -/

theorem signedArea_center_translation (x y dx dy px py : ℝ) :
    (x*dy-y*dx)/2 =
      ((x-px)*dy-(y-py)*dx)/2 + (px*dy-py*dx)/2 := by
  ring

theorem signedArea_cauchy_bound (B L h w E : ℝ)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (hb : B ≤ w*L/2) (he : L^2 ≤ h*E) :
    B^2 ≤ h*w^2*E/4 := by
  have hwl : 0 ≤ w*L/2 := by positivity
  have hs : 0 ≤ (w*L/2-B)*(w*L/2+B) :=
    mul_nonneg (sub_nonneg.mpr hb) (add_nonneg hwl hB)
  have ht := mul_nonneg (sq_nonneg w) (sub_nonneg.mpr he)
  nlinarith only [hs, ht]

theorem signedArea_collar_energy_factor (h E R : ℝ)
    (hh : h < 1) (he : (1-h)*R ≤ E) :
    R ≤ E/(1-h) := by
  apply (le_div_iff₀ (sub_pos.mpr hh)).2
  simpa [mul_comm] using he

theorem signedArea_markov_factor (m c K : ℝ)
    (hc : 0 < c) (h : c^2*m ≤ K) :
    m ≤ K/c^2 := by
  apply (le_div_iff₀ (pow_pos hc 2)).2
  simpa [mul_comm] using h

theorem signedArea_normalized_exception_bound (h w E c m : ℝ)
    (hh : 0 < h) (hh' : h < 1) (hc : 0 < c)
    (hm : m*(4*c^2*(1-h)) ≤ h*w^2*E) :
    m/h ≤ w^2*E/(4*c^2*(1-h)) := by
  have hd : 0 < 4*c^2*(1-h) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hc 2)) (sub_pos.mpr hh')
  apply (div_le_div_iff₀ hh hd).2
  simpa [mul_assoc, mul_left_comm, mul_comm] using hm

theorem signedArea_two_radial_errors (A u v area tail shift : ℝ)
    (hA : |A| ≤ area) (hu : |u| ≤ tail+shift)
    (hv : |v| ≤ tail+shift) :
    |A+u-v| ≤ area+2*tail+2*shift := by
  have h₁ := abs_sub (A+u) v
  have h₂ := abs_add A u
  linarith

theorem signedArea_seam_error (I J C : ℝ)
    (hI : |I| ≤ C) (hJ : |J| ≤ C) :
    |I-J| ≤ 2*C := by
  have h := abs_sub I J
  linarith

theorem signedArea_uniform_cauchy_budget (a b c eps : ℝ)
    (ha : a ≤ eps/3) (hb : b ≤ eps/3) (hc : c ≤ eps/3) :
    a+b+c ≤ eps := by
  linarith

end SquarePeg
