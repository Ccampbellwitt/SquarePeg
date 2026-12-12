import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SquarePeg

/-! Algebra for the annular/corrugated audit. No topological extraction,
implicit function, Taylor estimate, or square existence theorem is asserted here. -/

theorem corrugated_contact_det (r a : ℝ) :
    (-2*r+a)*(-2*r+a) - (2*r+a)*(-2*r-a) = 8*r^2+2*a^2 := by ring

theorem corrugated_contact_det_pos (r a : ℝ) (hr : 0 < r) :
    0 < (-2*r+a)*(-2*r+a) - (2*r+a)*(-2*r-a) := by
  rw [corrugated_contact_det]
  nlinarith [sq_nonneg a, pow_pos hr 2]

theorem corrugated_centered_balance (x y r : ℝ) :
    ((x+r)^2+y^2) - (x^2+(y+r)^2) +
    ((x-r)^2+y^2) - (x^2+(y-r)^2) = 0 := by ring

theorem corrugated_residual_reduction (a b c d : ℝ)
    (h1 : a-c=0) (h2 : b-d=0) (h3 : a+b+c+d=0) :
    c=a ∧ b= -a ∧ d= -a := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem corrugated_quarter_turn (a b c d : ℝ) :
    b-c+d-a = -(a-b+c-d) := by ring

theorem corrugated_phase_positive (h H1 H2 H3 p pi e : ℝ)
    (hb : h-H1+H2-H3=pi*p+e)
    (h1 : H1=0) (h3 : H3= -2*pi*p) :
    H2+2*pi*p=pi*p-h+e := by linarith

theorem corrugated_phase_negative (h H1 H2 H3 p pi e : ℝ)
    (hb : h-H1+H2-H3=pi*p+e)
    (h1 : H1=0) (h3 : H3=0) :
    H2-2*pi*p= -pi*p-h+e := by linarith

theorem corrugated_phase_signs (p pi E h e : ℝ)
    (hp : 0 < pi*p) (hE : E < pi*p) (he : -E ≤ e) (he' : e ≤ E)
    (hh : pi*p+E < h) :
    0 < pi*p+e ∧ pi*p-h+e < 0 := by
  constructor <;> linarith

theorem corrugated_phase_negative_signs (p pi E h e : ℝ)
    (hE : E < pi*p) (he : -E ≤ e) (he' : e ≤ E)
    (hh : h < -pi*p-E) :
    -pi*p+e < 0 ∧ 0 < -pi*p-h+e := by
  constructor <;> linarith

theorem corrugated_pitch_threshold (m w p pi C : ℝ)
    (hp : 0 < p) (hw : 0 < w) (h : w=2*pi*m*p)
    (hm : 0 < m) (hC : 0 < C) (hpi : 0 < pi) (hbound : p ≤ C*w^2) :
    1 ≤ 2*pi*m*C*w := by
  have hm2 : 0 ≤ 2*pi*m := by positivity
  have hh := mul_le_mul_of_nonneg_left hbound hm2
  apply (mul_le_mul_iff_of_pos_right hw).mp
  calc
    1*w = 2*pi*m*p := by linarith
    _ ≤ (2*pi*m)*(C*w^2) := hh
    _ = (2*pi*m*C*w)*w := by ring

theorem annular_sector_diameter_sq (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (11/10 : ℝ)*a) :
    (b-a)^2+b^2 ≤ (122/100 : ℝ)*a^2 := by
  have h1 : (b-a)^2 ≤ (a/10)^2 := by
    have h := mul_nonneg (show 0 ≤ a/10-(b-a) by linarith)
      (show 0 ≤ a/10+(b-a) by linarith)
    nlinarith
  have h2 : b^2 ≤ ((11/10 : ℝ)*a)^2 := by
    have h := mul_nonneg (show 0 ≤ (11/10 : ℝ)*a-b by linarith)
      (show 0 ≤ (11/10 : ℝ)*a+b by linarith)
    nlinarith
  nlinarith

theorem annular_seam_clearance (N w mu : ℝ)
    (hN : 0 < N) (h : 2*N*mu ≤ w) :
    mu ≤ w/(2*N) := by
  apply (le_div_iff₀ (show 0 < 2*N by positivity)).2
  calc
    mu*(2*N) = 2*N*mu := by ring
    _ ≤ w := h

theorem annular_detour_bound (H W V pi : ℝ)
    (hWV : W ≤ V) (h : H-4*pi ≤ W+6*V) :
    (H-4*pi)/7 ≤ V := by linarith

end SquarePeg

namespace SquarePeg

/-- Shifted reference labels and three independent contact errors. -/
theorem corrugated_shifted_balance (h A B D p pi n k e u v z : ℝ)
    (hb : h-A+B-D = pi*p+e)
    (hA : A = 2*pi*p*n+u) (hD : D = 2*pi*p*n+v) :
    B-(2*pi*p*(2*n+k)+z) = (1-2*k)*pi*p-h+e+u+v-z := by
  rw [show B = pi*p+e-h+A+D by linarith, hA, hD]
  ring

/-- Worst case error margin on either pair of opposite faces. -/
theorem corrugated_face_margin (t h e u v z E d : ℝ)
    (he : |e| ≤ E) (hu : |u| ≤ d) (hv : |v| ≤ d) (hz : |z| ≤ d)
    (hgap : E + 3*d < t-h) :
    0 < t-h+e+u+v-z := by
  linarith [(abs_le.mp he).1, (abs_le.mp hu).1, (abs_le.mp hv).1, (abs_le.mp hz).2]

end SquarePeg
