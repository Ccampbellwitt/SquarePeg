import SquarePeg.AngularConcentration
import SquarePeg.TwoEndedStrand

namespace SquarePeg

/-! Exact scalar support for the post-162 concentration and action research.
No analytic compactness, measure theory, Brouwer degree, Whitney extension
or Morse--Sard theorem is asserted to be formalized in this module. -/

theorem crosscut_mean_error (a b y d e : ℝ)
    (ha : |a-(y+d/2)| ≤ e) (hb : |b-(y-d/2)| ≤ e) :
    |(a+b)/2-y| ≤ e ∧ |(a-b)/2-d/2| ≤ e := by
  obtain ⟨al,au⟩ := abs_le.mp ha
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem crosscut_contrast_margin (d e : ℝ)
    (hd : |d| ≤ 4/100) (he : |e| ≤ 2/100) :
    14/100 ≤ d+20/100+e ∧ d-20/100+e ≤ -(14/100) := by
  obtain ⟨dl,du⟩ := abs_le.mp hd
  obtain ⟨el,eu⟩ := abs_le.mp he
  constructor <;> linarith

theorem crosscut_contact_zero (a b c d : ℝ)
    (h1 : (a+b)/2=0) (h2 : (a-b)/2=0)
    (h3 : (c+d)/2=0) (h4 : d-c=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem excursion_reflection_diameter (a b x y : ℝ)
    (hl : a < 2*x-y) (hr : 2*y-x < b) :
    3*(y-x) < b-a := by linarith

theorem excursion_geometric_integral (C w : ℝ) (n : ℕ) :
    C*w*(2/3:ℝ)^n =
      3*C*w*((2/3:ℝ)^n-(2/3:ℝ)^(n+1)) := by
  rw [pow_succ]
  ring

theorem excursion_matched_boundary (a b H J : ℝ) :
    (b*H-a*H-J)/2= -(J-H*(b-a))/2 := by ring

theorem excursion_boundary_term (s theta J P : ℝ)
    (h : P=(s*theta-J)/2) :
    s*theta=2*P+J := by linarith

theorem crossscale_discriminant_budget (D a b t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hscale : a*t ≤ 10/7)
    (hD : (45/100)*a*b*t-a^2*b*t^2/256 ≤ D) :
    0 < D := by
  have hp : 0 < a*b*t := mul_pos (mul_pos ha hb) ht
  have hm := mul_le_mul_of_nonneg_right hscale (le_of_lt hp)
  nlinarith only [hD,hp,hm]

theorem smallroot_radial_identity (T S U V : ℝ)
    (hT : T ≠ 0) (h : 4*T^2-4*S*T+U^2+V^2=0) :
    T+(U^2+V^2)/(4*T)=S := by
  have hh : 4*T ≠ 0 := mul_ne_zero (by norm_num) hT
  field_simp [hh,hT]
  nlinarith only [h]

theorem smallroot_vertex_radius (c U V S : ℝ)
    (hc : c ≠ 0) (hS : c^2+(U^2+V^2)/(4*c^2)=S) :
    (c+U/(2*c))^2+(-V/(2*c))^2=S+U := by
  calc
    (c+U/(2*c))^2+(-V/(2*c))^2 =
        c^2+(U^2+V^2)/(4*c^2)+U := by
      field_simp [hc] <;> ring
    _ = S+U := by rw [hS]

theorem smallroot_linear_phase (t₀ t₁ t₂ t₃ : ℝ)
    (h : t₀+t₂=t₁+t₃) :
    (t₀-t₂)/2-(t₁-t₃)/2=t₀-t₁ ∧
    (t₀-t₂)/2+(t₁-t₃)/2=t₁-t₂ := by
  constructor <;> linarith

theorem smallroot_phase_matrix_inverse (x y z : ℝ) :
    -(-2*x)/2=x ∧
    (-3*x+2*y-z)/2-(-2*x)+(-x+z)/2=y ∧
    -(-2*x)/2+(-x+z)=z := by
  constructor
  · ring
  constructor <;> ring

theorem smallroot_face_margin (e : ℝ) (he : |e| ≤ 24/1000) :
    2*|e| < 1/10 := by linarith

theorem winding_gap_contrast (w₀ w₃ w₆ : ℝ)
    (h₀ : w₀=1) (h₃ : w₃ ≤ 1/3) (h₆ : 0 ≤ w₆) :
    1/3 ≤ (w₀-w₃)-(w₃-w₆) := by linarith

theorem winding_six_differences (a b c d e f : ℝ)
    (h : 1/3 ≤ a+b+c+d+e+f) :
    1/18 ≤ a ∨ 1/18 ≤ b ∨ 1/18 ≤ c ∨
    1/18 ≤ d ∨ 1/18 ≤ e ∨ 1/18 ≤ f := by
  by_contra hn
  push_neg at hn
  rcases hn with ⟨ha,hb,hc,hd,he,hf⟩
  linarith

theorem winding_outer_contact_difference (r h d : ℝ) :
    (-d)^2+(r+h)^2-((-d-h)^2+(r+h-d)^2)=
      2*r*d-h^2-d^2 := by ring

theorem winding_fourth_contact_balance (r h d : ℝ) :
    (-h)^2+(r-d)^2 =
    (-d-h)^2+(r+h-d)^2+r^2-((-d)^2+(r+h)^2) := by ring

theorem winding_residual_gap (fa fb gt gz Wt Ws e : ℝ)
    (h : fb-fa+gt-gz=Ws-Wt+e) (hn : fb-fa+gt-gz ≤ 0) :
    Ws-Wt ≤ -e := by linarith

theorem winding_sharp_jump_height (FL FR GL GR x H Q : ℝ)
    (hsep : 0 < FR-GL) (hj : GR ≤ GL)
    (hx : 0 < x ∧ x < (FR-GL)/2)
    (hH : 2*H=FR-GR) (hQ : Q ≤ 0)
    (hneg : -2*Q ≤ GL-GR) :
    0 < x-Q ∧ x-H < 0 ∧ x-Q-H < 0 := by
  exact ⟨by linarith [hx.1],by linarith [hx.2],
    by linarith [hx.2]⟩

theorem winding_sharp_jump_obstruction (FL FR GL GR Q : ℝ)
    (h : 2*Q=FR-FL) (hn : -2*Q ≤ GL-GR) :
    FL-FR ≤ GL-GR := by linarith

theorem monotone_rotated_lipschitz (dx dy : ℝ)
    (hx : 0 ≤ dx) (hy : dy ≤ 0) :
    |dx+dy| ≤ dx-dy := by
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem monotone_completion_bounds (fL fR gL gR fa gc h : ℝ)
    (hf : fR ≤ fa ∧ fa ≤ fL) (hg : gR ≤ gc ∧ gc ≤ gL)
    (hgap : gL < fR) (hh : h=fa-gc) :
    0 < h ∧ fR-gL ≤ h ∧ h ≤ fL-gR := by
  exact ⟨by linarith [hf.1,hg.2],by linarith [hf.1,hg.2],
    by linarith [hf.2,hg.1]⟩

theorem action_square_form_identity (a b h k fa fb da db dk : ℝ)
    (hh : h=a-b) (hk : k=fb-fa) :
    fa*da-fb*db+(fb-h)*(db-dk)-(fa-h)*(da-dk)=
      h*(da-db)-k*dk := by
  rw [hk]
  ring

theorem action_tail_area (wL wR : ℝ)
    (hR : 0 < wR) (hgap : wR < wL) :
    0 < (wL^2-wR^2)/2 := by
  have hp := mul_pos (sub_pos.mpr hgap) (show 0 < wL+wR by linarith)
  nlinarith only [hp]

theorem action_contact_margin (wL wR M L : ℝ)
    (hL : 0 < L) (hA : (wL^2-wR^2)/2 ≤ M*L) :
    (wL^2-wR^2)/(2*L) ≤ M := by
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hL)).2
  nlinarith only [hA]

theorem action_critical_surface (Fx Fy Gx Gy l m : ℝ)
    (hx : Fx-l-Gx=0) (hy : Fy-l-Gy=0)
    (hm : Gy-Gx+m=0) :
    m=Fx-Fy := by linarith

theorem action_gradient_difference (Fx Fy Gx Gy l m : ℝ)
    (hm : m=Fx-Fy) :
    Gy-Gx+m=(Fx-l-Gx)-(Fy-l-Gy) := by linarith

theorem action_along_completion (HC HD dx dy dm : ℝ)
    (hC : HC=0) :
    HC*dx-HD*dy+(HC-HD)*dm= -HD*(dy+dm) := by
  rw [hC]
  ring

theorem action_tail_rotated (w l m : ℝ)
    (hl : l=w) (hm : m=w) :
    2*w*l-m*l-(l^2-m^2)/2=w^2 := by rw [hl,hm]; ring

theorem action_completion_monotone (dy dG : ℝ)
    (h : |dG| ≤ dy) : 0 ≤ dy-dG := by
  linarith [(abs_le.mp h).2]

theorem action_fiber_equality (dy dm dG : ℝ)
    (hdy : 0 < dy) (hm : |dm| ≤ dy) (hg : |dG| ≤ |dm|)
    (he : dG=dy) :
    |dm|=dy ∧ |dG|=dy := by
  rw [he,abs_of_pos hdy] at hg
  exact ⟨le_antisymm hm hg,by rw [he,abs_of_pos hdy]⟩

theorem action_vertical_fiber (x y Fx beta gamma : ℝ)
    (h : 2*Fx=beta+gamma) :
    y+(Fx-(y+beta))=(gamma-beta)/2 := by linarith

theorem action_horizontal_fiber (x y beta gamma : ℝ)
    (h : 2*x=beta-gamma) :
    (-y+beta)-x+y=(beta+gamma)/2 := by linarith

theorem action_anchor_order_contradiction (T Y H K : ℝ)
    (hT : 0 < T) (hY : Y ≤ 0)
    (hK : T+K ≤ 0) (hA : 0 ≤ Y+H) (hD : H < T) :
    T+K-H ≤ 0 ∧ Y+H+K < 0 := by
  constructor <;> linarith

theorem action_partner_order_contradiction (T Y H K : ℝ)
    (hT : 0 < T) (hY : Y ≤ 0)
    (hD : T-H ≤ 0) (hg : 0 ≤ Y+K) (hf : Y+H ≤ 0) :
    0 < T+K-H ∧ 0 < Y+H+K := by
  constructor <;> linarith

theorem action_order_counterexample :
    (1:ℝ)-0 > 0 ∧ (2-5:ℝ) < 2-4 ∧
    (2-0)^2+(4-0)^2=(-2-2)^2+(6-4)^2 ∧
    (2-1)^2+(5-0)^2=(-3-2)^2+(6-5)^2 := by norm_num

end SquarePeg
