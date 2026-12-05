import SquarePeg.AngularProfileRigidity

namespace SquarePeg

/-! Exact scalar support for the concentration and small-square arguments.
The analytic limit, phase-box degree, and implicit-function arguments
are paper-level, not formalized by these declarations. -/

theorem concentration_derivative_residual (A B C x h u v : ℝ)
    (hA : A ≠ 0) (hC : C ≠ 0) :
    B*((x+u)/A+(x+v)/C-h)-x =
      (B/A+B/C-1)*x-B*h+B*(u/A+v/C) := by
  ring

theorem concentration_reciprocal_balance (A B C D : ℝ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (h : (B/A+B/C-1)*D=B) :
    1/D=1/A+1/C-1/B := by
  have h' : B/A+B/C-1 = B/D := (eq_div_iff hD).2 h
  have h'' : B*(1/A+1/C-1/B-1/D)=0 := by
    calc
      B*(1/A+1/C-1/B-1/D) = B/A+B/C-1-B/D := by
        field_simp [hA,hB,hC,hD]
        <;> ring
      _ = 0 := by linarith
  have hz := (mul_eq_zero.mp h'').resolve_left hB
  linarith

theorem concentration_reflection_endpoints
    (a b c d x y z : ℝ)
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b)
    (hz : c ≤ z ∧ z ≤ d) :
    2*a-d ≤ x+y-z ∧ x+y-z ≤ 2*b-c := by
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

theorem concentration_reflection_width (a b c d : ℝ) :
    (2*b-c)-(2*a-d)=2*(b-a)+(d-c) := by ring

theorem concentration_reflection_center (a b t : ℝ) :
    2*(b+t*(a-b))-b=b+2*t*(a-b) := by ring

theorem concentration_discriminant (x y z : ℝ) :
    ((x+y)/2)^2-((x-y)/2)^2-(z-(x+y)/2)^2 =
      (x+y)*z-z^2-((x-y)/2)^2 := by ring

theorem concentration_reflection_discriminant (a b : ℝ) :
    a^2-(b-a)^2=b*(2*a-b) := by ring

theorem concentration_discriminant_margin (D k t h : ℝ)
    (ht : 0 < t) (hk : 0 < k)
    (hD : k*t-h^2*t^2 ≤ D) (hsmall : h^2*t ≤ k/2) :
    0 < D := by
  have hm := mul_le_mul_of_nonneg_right hsmall (le_of_lt ht)
  nlinarith [mul_pos hk ht]

theorem concentration_loss_budget (X Y Z b e : ℝ)
    (hx : b ≤ X) (hy : b ≤ Y) (h : min X Y-e ≤ Z) :
    b-e ≤ Z := by
  have hm : b ≤ min X Y := le_min hx hy
  linarith

theorem concentration_jump_reflected_radius (a d e x y : ℝ)
    (hd : 0 < d) (he : 0 ≤ e) (hsmall : 10*e < d)
    (hx : a-e ≤ x ∧ x ≤ a+e)
    (hy : a-e ≤ y ∧ y ≤ a+e) :
    a+e < x+y-(a-d) ∧ x+y-(a-d) < a+2*d := by
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem concentration_jump_box_radius (a d e x y z : ℝ)
    (hsmall : 10*e < d) (he : 0 ≤ e)
    (hx : a-e ≤ x ∧ x ≤ a+e)
    (hy : a-e ≤ y ∧ y ≤ a+e)
    (hz : a-d ≤ z ∧ z ≤ a+e) :
    a-d < x+y-z ∧ x+y-z < a+2*d := by
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

theorem concentration_jump_first_faces (l r y : ℝ)
    (hl : l ≤ 5/100) (hr : 95/100 ≤ r)
    (hy : -(5/100) ≤ y ∧ y ≤ 45/100) :
    l-y-20/100 ≤ -(10/100) ∧ 30/100 ≤ r-y-20/100 ∧
    l-y-40/100 ≤ -(30/100) ∧ 10/100 ≤ r-y-40/100 := by
  exact ⟨by linarith [hy.1],by linarith [hy.2],
    by linarith [hy.1],by linarith [hy.2]⟩

theorem concentration_jump_last_faces (l r : ℝ)
    (hl : 95/100 ≤ l) (hr : r ≤ 105/100) :
    30/100 ≤ l-65/100 ∧ r-45/100-65/100 ≤ -(5/100) := by
  constructor <;> linarith

theorem concentration_jump_margin (A p e : ℝ)
    (hA : 100 < A) (hp : p ≤ 4) (he : e ≤ 3/10) :
    p+e < A/20 := by linarith

theorem concentration_geometric_separation (a b c d : ℝ)
    (ha : 0 ≤ a) (hab : 3*a < b) (hbc : 3*b < c) (hcd : 3*c < d) :
    a+b+c < d := by linarith

theorem concentration_balance_abs (a b c d : ℝ)
    (h : a+c=b+d) :
    |d| ≤ |a|+|b|+|c| := by
  have hd : d=a-b+c := by linarith
  rw [hd]
  calc
    |a-b+c| ≤ |a-b|+|c| := abs_add_le _ _
    _ ≤ |a|+|b|+|c| := by
      have hh : |a-b| ≤ |a|+|b| := by
        simpa [sub_eq_add_neg,abs_neg] using (abs_add_le a (-b))
      linarith

theorem concentration_small_root_identity (S D Q r : ℝ)
    (hD : D^2=S^2-Q) (hr : 2*r=S-D) :
    2*r*(S+D)=Q := by
  calc
    2*r*(S+D)=(S-D)*(S+D) := by rw [hr]
    _ = Q := by nlinarith

theorem concentration_small_root_bound (a d S D U V r : ℝ)
    (ha : 0 < a) (hd : 0 ≤ d) (hda : 10*d ≤ a)
    (hS : a-d ≤ S) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hU : |U| ≤ d) (hV : |V| ≤ 2*d)
    (he : 2*r*(S+D)=U^2+V^2) :
    a*r ≤ 4*d^2 := by
  have hu := abs_le.mp hU
  have hv := abs_le.mp hV
  have hU2 : U^2 ≤ d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) ((by linarith : 0 ≤ d+U))]
  have hV2 : V^2 ≤ 4*d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (by linarith : 0 ≤ 2*d+V)]
  have hmul := mul_le_mul_of_nonneg_left (show 9*a/10 ≤ S+D by linarith) hr
  nlinarith

theorem offcenter_square_balance (x y u v : ℝ) :
    x^2+y^2+(x+u-v)^2+(y+v+u)^2 =
      (x+u)^2+(y+v)^2+(x-v)^2+(y+u)^2 := by ring

theorem offcenter_square_perpendicular (u v : ℝ) :
    u*(-v)+v*u=0 := by ring

theorem offcenter_square_side_length (u v : ℝ) :
    (-v)^2+u^2=u^2+v^2 := by ring

theorem offcenter_implicit_jacobian :
    (1:ℝ)*(-2)-0*0 ≠ 0 := by norm_num

theorem offcenter_first_order_gap (K e : ℝ)
    (hK : 1 < K) (he : 0 < e) :
    0 < (K-1)*e/2 := by
  exact div_pos (mul_pos (sub_pos.mpr hK) he) (by norm_num)

theorem offcenter_log_tip_coefficient (K k : ℝ)
    (hK : 1 < K) (hk : 0 < k) :
    -(K-1)^2/(2*k) < 0 := by
  have hp : 0 < (K-1)^2 := pow_pos (sub_pos.mpr hK) 2
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hp) (by positivity)

theorem offcenter_slope_tip_coefficient (f g fp gp : ℝ)
    (hfg : g < f) (hs : fp < gp) :
    (f-g)*(fp-gp)/2 < 0 := by
  have hp := mul_neg_of_pos_of_neg (sub_pos.mpr hfg) (sub_neg.mpr hs)
  linarith

theorem offcenter_tip_inside (e c R : ℝ)
    (he : 0 < e) (hc : 0 < c)
    (hR : |R| ≤ c*e^2/2) (hs : c*e < 1) :
    1-e < 1+e-c*e^2+R ∧ 1+e-c*e^2+R < 1+e := by
  have hb := abs_le.mp hR
  have hm := mul_lt_mul_of_pos_right hs he
  have hp : 0 < c*e^2 := by positivity
  constructor <;> nlinarith [hb.1,hb.2]

end SquarePeg
