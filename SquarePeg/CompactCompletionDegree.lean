import SquarePeg.InterleavedWindingExtraction

namespace SquarePeg

/-! Algebraic support for compact-arc completion degree, endpoint escape
and common-anchor comparison. This file does not formalize Brouwer degree,
Jordan separation, area formulas, or the Square Peg conjecture. -/

theorem compact_completion_equal_jacobians (ux uy vx vy : ℝ) :
    (ux+uy)*vx-(uy-ux)*(-vy) =
      uy*(vx+vy)-(-ux)*(vx-vy) := by ring

theorem completion_jacobian_dot_det (ux uy vx vy : ℝ) :
    (ux+uy)*vx-(uy-ux)*(-vy) =
      ux*vx+uy*vy-(ux*vy-uy*vx) := by ring

theorem completion_graph_jacobian (u v : ℝ) :
    (1+u)*1-(-v)*(u-1) = u*(1+v)+(1-v) := by ring

theorem completion_graph_jacobian_positive (u v k : ℝ)
    (hk : 0 ≤ k) (hsmall : 2*k+k^2 < 1)
    (hu : |u| ≤ k) (hv : |v| ≤ k) :
    0 < 1+u-v+u*v := by
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  by_cases huv : 0 ≤ u*v
  · linarith only [hsmall,hu'.1,hv'.2,hk,huv,sq_nonneg k]
  · by_cases hun : 0 ≤ u
    · have hvn : v ≤ 0 := by
        by_contra h
        exact huv (mul_nonneg hun (le_of_lt (lt_of_not_ge h)))
      have hprod : u*(-v) ≤ k*k :=
        mul_le_mul hu'.2 (by linarith only [hv'.1]) (neg_nonneg.mpr hvn) hk
      nlinarith only [hprod,hsmall,hu'.1,hv'.2]
    · have hun' : u ≤ 0 := le_of_not_ge hun
      have hvn : 0 ≤ v := by
        by_contra h
        exact huv (mul_nonneg_of_nonpos_of_nonpos hun' (le_of_not_ge h))
      have hprod : (-u)*v ≤ k*k :=
        mul_le_mul (by linarith only [hu'.1]) hv'.2 hvn hk
      nlinarith only [hprod,hsmall,hu'.1,hv'.2]

theorem completion_graph_horizontal_drift (a b d : ℝ) :
    (b-d)-(a-d) = b-a := by ring

theorem completion_shear_error_squared (ay by_ w : ℝ)
    (hw : 0 ≤ w) (ha : |ay| ≤ w) (hb : |by_| ≤ w) :
    ay^2+(by_-ay)^2 ≤ 5*w^2 := by
  have hdiff : |by_-ay| ≤ 2*w := by
    have h1 := abs_sub_le by_ 0 ay
    simp only [sub_zero, zero_sub, abs_neg] at h1
    linarith
  have h1 : |ay|^2 ≤ w^2 := by
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h2 : |by_-ay|^2 ≤ (2*w)^2 := by
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  simp only [sq_abs] at h1 h2
  nlinarith only [h1,h2]

theorem completion_cone_collapse (x k : ℝ) (hx : 0 ≤ x)
    (hk : 2*k+k^2 < 1) (h : x ≤ (2*k+k^2)*x) :
    x = 0 := by
  by_contra hn
  have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hn)
  have hh := mul_lt_mul_of_pos_right hk hp
  linarith

theorem completion_cone_quantitative (x p q k : ℝ)
    (hk : 2*k+k^2 < 1)
    (h : x ≤ p+k*q+(2*k+k^2)*x) :
    x ≤ (p+k*q)/(1-2*k-k^2) := by
  have hd : 0 < 1-2*k-k^2 := by linarith
  apply (le_div_iff₀ hd).2
  nlinarith only [h]

theorem completion_cone_left_cap (ax ay by_ : ℝ)
    (ha : ax ≤ 0) (hay : ay = 0) (hb : 0 ≤ by_) :
    ax+ay-by_ ≤ 0 := by linarith

theorem completion_cone_right_cap (bx ay L : ℝ)
    (hb : L ≤ bx) (ha : 0 ≤ ay) :
    L ≤ bx+2*ay := by linarith

theorem completion_endpoint_outward_squared (x y : ℝ) :
    (x-y)^2+(x+y)^2 = 2*(x^2+y^2) := by ring

theorem completion_endpoint_inward_squared (x y : ℝ) :
    (x+y)^2+(y-x)^2 = 2*((-y)^2+x^2) := by ring

theorem completion_anchor_rotation_error (dx dy : ℝ) :
    (dx+dy)^2+(dy-dx)^2 = 2*(dx^2+dy^2) := by ring

theorem completion_anchor_negative_rotation_error (dx dy : ℝ) :
    (dx-dy)^2+(dy+dx)^2 = 2*(dx^2+dy^2) := by ring

theorem completion_anchor_dilation_error (dx dy : ℝ) :
    (-dy)^2+dx^2 = dx^2+dy^2 := by ring

theorem completion_triangle_phi_boundary (l r s t : ℤ) :
    l-r-s+t = (l-r)-s+t := by ring

theorem completion_degree_integral_balance (area chord sigma : ℝ) :
    sigma*area-sigma*area-sigma*(2*area)+chord =
      sigma*area-sigma*(2*area)-sigma*area+chord := by ring

theorem completion_degree_integral_value (area chord sigma : ℝ) :
    sigma*area-sigma*area-sigma*(2*area)+chord =
      -2*sigma*area+chord := by ring

theorem completion_frozen_degree_monotone (r1 r2 s1 s2 : ℤ)
    (hr : r2 ≤ r1) (hs : s2 ≤ s1) :
    r2+s2 ≤ r1+s1 := by omega

theorem completion_frozen_degree_two_bound (r s : ℤ)
    (hr : 0 ≤ r ∧ r ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) :
    0 ≤ r+s ∧ r+s ≤ 2 := by omega

theorem completion_frozen_degree_shell_bound (r1 r2 s1 s2 : ℤ)
    (hr : 0 ≤ r2 ∧ r2 ≤ r1 ∧ r1 ≤ 1)
    (hs : 0 ≤ s2 ∧ s2 ≤ s1 ∧ s1 ≤ 1) :
    0 ≤ (r1+s1)-(r2+s2) ∧ (r1+s1)-(r2+s2) ≤ 2 := by omega

theorem completion_degree_cancellation (inside outside : ℤ)
    (h : inside+outside = 0) (hi : inside ≠ 0) :
    outside = -inside ∧ outside ≠ 0 := by omega

theorem completion_area_tube_budget (m len clearance budget : ℝ)
    (hm : 0 < m) (hl : 0 < len)
    (h : 2*m*len*clearance ≤ budget) :
    clearance ≤ budget/(2*m*len) := by
  have hp : 0 < 2*m*len := by positivity
  apply (le_div_iff₀ hp).2
  nlinarith only [h]

theorem completion_transfer_sum_signs (a b L eta eps p m1 m2 : ℝ)
    (he : 0 < eps) (hp : a ≤ p ∧ p ≤ b)
    (h1 : L ≤ m1 ∧ m1 ≤ (1+eta)*L)
    (h2 : L ≤ m2 ∧ m2 ≤ (1+eta)*L) :
    p+(2*L-b-eps)-m1-m2 < 0 ∧
    0 < p+(2*(1+eta)*L-a+eps)-m1-m2 := by
  constructor <;> linarith only [he,hp.1,hp.2,h1.1,h1.2,h2.1,h2.2]

theorem completion_two_ray_square_side (b t : ℝ) :
    (b*t)^2+(b^2*t)^2 = (b^2*t)^2+(-b*t)^2 := by ring

theorem completion_two_ray_perpendicular (b t : ℝ) :
    (b*t)*(b^2*t)+(b^2*t)*(-b*t) = 0 := by ring

theorem completion_two_ray_fourth_angle (b t : ℝ) :
    (1+b+b^2)*(b^2*t) = b^2*((1+b+b^2)*t) := by ring

theorem completion_two_ray_contact_inverse (a b p0 p1 p2 : ℝ)
    (h : b = (1+a)*p0+p1-p2) :
    b-p1+p2 = (1+a)*p0 := by linarith


theorem completion_opposite_dilation_preimages (x y : ℝ) :
    ((x-y)/2)+((x+y)/2)=x ∧
    ((x+y)/2)+((y-x)/2)=y := by
  constructor <;> ring

theorem completion_opposite_dilation_orthogonal (x y : ℝ) :
    ((x-y)/2)*((x+y)/2)+((x+y)/2)*((y-x)/2)=0 := by ring

theorem completion_opposite_dilation_equal_sides (x y : ℝ) :
    ((x-y)/2)^2+((x+y)/2)^2 =
      ((x+y)/2)^2+((y-x)/2)^2 := by ring

theorem completion_opposite_dilation_side_squared (x y : ℝ) :
    ((x-y)/2)^2+((x+y)/2)^2=(x^2+y^2)/2 := by ring

theorem completion_dilation_inverse_error (x y : ℝ) :
    ((x-y)/2)^2+((x+y)/2)^2=(x^2+y^2)/2 := by ring

theorem completion_escape_clearance_exclusion (clearance error factor : ℝ)
    (h : clearance ≤ error*factor) (hs : error*factor < clearance) :
    False := by linarith

end SquarePeg
