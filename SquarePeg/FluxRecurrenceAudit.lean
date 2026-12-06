import SquarePeg.CompactCompletionDegree

namespace SquarePeg

/-! Scalar certificates for the post-168 winding, transfer, crossing and flux
arguments. They do not formalize topological degree, area, compactness,
or the general square peg conjecture. -/

theorem fluxAudit_rotation_pair (px py bx by_ : ℝ) :
    bx-py = -(py-bx) ∧ by_+px = px+by_ := by constructor <;> ring

theorem fluxAudit_dilation_composition (x y : ℝ) :
    (x+y)-(y-x)=2*x ∧ (x+y)+(y-x)=2*y := by constructor <;> ring

theorem fluxAudit_two_scale_count (a b : ℕ)
    (ha : a ≤ 3) (hb : b ≤ 3) (h : a = 3 → b ≤ 2) :
    a+b ≤ 5 := by
  by_cases he : a = 3
  · have hb' := h he
    omega
  · omega

theorem fluxAudit_density_bound (p q : ℝ) (h : 4*p+4*q ≤ 5) :
    p+q ≤ 5/4 := by linarith

theorem fluxAudit_annular_margin (R e : ℝ)
    (hR : 0 < R) (he : 0 ≤ e) (hm : e < R/10) :
    0 < R-e ∧ 3*(2*R+e) < 7*(R-e) := by
  constructor <;> linarith

theorem fluxAudit_radial_packing (n R e : ℝ) (he : 0 < e)
    (h : 2*n*e ≤ 3*R/4) :
    n ≤ 3*R/(8*e) := by
  apply (le_div_iff₀ (by positivity : 0 < 8*e)).2
  nlinarith only [h]

theorem fluxAudit_block_inward (u v : ℝ) (h : u/2 ≤ v) (hu : 0 ≤ u) :
    u/2 ≤ 2*v := by linarith

theorem fluxAudit_block_outward (u v : ℝ) (h : u ≤ v) :
    2*u ≤ 2*v := by linarith

theorem fluxAudit_weighted_block (A M V e : ℝ)
    (hM : 0 ≤ M) (he : e ≤ 2*V)
    (h : 2*A ≤ M*(e+V)) :
    A ≤ 3*M*V/2 := by
  have hh := mul_le_mul_of_nonneg_left he hM
  nlinarith only [hh,h]

theorem fluxAudit_monotone_four_transfer :
    (1.02 : ℝ)/(0.999^4) < 1.03 ∧
    (1.02 : ℝ)/(0.999^4) < 1.02^2 ∧
    (1.998 : ℝ)^4 > 2 := by norm_num

theorem fluxAudit_rebound_two_transfer :
    (1.17 : ℝ)*(1.03^2/0.92) < 1.35 ∧
    (1.17 : ℝ)*(1.03^2/0.92)^2 < 1.17^3 ∧
    (1.84/1.03 : ℝ)^2 > 3 := by norm_num

theorem fluxAudit_rebound_reconstruction_margin :
    (0.3905 : ℝ)^2 < 4*(0.08/1.03)*0.6095 := by norm_num

theorem fluxAudit_rebound_radial_signs (p q m1 m2 L : ℝ)
    (hL : 0 < L) (hp : p ≤ 0.08*L) (hq : q ≤ 1.84*L)
    (h1 : L ≤ m1) (h2 : L ≤ m2) :
    p+q-m1-m2 < 0 := by linarith

theorem fluxAudit_reconstruction_norm_sum (p qx qy : ℝ) :
    ((p+qx-qy)/2)^2+((qy+qx-p)/2)^2+
    ((p+qx+qy)/2)^2+((qy-qx+p)/2)^2 =
    p^2+qx^2+qy^2 := by ring

theorem fluxAudit_reconstruction_norm_diff (p qx qy : ℝ) :
    ((p+qx-qy)/2)^2+((qy+qx-p)/2)^2-
    (((p+qx+qy)/2)^2+((qy-qx+p)/2)^2) = -2*p*qy := by ring

theorem fluxAudit_radial_circular_det :
    -((3:ℝ)*(1*0-(-1)*4)-3*(1*0-(-1)*2)+1*(1*4-1*2)) = -8 := by norm_num

theorem fluxAudit_two_radial_square (t d xi eta : ℝ) :
    ((d*(t+1)-d*t)^2+(eta-xi)^2 =
      (xi-eta)^2+d^2) ∧
    (d*(t+1)-d*t)*(xi-eta)+(eta-xi)*d = 0 := by
  constructor <;> ring

theorem fluxAudit_three_strand_square (p a b : ℝ) :
    (b-a)^2+(b-p)^2 = (p-b)^2+(b-a)^2 ∧
    (b-a)*(p-b)+(b-p)*(b-a)=0 := by constructor <;> ring

theorem fluxAudit_return_corridor_faces (p a b w : ℝ)
    (ha : |a| ≤ 2*w) (hb : |b| ≤ 2*w) :
    (p ≤ -6*w → p+a-b ≤ -2*w) ∧
    (6*w ≤ p → 2*w ≤ p+a-b) := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  constructor <;> intro h <;> linarith only [ha'.1,ha'.2,hb'.1,hb'.2,h]

theorem fluxAudit_two_strand_identity (a b d v : ℝ) :
    (d+b-v) = (d+b)+(a-v)-a := by ring

theorem fluxAudit_three_contact_collar (a b v w : ℝ)
    (ha : |a| ≤ w) (hb : |b| ≤ w) (hv : |v| ≤ 2*w) :
    |b-a+v| ≤ 4*w := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hv' := abs_le.mp hv
  apply abs_le.mpr
  constructor <;> linarith

theorem fluxAudit_graph_transport (H h k : ℝ) (hk : 0 ≤ k)
    (hsmall : k < 1) (hlo : (1-k^2)*h ≤ H)
    (hhi : H ≤ (1+k^2)*h) :
    H/(1+k^2) ≤ h ∧ h ≤ H/(1-k^2) := by
  have hp : 0 < 1+k^2 := by positivity
  have hm : 0 < 1-k^2 := by
    have hh := mul_pos (sub_pos.mpr hsmall) (show 0 < 1+k by linarith)
    nlinarith only [hh]
  constructor
  · apply (div_le_iff₀ hp).2
    nlinarith only [hhi]
  · apply (le_div_iff₀ hm).2
    nlinarith only [hlo]

theorem fluxAudit_upper_graph_constant :
    (1:ℝ)-1/4-(1/4)*(1+(1/4)^2)/(1-2*(1/4)-(1/4)^2) = 1/7 := by norm_num

theorem fluxAudit_flux_balance (inflow outflow oldArea newArea : ℝ)
    (h : newArea = oldArea+inflow-outflow) :
    newArea-oldArea = inflow-outflow := by linarith

theorem fluxAudit_affine_gap_drift (m n h x b c : ℝ) :
    (n*(x+h)+c)-(n*x+c+m*h) = (n-m)*h := by ring

theorem fluxAudit_flux_lower_integrand (H k s : ℝ) :
    H-2*k*s-(1+k^2)*s = H-(1+k)^2*s := by ring

theorem fluxAudit_flux_upper_integrand (H k s : ℝ) :
    H+2*k*s-(1-k^2)*s = H-(1-2*k-k^2)*s := by ring

theorem fluxAudit_triangle_integral (H c : ℝ) (hc : c ≠ 0) :
    H*(H/c)-c*(H/c)^2/2 = H^2/(2*c) := by
  field_simp
  <;> ring

theorem fluxAudit_flux_gap_comparison (H1 H2 lo hi F1 F2 : ℝ)
    (hl : lo ≤ F1) (hh : F2 ≤ hi) (h : hi < lo) :
    F2 < F1 := by linarith

theorem fluxAudit_flux_factor_quarter :
    ((1+(1/4:ℝ))^2)/(1-2*(1/4)-(1/4)^2) = 25/7 := by norm_num

end SquarePeg
