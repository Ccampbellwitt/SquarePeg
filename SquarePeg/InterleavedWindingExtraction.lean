import SquarePeg.ConformalAngularEnergy

namespace SquarePeg

/-! Scalar support for post-166 radial, recurrence, narrow-neck and
integer-sheet crosscut estimates. No topological or analytic theorem is
formalized by these scalar declarations. -/

theorem opposite_vertex_squared_balance (px py qx qy : ℝ) :
    ((px+qx-qy+py)/2)^2 + ((py+qy+qx-px)/2)^2 =
      (px^2+py^2+qx^2+qy^2)/2 + (py*qx-px*qy) := by ring

theorem opposite_vertex_squared_difference (px py qx qy : ℝ) :
    ((px+qx-qy+py)/2)^2 + ((py+qy+qx-px)/2)^2 -
      (((px+qx+qy-py)/2)^2 + ((py+qy-qx+px)/2)^2) =
      2*(py*qx-px*qy) := by ring

theorem radial_fourth_balance (x y r : ℝ) :
    ((x+r)^2+y^2)+((x-r)^2+y^2) =
      (x^2+(y+r)^2)+(x^2+(y-r)^2) := by ring

theorem radial_reconstruction_discriminant (s0 s1 s2 : ℝ) :
    ((s0+s2)/2)^2 -
      4*((s0-s2)^2+(2*s1-s0-s2)^2)/16 =
      s0*s2-(2*s1-s0-s2)^2/4 := by ring

theorem radial_balance_contact (s0 s1 s2 s3 f1 f2 f3 : ℝ)
    (h : s3 = s0+s2-s1) (h1 : s1 = f1) (h2 : s2 = f2)
    (h3 : s0+f2-f1-f3 = 0) :
    s3 = f3 := by linarith

theorem spiral_transfer_positive (inner outer high m1 m2 : ℝ)
    (hi : 0 < inner) (ho : 2*high ≤ outer)
    (h1 : m1 ≤ high) (h2 : m2 ≤ high) :
    0 < inner+outer-m1-m2 := by linarith

theorem spiral_transfer_negative (inner outer low m1 m2 eps : ℝ)
    (he : 0 < eps) (hi : inner ≤ eps)
    (ho : outer ≤ 2*low-2*eps)
    (h1 : low ≤ m1) (h2 : low ≤ m2) :
    inner+outer-m1-m2 < 0 := by linarith

theorem spiral_offset_margin (b1 b2 b3 beta : ℝ)
    (h : 3*beta < b2-b1-b3) :
    (b1+beta)+(b3+beta) < b2-beta := by linarith

theorem spiral_decay_factor (a gap : ℝ)
    (ha : 0 < a) (hg : 0 < gap) :
    0 < a/(a+gap) ∧ a/(a+gap) < 1 := by
  have hsum : 0 < a+gap := by linarith
  constructor
  · exact div_pos ha hsum
  · apply (div_lt_iff₀ hsum).2
    linarith

theorem spiral_normalized_mean_gap (a b : ℝ) (ha : 0 < a) (hb : b ≤ a) :
    |(a-b)/a| = 1-b/a := by
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hb) (le_of_lt ha)),sub_div]
  rw [div_self (ne_of_gt ha)]

theorem centered_radial_normal_det (r u v : ℝ) :
    r*r-(-u)*v = r^2+u*v := by ring

theorem centered_radial_similarity_det (r u v : ℝ) :
    r*(-v)-(-u)*r = r*(u-v) := by ring

theorem narrow_neck_horizontal_bound (u v gap k : ℝ)
    (hk : 0 ≤ k) (hu : |u| ≤ gap+k*|v|) (hv : |v| ≤ k*|u|) :
    (1-k^2)*|u| ≤ gap := by
  have hm := mul_le_mul_of_nonneg_left hv hk
  nlinarith only [hu,hm]

theorem narrow_neck_cap_exclusion (s gap width factor c : ℝ)
    (h1 : c*width ≤ s) (h2 : s ≤ factor*gap)
    (h3 : factor*gap < c*width) : False := by linarith

theorem narrow_neck_gap_contradiction (s e width coeff : ℝ)
    (hs : 0.018*width ≤ s) (he : s ≤ coeff*e)
    (h : coeff*e < 0.018*width) : False := by linarith

theorem area_burst_pair (x y z avg c eps : ℝ)
    (he : 0 ≤ eps) (hc : 0 < c) (hh : eps ≤ c/6)
    (hx : |x-avg| ≤ eps) (hz : |z-avg| ≤ eps)
    (hy : c/2 ≤ y-avg) :
    c/3 ≤ y-x ∧ c/3 ≤ y-z := by
  have hx' := (abs_le.mp hx).2
  have hz' := (abs_le.mp hz).2
  constructor <;> linarith

theorem winding_opposite_burst (a b total error : ℝ)
    (h : total = a+b) (ht : |total| ≤ error) (ha : 2*error < a) :
    b < -a/2 := by
  have hh := (abs_le.mp ht).2
  linarith

theorem winding_sheet_unit_jump (j k : ℤ)
    (h : -1 ≤ k-j ∧ k-j ≤ 1) :
    k = j-1 ∨ k = j ∨ k = j+1 := by omega

theorem winding_sheet_nonzero_jump (j k : ℤ)
    (h : |k-j| ≤ 1) (hne : k ≠ j) :
    |k-j| = 1 := by
  have hp : 0 < |k-j| := abs_pos.mpr (sub_ne_zero.mpr hne)
  omega

theorem winding_sheet_span (a b changeCount : ℝ)
    (h : |b-a| ≤ changeCount) (hn : 0 ≤ a) :
    b-a ≤ changeCount := le_trans (le_abs_self _) h

theorem winding_sheet_cubic_width (radius mass turns width circleConst : ℝ)
    (hr : 0 < radius) (hm : 0 < mass) (hp : 0 < circleConst)
    (ht : mass ≤ 2*circleConst*radius^2*turns)
    (hsmall : 4*circleConst*radius^2 ≤ mass)
    (hw : width*(turns-1) ≤ 2*radius) :
    width ≤ 8*circleConst*radius^3/mass := by
  have ht' : mass/2 ≤ 2*circleConst*radius^2*(turns-1) := by nlinarith only [ht,hsmall]
  have hfac : 0 < 2*circleConst*radius^2 := by positivity
  have hn : 0 < turns-1 := by
    by_contra hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfac) (le_of_not_gt hn)
    linarith
  by_cases hwidth : 0 ≤ width
  · have h1 := mul_le_mul_of_nonneg_left ht' hwidth
    have h2 := mul_le_mul_of_nonneg_left hw (le_of_lt hfac)
    apply (le_div_iff₀ hm).2
    nlinarith only [h1,h2]
  · have hpos : 0 ≤ 8*circleConst*radius^3/mass := by positivity
    exact le_trans (le_of_not_ge hwidth) hpos

theorem winding_short_gap_clearance (gap clearance : ℝ)
    (h : clearance ≤ gap/2) (hsmall : gap < 2*clearance) :
    False := by linarith

theorem winding_unit_jump_radial_escape (radius inner outer : ℝ)
    (hr : 0 < radius) (h : ¬ (radius/2 ≤ inner ∧ outer ≤ 2*radius)) :
    inner < radius/2 ∨ 2*radius < outer := by
  by_contra hn
  push_neg at hn
  exact h ⟨hn.1,hn.2⟩

theorem winding_pocket_area_lower (d area circleConst : ℝ)
    (h : circleConst*d^2 ≤ area) (hd : 0 < d)
    (hp : 0 < circleConst) :
    0 < area := lt_of_lt_of_le (mul_pos hp (pow_pos hd 2)) h

theorem winding_paired_radial_return (r lo hi endRadius : ℝ)
    (hlo : lo < r) (hhi : r < hi)
    (he : lo < endRadius ∧ endRadius < hi) :
    lo < r ∧ r < hi ∧ lo < endRadius ∧ endRadius < hi :=
  ⟨hlo,hhi,he.1,he.2⟩

theorem winding_escape_or_clearance (gap clearance : ℝ) (confined : Prop)
    (h : confined → clearance ≤ gap/2) (hs : gap < 2*clearance) :
    ¬ confined := by
  intro hc
  exact winding_short_gap_clearance gap clearance (h hc) hs


theorem winding_strip_opposite_increments (a b sigma : ℤ) :
    (b-a)+((a+sigma)-(b+sigma))=0 := by ring

theorem winding_strip_nonzero_increment (a b : ℤ) (h : a ≠ b) :
    1 ≤ |b-a| := by
  have hp : 0 < |b-a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))
  omega

theorem winding_strip_area_difference (outerArea innerArea stripArea : ℝ)
    (h : stripArea = outerArea-innerArea) (hi : 0 ≤ innerArea) :
    stripArea ≤ outerArea := by linarith

theorem winding_strip_area_budget (n : ℕ) (areas : Fin n → ℝ)
    (budget cost : ℝ) (h : ∀ j, cost ≤ areas j)
    (ht : ∑ j, areas j ≤ budget) :
    (n:ℝ)*cost ≤ budget :=
  annular_disjoint_energy_budget n areas cost budget h ht

end SquarePeg
