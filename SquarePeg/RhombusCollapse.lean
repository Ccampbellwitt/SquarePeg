import SquarePeg.FilteredBarcode

namespace SquarePeg

/-! Supporting real-algebra lemmas for the direct rhombus strategy and
radial concentration estimates. Topological degree, relative characteristic
classes, conformal estimates and the Sobolev argument remain paper-level. -/

theorem rhombus_imbalance_swap (r s : ℝ) :
    (s^2-r^2) = -(r^2-s^2) := by ring

theorem rhombus_imbalance_factor (r s : ℝ) :
    r^2-s^2 = (r-s)*(r+s) := by ring

theorem rhombus_imbalance_zero (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r^2-s^2=0) :
    r=s := by
  rcases le_total r s with hle | hle
  · by_contra hn
    have hp : 0 < s-r := sub_pos.mpr (lt_of_le_of_ne hle hn)
    have hq : 0 < s+r := by linarith
    have hm := mul_pos hp hq
    nlinarith
  · by_contra hn
    have hp : 0 < r-s := by
      have hh : s ≠ r := Ne.symm hn
      exact sub_pos.mpr (lt_of_le_of_ne hle hh)
    have hq : 0 < r+s := by linarith
    have hm := mul_pos hp hq
    nlinarith

theorem rhombus_planar_imbalance (a b : ℝ) :
    ((1+a)^2+b^2)-((1-a)^2+b^2)=4*a := by ring

theorem rhombus_side_diagonal (r s l : ℝ)
    (h : r^2+s^2=l^2) : 2*l^2 ≤ max (4*r^2) (4*s^2) := by
  have h₁ := le_max_left (4*r^2) (4*s^2)
  have h₂ := le_max_right (4*r^2) (4*s^2)
  linarith

theorem rhombus_projection_contradiction (x₁ x₂ x₃ x₄ : ℝ)
    (h₁ : x₁ < x₂) (h₂ : x₃ < x₄)
    (hmid : x₁+x₃=x₂+x₄) : False := by linarith

theorem rhombus_inverse_modulus (r s w err : ℝ)
    (h : s ≤ r+w+2*err) (hs : 0 < s) :
    s-r-2*err ≤ w := by linarith

theorem rhombus_chain_crossing (x y eps : ℝ)
    (hx : 0 ≤ x) (hy : y ≤ 0) (h : |y-x| ≤ eps) :
    x ≤ eps ∧ -y ≤ eps := by
  have h' := (abs_le.mp h).1
  constructor <;> linarith

theorem rhombus_square_approx (imbalance err eps : ℝ)
    (hi : imbalance ≤ eps) (he : err ≤ eps) :
    imbalance+err ≤ 2*eps := by linarith

theorem rhombus_annulus_difference (R q₁ q₂ : ℝ)
    (h₁ : q₁ ≤ (9*R/8)^2) (h₂ : (7*R/8)^2 ≤ q₂) :
    q₁-q₂ ≤ R^2/2 := by nlinarith only [h₁,h₂]

theorem rhombus_center_projection (R r c : ℝ)
    (hR : 0 < R) (hr : R/2 ≤ r) (hc : 0 ≤ c)
    (h : 4*r*c ≤ R^2/2) : c ≤ R/4 := by
  have hm := mul_le_mul_of_nonneg_right hr hc
  by_contra hn
  have hp : 0 < c-R/4 := sub_pos.mpr (lt_of_not_ge hn)
  have hprod := mul_pos hR hp
  nlinarith only [hm,h,hprod]

theorem rhombus_unique_large_gap (a b c d : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : a+b+c+d=1)
    (ha : 1/2 < a) : b < 1/2 := by linarith

theorem rhombus_variance_bound (m v : ℝ)
    (hm : 0 ≤ m) (hb : m ≤ 1/3) (hv : v=2*(1-m^2)) :
    16/9 ≤ v := by
  have hh := mul_le_mul_of_nonneg_left hb hm
  nlinarith only [hh,hb,hv]

theorem rhombus_length_ratio (l L : ℝ)
    (hl : 0 < l) (h : 3*l ≤ L) : 3 ≤ L/l := by
  exact (le_div_iff₀ hl).2 h

theorem rhombus_energy_obstruction (energy : ℝ)
    (h : 16/9 ≤ energy) (hsmall : energy < 16/9) : False := by linarith

theorem rhombus_critical_energy_transfer (energy variance : ℝ)
    (hv : 16/9 ≤ variance) (he : variance ≤ energy) :
    16/9 ≤ energy := by linarith

theorem radial_capacity_threshold (M W delta : ℝ)
    (hw : 0 < W) (h : delta ≤ 2*W*M) :
    delta/(2*W) ≤ M := by
  apply (div_le_iff₀ (by linarith : 0 < 2*W)).2
  nlinarith only [h]

theorem radial_multiscale_budget (W E L defect : ℝ)
    (h : defect ≤ W^2+E) (he : E^2 ≤ W^2*L) (hd : 0 ≤ defect)
    (hs : W^2 ≤ defect/2) :
    defect^2/4 ≤ W^2*L := by
  have hh : defect/2 ≤ E := by linarith
  have hn : 0 ≤ defect/2 := by linarith
  have hsq := mul_self_le_mul_self hn hh
  nlinarith only [hsq,he]

theorem radial_atomic_budget (p logScale C alpha L : ℝ)
    (ha : 0 < alpha) (h : L ≤ p*logScale+C/alpha) :
    alpha*(L-p*logScale) ≤ C := by
  have hh : L-p*logScale ≤ C/alpha := by linarith
  have hm := (le_div_iff₀ ha).1 hh
  nlinarith only [hm]

theorem rhombus_quadratic_response (x y c s : ℝ)
    (h : c^2+s^2=1) :
    (x*c-y*s)^2+(x*s+y*c)^2=x^2+y^2 := by
  calc
    _ = (x^2+y^2)*(c^2+s^2) := by ring
    _ = _ := by rw [h, mul_one]

theorem rhombus_mixed_response_bound (M a b Q : ℝ)
    (h : |Q| ≤ 4*M*(a*b)) (hab : a*b ≥ 0) :
    |Q| ≤ 4*M*a*b := by
  nlinarith only [h]

theorem rhombus_affine_area_radius (det R area : ℝ)
    (hr : R^2=2*det) (ha : area=4*det) :
    area=2*R^2 := by linarith

end SquarePeg
