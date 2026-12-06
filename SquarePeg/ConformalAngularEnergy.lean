import SquarePeg.CompletionParityPockets

namespace SquarePeg

/-! Algebraic and finite-sum support for conformal area and annular energy
estimates. Analytic estimates, compactness and square extraction remain
paper-level. -/

theorem paired_indicator_cancel (a b : ℤ)
    (h : a = b) : a-b=0 := by omega

theorem reinforcing_sign_identity (a b c d : ℤ) :
    2*(a+b+c+d)=a+d+(a+b)+(b+c)+(c+d) := by ring

theorem paired_child_area_charge (parent child len coeff : ℝ)
    (hp : child ≤ parent) (hc : parent ≤ coeff*len) :
    child ≤ coeff*len := le_trans hp hc

theorem conjugate_radial_factor (x y dx dy : ℝ) :
    (x*dx+y*dy)/2=(2*x*dx+2*y*dy)/4 := by ring

theorem strip_cr_area_identity (x y xu yu xv yv : ℝ)
    (hx : xv = -yu) (hy : yv = xu) :
    2*x*xv+2*y*yv = -2*(x*yu-y*xu) := by
  rw [hx,hy]
  ring

theorem strip_average_area_factor (imbalance areaIntegral : ℝ)
    (h : imbalance = -4*areaIntegral) :
    imbalance+4*areaIntegral=0 := by linarith

theorem imbalance_square_difference (a b : ℝ) :
    a^2-b^2=(a-b)*(a+b) := by ring

theorem imbalance_reverse_triangle_bound (a b d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : |a-b| ≤ d) :
    |a^2-b^2| ≤ d*(a+b) := by
  rw [imbalance_square_difference,abs_mul,abs_of_nonneg (add_nonneg ha hb)]
  exact mul_le_mul_of_nonneg_right hd (add_nonneg ha hb)

theorem imbalance_bounded_ratio (a b d k : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : |a-b| ≤ d)
    (hk : 0 < k) (hka : k*a ≤ d) (hkb : k*b ≤ d) :
    k*|a^2-b^2| ≤ 2*d^2 := by
  have h1 := imbalance_reverse_triangle_bound a b d ha hb hd
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hk)
  have hd0 : 0 ≤ d := le_trans (abs_nonneg _) hd
  have h3 := mul_le_mul_of_nonneg_right (show k*a+k*b ≤ 2*d by linarith) hd0
  nlinarith only [h2,h3]

theorem imbalance_exceptional_narrow (a b d ratio : ℝ)
    (hd : 0 < d) (h : ratio*d^2 < d*(a+b)) :
    ratio*d < a+b := by
  apply (mul_lt_mul_right hd).1
  nlinarith only [h]

theorem imbalance_exceptional_contribution (total good bad target : ℝ)
    (ht : total=good+bad) (h : target ≤ |total|)
    (hg : |good| ≤ target/2) :
    target/2 ≤ |bad| := by
  have hh : |total| ≤ |good|+|bad| := by
    rw [ht]
    exact abs_add_le _ _
  linarith

theorem imbalance_log_measure (mass bound duration target : ℝ)
    (hb : 0 < bound) (hm : mass ≤ bound*duration) (ht : target ≤ mass) :
    target/bound ≤ duration := by
  apply (div_le_iff₀ hb).2
  nlinarith only [hm,ht]

theorem strip_wide_pointwise (rho len speed k : ℝ)
    (hk : 0 < k) (hs : 0 ≤ speed) (h : k*rho ≤ len) :
    k*(rho*speed/2) ≤ len*speed/2 := by
  have hh := mul_le_mul_of_nonneg_right h hs
  nlinarith only [hh]

theorem strip_wide_energy_bound (area crosscutEnergy speedEnergy energy circleConst k : ℝ)
    (hk : 0 < k) (hp : 0 < circleConst)
    (he : 0 ≤ energy) (ha : 0 ≤ area)
    (hc : 0 ≤ crosscutEnergy) (hs : 0 ≤ speedEnergy)
    (hcross : crosscutEnergy ≤ circleConst*energy)
    (hspeed : circleConst*speedEnergy ≤ 4*energy)
    (hcs : (2*k*area)^2 ≤ crosscutEnergy*speedEnergy) :
    k*area ≤ energy := by
  have h1 := mul_le_mul_of_nonneg_right hcross hs
  have h2 := mul_le_mul_of_nonneg_right hspeed he
  have h3 : crosscutEnergy*speedEnergy ≤ 4*energy^2 := by
    nlinarith only [h1,h2]
  by_contra hn
  have hh : energy < k*area := lt_of_not_ge hn
  have hsum : 0 < k*area+energy := by linarith
  have hm := mul_pos (sub_pos.mpr hh) hsum
  nlinarith only [hcs,h3,hm]

theorem strip_angular_variation_bound (mass radius variation target : ℝ)
    (hr : 0 < radius) (h : mass ≤ radius^2*variation) (ht : target ≤ mass) :
    target/radius^2 ≤ variation := by
  apply (div_le_iff₀ (pow_pos hr 2)).2
  nlinarith only [h,ht]

theorem annular_clearance_chord (endpointError chordLength clearance : ℝ)
    (he : endpointError ≤ clearance/2) (hl : chordLength ≤ clearance/4)
    (hc : 0 < clearance) :
    endpointError+chordLength < clearance := by linarith

theorem annular_radial_pair_budget (width count gap clearance : ℝ)
    (hc : 0 < count) (hgap : count*gap ≤ width)
    (hw : 4*width < count*clearance) :
    gap < clearance/4 := by
  apply (mul_lt_mul_right hc).1
  nlinarith only [hgap,hw]

theorem annular_derivative_energy_cost (deriv clearance energy circleConst : ℝ)
    (hd : clearance/4 ≤ deriv) (hc : 0 ≤ clearance)
    (hp : 0 ≤ circleConst) (he : circleConst*deriv^2/4 ≤ energy) :
    circleConst*clearance^2/64 ≤ energy := by
  have hsum : 0 ≤ deriv+clearance/4 := by linarith
  have h1 := mul_nonneg (sub_nonneg.mpr hd) hsum
  have h2 : clearance^2/16 ≤ deriv^2 := by nlinarith only [h1]
  have h3 := mul_le_mul_of_nonneg_left h2 hp
  nlinarith only [h3,he]

theorem annular_disjoint_energy_budget (n : ℕ) (energies : Fin n → ℝ)
    (cost total : ℝ) (h : ∀ j, cost ≤ energies j)
    (ht : ∑ j, energies j ≤ total) :
    (n:ℝ)*cost ≤ total := by
  have hh : ∑ j : Fin n, cost ≤ ∑ j, energies j :=
    Finset.sum_le_sum (fun j _ => h j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact le_trans hh ht

theorem annular_energy_count (count clearance energy circleConst : ℝ)
    (hc : 0 < clearance) (hp : 0 < circleConst)
    (h : count*(circleConst*clearance^2/64) ≤ energy) :
    count ≤ 64*energy/(circleConst*clearance^2) := by
  apply (le_div_iff₀ (mul_pos hp (pow_pos hc 2))).2
  nlinarith only [h]

theorem annular_block_count (turns blocks blockSize energyCount : ℝ)
    (hb : 0 ≤ blockSize) (h : turns < (blocks+1)*blockSize)
    (hc : blocks ≤ energyCount) :
    turns < (energyCount+1)*blockSize := by
  have hh := mul_le_mul_of_nonneg_right (add_le_add_right hc 1) hb
  exact lt_of_lt_of_le h hh

end SquarePeg
