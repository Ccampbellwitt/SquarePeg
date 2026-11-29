import Mathlib
namespace SquarePeg

theorem cusp_index_ray_contact (p q a L : ℝ)
    (h : L = (p-q)*a-p*q*L) :
    (1+p*q)*L=(p-q)*a := by
  nlinarith

theorem cusp_index_ray_positive (p q a : ℝ)
    (hp : q < p) (ha : 0 < a) (hd : 0 < 1+p*q) :
    0 < (p-q)^2*a/(1+p*q) := by
  exact div_pos (mul_pos (pow_pos (sub_pos.mpr hp) 2) ha) hd

theorem cusp_index_defect_bound (H K D e L : ℝ)
    (h : D=H-K) (hk : K ≤ 2*e^2*L)
    (hh : 2*e^2*L < H) : 0 < D := by linarith

theorem cusp_index_contact_lower (H L e : ℝ)
    (h : H-L ≤ e^2*L) : H ≤ (1+e^2)*L := by nlinarith

theorem cusp_index_contact_upper (H L e : ℝ)
    (h : L-H ≤ e^2*L) : (1-e^2)*L ≤ H := by nlinarith

theorem cusp_index_arm_balance (x y : ℝ)
    (h : x+y=1) (he : x=y) : x=1/2 ∧ y=1/2 := by
  constructor <;> linarith

theorem cusp_index_middle_length (L x y z : ℝ)
    (h : L=x+y+z) (hx : x ≤ 2) (hz : z ≤ 2) :
    L-4 ≤ y := by linarith

theorem cusp_index_cutoff_stability (D Dn k err : ℝ)
    (h : D=k) (he : |Dn-D| ≤ err) (hk : err < k) :
    0 < Dn := by
  have hh := (abs_le.mp he).1
  linarith

theorem cusp_index_outer_parity (a b : ZMod 2)
    (h : a+b=1) (hb : b=0) : a=1 := by
  simpa [hb] using h

end SquarePeg
