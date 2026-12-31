import Mathlib

/-! Scalar support-coordinate, half-box parity and unrefined angular
level inequalities. Actual connected degree is paper-level. -/
namespace SquarePeg.MarkerSideBridge

theorem outside_true_triangle {a b c u v : ℝ}
    (hc : 0 < c) (ha : a < c) (hb : b < c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : c = u*a+v*b) :
    1 < u+v := by
  by_contra! h
  have hs : 0 < u*(c-a)+v*(c-b) := by
    by_cases hu' : 0 < u
    · exact add_pos_of_pos_of_nonneg
        (mul_pos hu' (sub_pos.mpr ha))
        (mul_nonneg hv (sub_nonneg.mpr hb.le))
    · have hu0 : u=0 := le_antisymm (le_of_not_gt hu') hu
      have hv' : 0 < v := by
        by_contra! hv0
        have hv1 : v=0 := le_antisymm hv0 hv
        rw [hu0,hv1] at he
        nlinarith
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg hu (sub_nonneg.mpr ha.le))
        (mul_pos hv' (sub_pos.mpr hb))
  have ht : 0 ≤ (1-u-v)*c := mul_nonneg (by linarith) hc.le
  nlinarith

theorem half_flux {lx lz rx rz b : ℤ}
    (hl : (lx+lz)%2=1) (hr : (rx+rz)%2=1)
    (hx : (lx+rx)%2=b%2) (hz : (lz+rz)%2=b%2) :
    (b%2=0 → lx%2=rx%2 ∧ lz%2=rz%2) ∧
      (b%2=1 → lx%2≠rx%2 ∧ lz%2≠rz%2) := by omega

theorem positive_angular_level {p : ℝ} {r : ℤ}
    (hp : 0 < p) (hr : 0 < r) :
    p/2 < p/4+2*(r : ℝ)*p := by
  have hi : (1 : ℤ) ≤ r := by omega
  have hreal : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hi
  have hm : 0 ≤ ((r : ℝ)-1)*p := mul_nonneg (by linarith) hp.le
  nlinarith

theorem negative_angular_level {p : ℝ} {r : ℤ}
    (hp : 0 < p) (hr : r < 0) :
    p/4+2*(r : ℝ)*p < 0 := by
  have hi : r ≤ -1 := by omega
  have hreal : (r : ℝ) ≤ -1 := by exact_mod_cast hi
  have hm : 0 ≤ (-1-(r : ℝ))*p := mul_nonneg (by linarith) hp.le
  nlinarith

end SquarePeg.MarkerSideBridge
