import Mathlib

/-! Scalar identities for the fixed-gap polar readout and local
countermodels. The actual geometric winding comparison is paper-level. -/
namespace SquarePeg.PolarRecut

theorem level_exclusion {p x : ℝ} {m : ℤ}
    (hp : 0 < p) (hl : -p ≤ x) (hu : x ≤ 2*p)
    (hx : x = p/2 + 2*(m : ℝ)*p) : m = 0 := by
  by_contra hn
  have hm : m ≤ -1 ∨ 1 ≤ m := by omega
  rcases hm with hm | hm
  · have hr : (m : ℝ) ≤ -1 := by exact_mod_cast hm
    have hmul : 0 ≤ (-1 - (m : ℝ))*p :=
      mul_nonneg (by linarith) hp.le
    nlinarith
  · have hr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hmul : 0 ≤ ((m : ℝ)-1)*p :=
      mul_nonneg (by linarith) hp.le
    nlinarith

theorem cluster_jacobian (t k x y : ℝ) :
    (t*k)*(y-k*x) - (-t*k)*(y+k*x) = 2*t*k*y := by ring

theorem cluster_jacobian_nonzero {t k x y : ℝ}
    (ht : 0 < t) (hk : 0 < k) (hy : y ≠ 0) :
    (t*k)*(y-k*x) - (-t*k)*(y+k*x) ≠ 0 := by
  rw [cluster_jacobian]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht.ne') hk.ne') hy

end SquarePeg.PolarRecut
