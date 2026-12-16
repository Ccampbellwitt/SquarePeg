import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The four differential rows for a single logarithmic spiral.
We use the two coefficients of the real linear form in the center
variation as coordinates. -/
namespace SquarePeg.SpiralRank
open Real

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    x * log x + (1 + log x) * (y - x) < y * log y := by
  have h := log_lt_sub_one_of_pos (div_pos hx hy) (mt (div_eq_one_iff_eq hy.ne').mp hne)
  rw [log_div hx.ne' hy.ne'] at h
  have hh := mul_lt_mul_of_pos_right h hy
  rw [sub_mul _ 1, div_mul_cancel₀ _ hy.ne'] at hh
  linarith

private theorem wider {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hac : a < c)
    (hd : 0 < d) (hs : a + d = b + c) :
    b * log b + c * log c < a * log a + d * log d := by
  have hb := ha.trans hab
  have hc := ha.trans hac
  have h1 := tangent hb ha hab.ne'
  have h2 := tangent hc hd (by linarith)
  have h3 := tangent hc ha hac.ne'
  have h4 := tangent hb hd (by linarith)
  rcases le_total b c with h|h
  · have h5 := mul_nonneg (sub_nonneg.mpr (log_le_log hb h)) (sub_nonneg.mpr hab.le)
    linear_combination h1 + h2 + h5 - (1 + log c) * hs
  · have h5 := mul_nonneg (sub_nonneg.mpr (log_le_log hc h)) (sub_nonneg.mpr hac.le)
    linear_combination h3 + h4 + h5 - (1 + log b) * hs

/-- Opposite pairs of squared radii have the same sum but different
unordered entries, so strict convexity separates their logarithmic sums. -/
theorem alternating_ne {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a + c = b + d) (hab : a ≠ b) (had : a ≠ d) :
    a * log a + c * log c ≠ b * log b + d * log d := by
  rcases lt_or_gt_of_ne hab with h|h <;> rcases lt_or_gt_of_ne had with k|k
  · exact (wider ha h k hc hs).ne'
  · rw [add_comm (b * log b)]
    exact (wider hd k (show d < c by linarith) hb (by linarith)).ne
  · exact (wider hb h (show b < c by linarith) hd hs.symm).ne
  · rw [add_comm (a * log a)]
    exact (wider hc (show c < b by linarith) (show c < d by linarith) ha (by linarith)).ne'

/-- The scaled derivative rows have trivial common kernel when the
center is off the unit circle. The unknowns u,v are the linear form
coefficients, t is the pitch variation and w is the phase variation. -/
theorem kernel_trivial {x y a b c d u v t w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≠ b) (had : a ≠ d) (hunit : x^2 + y^2 ≠ 1)
    (qa : a = (x+1)^2 + y^2) (qb : b = x^2 + (y+1)^2)
    (qc : c = (x-1)^2 + y^2) (qd : d = x^2 + (y-1)^2)
    (h0 : u*(x+1) + v*y + a*log a/2*t - a*w = 0)
    (h1 : u*x + v*(y+1) + b*log b/2*t - b*w = 0)
    (h2 : u*(x-1) + v*y + c*log c/2*t - c*w = 0)
    (h3 : u*x + v*(y-1) + d*log d/2*t - d*w = 0) :
    u = 0 ∧ v = 0 ∧ t = 0 ∧ w = 0 := by
  have hs : a+c = b+d := by linarith
  have ht : t = 0 := by
    have he : (a*log a+c*log c-(b*log b+d*log d))*t = 0 := by
      linear_combination 2*h0 - 2*h1 + 2*h2 - 2*h3 + 2*w*hs
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (alternating_ne ha hb hc hd hs hab had))
  subst t
  have hu : u = 2*x*w := by linear_combination (h0-h2+w*qa-w*qc)/2
  have hv : v = 2*y*w := by linear_combination (h1-h3+w*qb-w*qd)/2
  have hw : w = 0 := by
    have he : (x^2+y^2-1)*w = 0 := by
      linear_combination h0 - (x+1)*hu - y*hv + w*qa
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hunit)
  exact ⟨by simp [hu,hw], by simp [hv,hw], rfl, hw⟩

/-- The coefficients of Im((1+ik) (dx+i dy) conj(z)) determine both
center variations uniquely. -/
theorem center_kernel {k dx dy : ℝ} (hu : dy + k*dx = 0)
    (hv : k*dy - dx = 0) : dx = 0 ∧ dy = 0 := by
  have h : (1+k^2)*dx = 0 := by linear_combination k*hu - hv
  have hx := (mul_eq_zero.mp h).resolve_left (by nlinarith [sq_nonneg k])
  exact ⟨hx, by simpa [hx] using hu⟩

end SquarePeg.SpiralRank
