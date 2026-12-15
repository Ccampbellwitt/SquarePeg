import Mathlib.Data.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.UnitInterval

/-!
# Chords near a supporting disk

Dotting a putative ray intersection with each chord endpoint bounds
each convex coefficient by half the ray parameter.
-/

namespace SquarePeg.Exchange

open scoped ComplexConjugate

private theorem ray_coeff_bound {v w c : ℂ} {a b r : ℝ}
    (hv : v ≠ 0) (hd : ‖c‖ ≤ ‖v - c‖) (hip : 0 ≤ (v * conj w).re)
    (hb : 0 ≤ b) (hr : 0 ≤ r)
    (he : (a : ℂ) * v + (b : ℂ) * w = (r : ℂ) * c) : 2 * a ≤ r := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub] at h
  have hs : 2 * (v * conj c).re ≤ Complex.normSq v := by linarith
  have hi := congrArg (fun z : ℂ => (v * conj z).re) he
  have eq : a * Complex.normSq v + b * (v * conj w).re = r * (v * conj c).re := by
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at hi ⊢
    linarith
  apply le_of_mul_le_mul_right _ (Complex.normSq_pos.mpr hv)
  linarith [mul_le_mul_of_nonneg_left hs hr, mul_nonneg hb hip]

theorem segment_ne_support_ray {v w c : ℂ} {a b r : ℝ}
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hdv : ‖c‖ ≤ ‖v - c‖) (hdw : ‖c‖ ≤ ‖w - c‖)
    (hip : 0 ≤ (v * conj w).re)
    (hsv : ‖v‖ < ‖c‖) (hsw : ‖w‖ < ‖c‖)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hr : 0 ≤ r) :
    (a : ℂ) * v + (b : ℂ) * w ≠ (r : ℂ) * c := by
  intro he
  have hip' : 0 ≤ (w * conj v).re := by
    simp [Complex.mul_re] at hip ⊢
    linarith
  have h1 := ray_coeff_bound hv hdv hip hb hr he
  have h2 := ray_coeff_bound hw hdw hip' ha hr ((add_comm _ _).trans he)
  have h3 : 1 ≤ r := by linarith
  have h4 := norm_add_le ((a : ℂ) * v) ((b : ℂ) * w)
  rw [he, Complex.norm_mul, Complex.norm_mul, Complex.norm_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hr] at h4
  have hh := mul_le_mul_of_nonneg_right h3 (norm_nonneg c)
  rcases ha.eq_or_lt with hz | hp
  · have hbb : b = 1 := by linarith
    rw [← hz, hbb] at h4
    linarith
  · linarith [mul_lt_mul_of_pos_left hsv hp, mul_le_mul_of_nonneg_left hsw.le hb,
      congrArg (fun t : ℝ => t * ‖c‖) hab]

noncomputable def mix (v w : ℂ) (s : unitInterval) : ℂ :=
  ((1 - s.val : ℝ) : ℂ) * v + (s.val : ℂ) * w

theorem mix_ne_zero {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hip : 0 ≤ (v * conj w).re) (s : unitInterval) : mix v w s ≠ 0 := by
  intro he
  have h1 := ray_coeff_bound (a := 1 - s.val) (r := 0) (c := 0) hv
    (by simp) hip s.property.1 le_rfl (by simpa [mix] using he)
  have h2 : s.val = 1 := by linarith [s.property.2]
  exact hw (by simpa [mix, h2] using he)

theorem norm_mix_lt {v w : ℂ} {r : ℝ} (hv : ‖v‖ < r) (hw : ‖w‖ < r)
    (s : unitInterval) : ‖mix v w s‖ < r := by
  unfold mix
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  have ha := sub_nonneg.mpr s.property.2
  rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg s.property.1]
  rcases s.property.1.eq_or_lt with hz | hp
  · rw [← hz]; simpa using hv
  · linarith [mul_le_mul_of_nonneg_left hv.le ha, mul_lt_mul_of_pos_left hw hp]

theorem support_center_ne {x c : ℂ} (hx : x ≠ 0) (hd : ‖c‖ ≤ ‖x - c‖)
    (s : unitInterval) : x ≠ (s.val : ℂ) * c := by
  intro he
  have hip : 0 ≤ (x * conj x).re := by
    simp [Complex.mul_re]
    nlinarith [sq_nonneg x.re, sq_nonneg x.im]
  have h := ray_coeff_bound (a := 1) (b := 0) hx hd hip le_rfl s.property.1
    (by simpa using he)
  linarith [s.property.2]

end SquarePeg.Exchange
