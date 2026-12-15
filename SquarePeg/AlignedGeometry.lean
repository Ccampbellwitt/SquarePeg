import Mathlib.Data.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SquarePeg.AlignedGeometry

/-- Alignment at the signed three-eighth-turn phase synchronizes the two
contacts by one real parameter. The diagonal lies strictly between the
distance to the pivot and its square-root-of-two multiple. -/
theorem synchronized (A B H p J : ℂ) (hJ : J ^ 2 = -1) (hRe : J.re = 0)
    (hL : B - H = J * (H - A)) (hA : A ≠ p) (hH : H ≠ p)
    (hphase : (H - p) * ↑‖A - p‖ =
      ((-1 - J) / ↑(Real.sqrt 2)) * (A - p) * ↑‖H - p‖) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      A = B + (1 - J * t) * (p - B) ∧
      H = B + ((1 - J * t) / (1 - J)) * (p - B) ∧
      ‖B - p‖ < ‖A - B‖ ∧ ‖A - B‖ < Real.sqrt 2 * ‖B - p‖ ∧
      ‖B - p‖ = ‖A - p‖ + Real.sqrt 2 * ‖H - p‖ := by
  have hx : 0 < ‖A - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hA)
  have hy : 0 < ‖H - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hH)
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrC : (↑(Real.sqrt 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr2C : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, hr2]
    norm_num
  have hfactor : (1 + J) * ((-1 - J) / ↑(Real.sqrt 2)) =
      -J * ↑(Real.sqrt 2) := by
    rw [← mul_div_assoc, div_eq_iff hrC]
    calc
      _ = -1 - 2 * J - J ^ 2 := by ring
      _ = -J * (↑(Real.sqrt 2) : ℂ) ^ 2 := by rw [hJ, hr2C]; ring
      _ = _ := by ring
  let s := ‖A - p‖ + Real.sqrt 2 * ‖H - p‖
  have hxs : ‖A - p‖ < s := lt_add_of_pos_right _ (mul_pos hr hy)
  have hs := hx.trans hxs
  have hJnorm : ‖J‖ = 1 := by
    have h : ‖J‖ ^ 2 = 1 := by
      rw [← Complex.norm_pow, hJ, norm_neg, ← Complex.ofReal_one,
        Complex.norm_of_nonneg zero_le_one]
    nlinarith [norm_nonneg J]
  have hvec : (B - p) * ↑‖A - p‖ = -J * (A - p) * (s : ℂ) := by
    have hb : B - p = (1 + J) * (H - p) - J * (A - p) := by
      calc
        _ = (B - H) + (H - p) := by ring
        _ = _ := by rw [hL]; ring
    rw [hb, sub_mul, mul_assoc, hphase, ← mul_assoc, ← mul_assoc, hfactor]
    dsimp [s]
    rw [Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have hdist : ‖B - p‖ = s := by
    have h := congrArg (fun z : ℂ => ‖z‖) hvec
    dsimp only at h
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_mul, norm_neg, hJnorm,
      Complex.norm_of_nonneg hx.le, Complex.norm_of_nonneg hs.le, one_mul] at h
    exact mul_right_cancel₀ hx.ne' (h.trans (mul_comm _ _))
  let t := ‖A - p‖ / s
  have ht : 0 < t := div_pos hx hs
  have ht' : t < 1 := (div_lt_one hs).mpr hxs
  have ha : A - p = J * ((B - p) * (t : ℂ)) := by
    dsimp [t]
    rw [Complex.ofReal_div, ← mul_div_assoc, hvec,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
    calc
      _ = -(J ^ 2) * (A - p) := by rw [hJ]; ring
      _ = _ := by ring
  have ha' : A - B = (1 - J * t) * (p - B) := by
    calc
      _ = (A - p) + (p - B) := by ring
      _ = _ := by rw [ha]; ring
  have hden : 1 - J ≠ 0 := by
    intro h
    have hj := sub_eq_zero.mp h
    rw [← hj] at hRe
    simp at hRe
  have hh : H - B = ((1 - J * t) / (1 - J)) * (p - B) := by
    rw [div_mul_eq_mul_div, ← ha', eq_div_iff hden]
    calc
      _ = -(B - H) * (1 - J) := by ring
      _ = _ := by
        rw [hL]
        calc
          _ = (J ^ 2 - J) * (H - A) := by ring
          _ = A - H - J * (H - A) := by rw [hJ]; ring
          _ = _ := by rw [← hL]; ring
  have hscale : ‖1 - J * (t : ℂ)‖ ^ 2 = 1 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one,
      Complex.normSq_mul, Complex.normSq_eq_norm_sq J, hJnorm,
      Complex.normSq_ofReal, one_mul, Complex.conj_re,
      Complex.mul_re, hRe, Complex.ofReal_im]
    ring
  have hlo : 1 < ‖1 - J * (t : ℂ)‖ := by
    nlinarith [norm_nonneg (1 - J * (t : ℂ)), sq_pos_of_pos ht]
  have hhi : ‖1 - J * (t : ℂ)‖ < Real.sqrt 2 := by
    nlinarith [mul_pos (sub_pos.mpr ht') (add_pos zero_lt_one ht)]
  refine ⟨t, ht, ht', ?_, ?_, ?_, ?_, hdist⟩
  · rw [← ha']; ring
  · rw [← hh]; ring
  · rw [ha', Complex.norm_mul, norm_sub_rev p B, hdist]
    simpa using mul_lt_mul_of_pos_right hlo hs
  · rw [ha', Complex.norm_mul, norm_sub_rev p B, hdist]
    exact mul_lt_mul_of_pos_right hhi hs

end SquarePeg.AlignedGeometry
