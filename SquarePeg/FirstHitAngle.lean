import SquarePeg.BandLift

/-! # Argument bounds on two first-hit edges

The corner must be nonzero. If it vanishes, the two endpoint
displacements coincide and direct comparison replaces lifting.
-/

namespace SquarePeg.Exchange
open Set
open scoped Real unitInterval ComplexConjugate

private theorem edge_change (d : I → ℂ) (l : I → ℝ) (hl : Continuous l)
    (hs : ∀ t, ‖d 0 - d t‖ ≤ ‖d 0‖)
    (he : ∀ t, (Circle.exp (l t) : ℂ) = d t / (‖d t‖ : ℂ)) :
    |l 1 - l 0| < π / 2 := by
  by_contra! h
  let u := fun t => |l t - l 0|
  have hu : Continuous u := (hl.sub continuous_const).abs
  obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (0:I))
    (mem_univ (1:I)) hu.continuousOn (show π / 2 ∈ Icc (u 0) (u 1) from
      ⟨by simp only [u, sub_self, abs_zero]; positivity, h⟩)
  have hz (s : I) : d s ≠ 0 := by
    intro hz
    apply Circle.coe_ne_zero (Circle.exp (l s))
    simp [he s, hz]
  have rad (s : I) : d s = (‖d s‖ : ℂ) * (Circle.exp (l s) : ℂ) := by
    rw [he, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz s)))]
  have hd : (d 0 * conj (d t)).re = 0 := by
    have hc : Real.cos (l t - l 0) = 0 := by
      rw [← Real.cos_abs, show |l t - l 0| = π/2 from ht, Real.cos_pi_div_two]
    rw [Real.cos_sub] at hc
    rw [rad 0, rad t]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    linear_combination ‖d 0‖ * ‖d t‖ * hc
  have hi := pow_le_pow_left₀ (norm_nonneg _) (hs t) 2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, hd] at hi
  linarith [Complex.normSq_pos.mpr (hz t)]

/-- The outer edges, both parametrized from their axis to the common
corner, have total change strictly less than a half-turn in absolute
value. The radius bounds need no continuity in the choice of radius. -/
theorem first_hit_angle (E F : I → ℂ) (hE : E 0 = 0) (hF : F 0 = 0)
    (rE : ∀ t, ‖E t‖ ≤ ‖F 1‖) (rF : ∀ t, ‖F t‖ ≤ ‖E 1‖)
    (l m : I → ℝ) (hl : Continuous l) (hm : Continuous m) (hc : l 1 = m 1)
    (el : ∀ t, (Circle.exp (l t) : ℂ) = (E 1 - F t) / (‖E 1 - F t‖ : ℂ))
    (em : ∀ t, (Circle.exp (m t) : ℂ) = (E t - F 1) / (‖E t - F 1‖ : ℂ)) :
    |m 0 - l 0| < π := by
  have a := edge_change (fun t => E 1 - F t) l hl (fun t => by simpa [hF] using rF t) el
  have b := edge_change (fun t => E t - F 1) m hm (fun t => by
    simp only [hE, zero_sub, norm_neg]
    rw [show -F 1 - (E t - F 1) = -E t by ring, norm_neg]
    exact rE t) em
  rw [abs_lt] at a b ⊢
  constructor <;> linarith

end SquarePeg.Exchange
