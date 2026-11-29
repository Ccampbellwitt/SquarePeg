import SquarePeg.GeometricContact

namespace SquarePeg

theorem contact_continuous (f g L : ℝ → ℝ) (e : ℝ)
    (he : 0 ≤ e) (he1 : e < 1)
    (hf : ∀ x y, |f x-f y| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hL : ∀ x, contactOperator f g x (L x)=L x) :
    Continuous L := by
  have hp : 0 < 1-e*e := by
    nlinarith [mul_pos (sub_pos.mpr he1) (show 0 < 1+e by linarith)]
  let C : ℝ := (e+e*(1+2*e))/(1-e*e)
  have hC : 0 ≤ C := div_nonneg (by positivity) hp.le
  have hb : ∀ a b, |L a-L b| ≤ C*|a-b| := by
    intro a b
    have h := contact_parameter_stability f g L e e a b he he
      (by linarith) hf hg hL
    have hh : |L a-L b| ≤ ((e+e*(1+2*e))*|a-b|)/(1-e*e) := by
      apply (le_div_iff₀ hp).2
      simpa [mul_comm] using h
    simpa [C, div_mul_eq_mul_div] using hh
  exact (show LipschitzWith ⟨C,hC⟩ L from by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa [Real.dist_eq] using hb a b).continuous

end SquarePeg
