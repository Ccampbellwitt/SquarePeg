import SquarePeg.ArcEscape

/-! Reading a chord-angle difference at either signed half-turn. -/
namespace SquarePeg.Hull
open Set Real AlignedIncidence

/-- The two normalized chord phases have different base phases. The last
term removes their ratio, leaving the relative bearing at the mark. -/
theorem chord_lift {W C P : ℂ} {u v : Circle} {x y a : ℝ}
    (hp : Circle.exp (2*π*x) = bearing (W-P)/u)
    (hc : Circle.exp (2*π*y) = bearing (W-C)/v)
    (ha : Circle.exp (2*π*a) = v/u) :
    Circle.exp (2*π*(x-y-a)) = bearing (W-P)/bearing (W-C) := by
  rw [mul_sub, mul_sub, Circle.exp_sub, Circle.exp_sub, hp, hc, ha]
  rw [div_div, div_mul_div_cancel, div_div_div_cancel_right]

/-- A signed half-turn of the bearing quotient places W in the open
segment from P to C. -/
theorem half_segment {W C P : ℂ} {θ : ℝ} (wc : W ≠ C) (wp : W ≠ P)
    (lift : Circle.exp (2*π*θ) = bearing (W-P)/bearing (W-C))
    (half : θ = 1/2 ∨ θ = -1/2) :
    ∃ r : ℝ, r ∈ Ioo 0 1 ∧ W = P + (r:ℂ)*(C-P) := by
  have ep : (Circle.exp (2*π*θ) : ℂ) = -1 := by
    rw [Circle.coe_exp]
    rcases half with e|e
    · rw [show 2*π*θ = π by rw [e]; ring, Complex.exp_pi_mul_I]
    · rw [show 2*π*θ = -π by rw [e]; ring, Complex.ofReal_neg, neg_mul,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      simp
  have eq : (bearing (W-P) : ℂ) = -(bearing (W-C) : ℂ) := by
    have h := congrArg (fun z : Circle => (z : ℂ)) (div_eq_iff_eq_mul.mp lift.symm)
    simpa only [Circle.coe_mul, ep, neg_one_mul] using h
  have rad (w : ℂ) : (‖w‖ : ℂ) * (bearing w : ℂ) = w :=
    Complex.norm_mul_exp_arg_mul_I w
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr wp)
  have hc := norm_pos_iff.mpr (sub_ne_zero.mpr wc)
  have pos := add_pos hp hc
  refine ⟨‖W-P‖ / (‖W-P‖ + ‖W-C‖), ⟨div_pos hp pos,
    (div_lt_one pos).mpr (lt_add_of_pos_right _ hc)⟩, ?_⟩
  have aux : (W-P) * (‖W-C‖ : ℂ) = -(‖W-P‖ : ℂ) * (W-C) := by
    calc
      _ = ((‖W-P‖ : ℂ) * (bearing (W-P) : ℂ)) * (‖W-C‖ : ℂ) := by rw [rad]
      _ = -(‖W-P‖ : ℂ) * ((‖W-C‖ : ℂ) * (bearing (W-C) : ℂ)) := by rw [eq]; ring
      _ = _ := by rw [rad]
  rw [← sub_eq_iff_eq_add', Complex.ofReal_div, div_mul_eq_mul_div,
    eq_div_iff (Complex.ofReal_ne_zero.mpr pos.ne'), Complex.ofReal_add, mul_add, aux]
  ring

end SquarePeg.Hull
