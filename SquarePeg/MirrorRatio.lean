import SquarePeg.MirrorAxes

/-! Testing a predicted equality of real argument increments. -/
noncomputable section
namespace SquarePeg.Mirror.Loop
open Set Real AlignedIncidence Exchange
open scoped ComplexConjugate unitInterval

private theorem positive_ratio {u v w x : ℂ} (a : u ≠ 0) (b : v ≠ 0)
    (c : w ≠ 0) (d : x ≠ 0)
    (e : bearing u / bearing v = bearing w / bearing x)
    (m : (u*x).re < 0) (p : 0 ≤ (w*v).re) : False := by
  have k := div_eq_div_iff_mul_eq_mul.mp e
  rw [← bearing_mul a d,← bearing_mul c b] at k
  have z := congrArg Complex.re (radial (u*x))
  have y := congrArg Complex.re (radial (w*v))
  rw [k,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at z
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at y
  have h := (neg_of_mul_neg_right (z.trans_lt m) (norm_nonneg (u*x)))
  exact not_lt_of_ge p (y.symm.trans_lt (mul_neg_of_pos_of_neg
    (norm_pos_iff.mpr (mul_ne_zero c b)) h))

variable (T : Loop) {p q : ℂ}

theorem unequal (a : p ∉ T.trace) (b : q ∉ T.trace)
    (m : ((T.U 1 - p)*(T.U 0 - q)).re < 0)
    (v : 0 ≤ ((T.U 1 - q)*(T.U 0 - p)).re) :
    around T.U p ≠ around T.U q := by
  intro h
  have e := congrArg Circle.exp h
  rw [inside_exp T.cu (fun k => a (.inl k)),inside_exp T.cu (fun k => b (.inl k))] at e
  exact positive_ratio (sub_ne_zero.mpr (fun w => a (.inl ⟨_,w⟩)))
    (sub_ne_zero.mpr (fun w => a (.inl ⟨_,w⟩)))
    (sub_ne_zero.mpr (fun w => b (.inl ⟨_,w⟩)))
    (sub_ne_zero.mpr (fun w => b (.inl ⟨_,w⟩))) e m v

theorem not_cancel (a : p ∉ T.trace) (b : q ∉ T.trace)
    (m : ((T.U 1 - p)*(T.U 1 - q)).re < 0)
    (v : 0 ≤ ((T.U 0 - q)*(T.U 0 - p)).re) :
    around T.U p + around T.U q ≠ 0 := by
  intro h
  have e := congrArg Circle.exp (eq_neg_of_add_eq_zero_left h)
  rw [inside_exp T.cu (fun k => a (.inl k)),Circle.exp_neg,
    inside_exp T.cu (fun k => b (.inl k)),inv_div] at e
  exact positive_ratio (sub_ne_zero.mpr (fun w => a (.inl ⟨_,w⟩)))
    (sub_ne_zero.mpr (fun w => a (.inl ⟨_,w⟩)))
    (sub_ne_zero.mpr (fun w => b (.inl ⟨_,w⟩)))
    (sub_ne_zero.mpr (fun w => b (.inl ⟨_,w⟩))) e m v

end SquarePeg.Mirror.Loop
