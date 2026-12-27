import SquarePeg.TurnLabels

/-! # Interpreting a moving direction as an open line segment -/

noncomputable section
namespace SquarePeg.RayGeometry
open Set AlignedIncidence

/-- A ray pointing from v toward p meets the ray equation at v
precisely between the origin and p when neither endpoint is allowed. -/
theorem between {v p : ℂ} (nv : v ≠ 0) (ne : v ≠ p)
    (hv : v = (‖v‖:ℂ) * -(bearing (v-p) : ℂ)) :
    ∃ t ∈ Ioo (0:ℝ) 1, v = (t:ℂ) * p := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr nv
  have hp : 0 < ‖v-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have h : 0 < ‖v‖+‖v-p‖ := add_pos hv' hp
  have he : (‖v-p‖:ℂ) * (bearing (v-p) : ℂ) = v-p :=
    Complex.norm_mul_exp_arg_mul_I (v-p)
  refine ⟨‖v‖ / (‖v‖ + ‖v-p‖),⟨div_pos hv' h,(div_lt_one h).mpr
    (lt_add_of_pos_right _ hp)⟩,?_⟩
  rw [Complex.ofReal_div,div_mul_eq_mul_div]
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr h.ne')).mpr
  rw [Complex.ofReal_add]
  linear_combination (‖v-p‖:ℂ) * hv - (‖v‖:ℂ) * he

end SquarePeg.RayGeometry
end
