import SquarePeg.MirrorProbes

/-! The same physical reflection acts on both missing points. -/
noncomputable section
namespace SquarePeg.Mirror
open Real Set Encounter
open scoped ComplexConjugate

variable {R Z W : ℂ}

theorem factor_unit (u : ‖R‖ = 1) :
    (Complex.I * R) * conj (Complex.I * R) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_I,u]
  norm_num

theorem swap_twice (u : ‖R‖ = 1) (Z : ℂ) : swap R (swap R Z) = Z := by
  rw [swap,swap,map_mul,starRingEnd_self_apply,← mul_assoc,factor_unit u,one_mul]

theorem swap_C (R : ℂ) : swap R Complex.I = R := by
  rw [swap,Complex.conj_I]
  linear_combination -R * Complex.I_mul_I

theorem swap_P (R : ℂ) : swap R P = P*R := by
  simp only [swap,P,map_add,map_one,Complex.conj_I]
  linear_combination -R * Complex.I_mul_I

theorem swap_other (u : ‖R‖ = 1) : swap R (P*R) = P := by
  rw [← swap_P,swap_twice u]

theorem swap_off (u : ‖R‖ = 1) (h : Off R Z) : Off R (swap R Z) := by
  constructor
  · intro e
    have a := congrArg (swap R) e
    rw [swap_twice u,swap_P] at a
    exact h.2 a
  intro e
  have a := congrArg (swap R) e
  rw [swap_twice u,swap_other u] at a
  exact h.1 a

theorem first (u : ‖R‖ = 1) (Z : ℂ) :
    swap R Z - P = Complex.I * R * conj (Z - P*R) := by
  rw [map_sub,mul_sub,← swap,← swap,swap_other u]

theorem last (R Z : ℂ) :
    swap R Z - P*R = Complex.I * R * conj (Z - P) := by
  rw [map_sub,mul_sub,← swap,← swap,swap_P]

theorem swap_cross (u : ‖R‖ = 1) (Z : ℂ) :
    cross P (P*R) (swap R Z) = cross P (P*R) Z := by
  rw [cross,first u,last,map_mul,starRingEnd_self_apply,mul_mul_mul_comm,factor_unit u,
    one_mul,mul_comm]
  rfl

theorem swap_height (u : ‖R‖ = 1) (Z : ℂ) :
    height R (swap R Z) = -height R Z := by
  unfold height mob
  rw [first u,last]
  simp only [norm_div,norm_mul,Complex.norm_I,u,one_mul,RCLike.norm_conj]
  rw [← inv_div,Real.log_inv]

end SquarePeg.Mirror
