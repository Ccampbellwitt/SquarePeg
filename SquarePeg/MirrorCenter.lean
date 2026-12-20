import SquarePeg.MirrorJoint

/-! The circle through the two probes and the two ends of the cut. -/
noncomputable section
namespace SquarePeg.Mirror
open Real Set Encounter
open scoped ComplexConjugate unitInterval

def center (R : ℂ) : ℂ := ⟨1/2,R.re / (2 * (1-R.im))⟩
def radiusSq (R : ℂ) := Complex.normSq (Complex.I - center R)

theorem Reading.distinct_RC (v : Reading) : v.R ≠ Complex.I := by
  rw [← v.data.atR,← v.data.atC]
  exact v.inj _ _ v.data.rc v.data.short

theorem Reading.nonvertical (v : Reading) : v.R.im ≠ 1 := by
  intro h
  have t := v.unit
  have e := Complex.normSq_eq_norm_sq v.R
  rw [t,Complex.normSq_apply,h] at e
  exact v.distinct_RC (Complex.ext (by simp; nlinarith) (by simp [h]))

theorem Reading.fixed_center (v : Reading) : swap v.R (center v.R) = center v.R := by
  have h := Complex.normSq_eq_norm_sq v.R
  rw [v.unit,Complex.normSq_apply] at h
  have p : 1 - v.R.im ≠ 0 := sub_ne_zero.mpr v.nonvertical.symm
  apply Complex.ext <;> simp [swap,center,Complex.mul_re,Complex.mul_im] <;> field_simp
  all_goals nlinarith

theorem radius_pos (R : ℂ) : 0 < radiusSq R :=
  Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun e => by
    have k := congrArg Complex.re e
    norm_num [center] at k))

theorem Reading.reflect_dist (v : Reading) (Z : ℂ) :
    Complex.normSq (swap v.R Z - center v.R) = Complex.normSq (Z - center v.R) := by
  rw [show swap v.R Z - center v.R = swap v.R (Z-center v.R) by
    unfold swap; rw [map_sub,mul_sub,← swap,← swap,v.fixed_center]]
  rw [swap,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_conj,norm_mul,Complex.norm_I,v.unit,one_mul,one_mul]

theorem Reading.on_circle (v : Reading) :
    Complex.normSq (P - center v.R) = radiusSq v.R ∧
    Complex.normSq (P*v.R - center v.R) = radiusSq v.R ∧
    Complex.normSq (v.R - center v.R) = radiusSq v.R := by
  have h : Complex.normSq (P - center v.R) = radiusSq v.R := by
    norm_num [P,center,radiusSq,Complex.normSq_apply]
  refine ⟨h,?_,?_⟩
  · rw [← swap_P,v.reflect_dist,h]
  exact (show _ = _ from (congrArg (fun z => Complex.normSq (z-center v.R))
    (swap_C v.R).symm)).trans (v.reflect_dist Complex.I)

end SquarePeg.Mirror
