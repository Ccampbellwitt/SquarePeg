import SquarePeg.PairedDepthsTip
import SquarePeg.ArcReturnThreeSupports

/-! # Strict support and positivity along the inward axis -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set Real AlignedIncidence
open scoped ComplexConjugate

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O : ℂ} {d e : Circle} {f g : ℝ → ℝ}

private theorem unit_mul (d : Circle) : conj (d:ℂ)*(d:ℂ)=1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe]
  simp

theorem strict_support (s : Setting γ ρ O) (r : Ray γ O d e) {Z : ℂ}
    (p : 0 < ρ Z) : 0 < depth d (γ e) Z := by
  let b : Circle := ⟨-(d:ℂ),mem_sphere_zero_iff_norm.mpr (by simp)⟩
  obtain ⟨w,hw⟩ := direction_hit s.cont s.positive s.bd p b
  have pos : 0 < ‖Z-γ w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun h => p.ne' ((s.bd _).mpr ⟨w,h.symm⟩)))
  have eq := Exchange.radial (Z-γ w)
  rw [hw] at eq
  change (‖Z-γ w‖:ℂ)* -(d:ℂ) = _ at eq
  have k : conj (d:ℂ)*(γ e-Z) = conj (d:ℂ)*(γ e-γ w) + (‖Z-γ w‖:ℂ) := by
    linear_combination conj (d:ℂ)*eq + (‖Z-γ w‖:ℂ)*unit_mul d
  unfold depth
  rw [k,Complex.add_re,Complex.ofReal_re]
  exact add_pos_of_nonneg_of_pos (r.support w) pos

theorem tip_height (_s : Setting γ ρ O) (r : Ray γ O d e) : height d O (γ e) = 0 := by
  have eq := Exchange.radial (γ e-O)
  rw [r.points] at eq
  unfold height
  rw [← eq,mul_left_comm,unit_mul,mul_one,Complex.ofReal_im]

theorem depth_local (d : Circle) (E : ℂ) (u v : ℝ) :
    depth d E (localPoint d E u v) = u := by
  rw [depth,localPoint,sub_sub_cancel,← mul_assoc,unit_mul,one_mul,coords_re]

theorem inner_axis (s : Setting γ ρ O) (r : Ray γ O d e) {u : ℝ}
    (pu : 0 < u) (lt : u < ‖γ e-O‖) : 0 < ρ (localPoint d (γ e) u 0) := by
  let R := ‖γ e-O‖
  have eq := Exchange.radial (γ e-O)
  rw [r.points] at eq
  have line : ∀ a : ℝ, localPoint d (γ e) a 0 - O = ((R-a : ℝ):ℂ)*(d:ℂ) := by
    intro a
    simp only [localPoint,coords,Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_sub]
    unfold R
    linear_combination -eq
  let F := fun a => ρ (localPoint d (γ e) a 0)
  have cf : Continuous F := by unfold F localPoint coords; apply s.sign.comp; fun_prop
  have endp : 0 < F R := by
    have h := line R
    rw [sub_self,Complex.ofReal_zero,zero_mul] at h
    unfold F
    rw [sub_eq_zero.mp h]
    exact s.inside
  apply lt_of_not_ge
  intro h
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc lt.le cf.continuousOn
    (show (0:ℝ) ∈ Icc (F u) (F R) from ⟨h,endp.le⟩)
  have al : a < R := lt_of_le_of_ne ha.2 (fun t => by rw [t] at ea; exact endp.ne' ea)
  have pa := sub_pos.mpr al
  obtain ⟨z,hz⟩ := (s.bd _).mp ea
  have b : bearing (γ z-O) = d := by
    rw [hz,line]
    apply Circle.ext
    apply mul_left_cancel₀ (show ((R-a:ℝ):ℂ) ≠ 0 by exact_mod_cast pa.ne')
    have k := Exchange.radial (((R-a:ℝ):ℂ)*(d:ℂ))
    rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg pa.le] at k
    exact k
  rw [r.unique z b] at hz
  have k := depth_local d (γ e) a 0
  rw [← hz,depth,sub_self,mul_zero,Complex.zero_re] at k
  exact (pu.trans_le ha.1).ne k

end SquarePeg.ArcReturn.PairedDepths.Localization
end
