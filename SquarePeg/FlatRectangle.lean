import SquarePeg.InvariantFour
import Mathlib.Analysis.Convex.Segment

/-!
# A square from a rectangle on a monotone arc

A monotone projection is constant on each of the two oppositely
traversed long edges. The intermediate value theorem fills both edges,
so they may be shortened to the length of a short edge.
-/

noncomputable section
namespace SquarePeg.FlatRectangle
open Set Exchange

variable {γ : ℝ → ℂ} {a b d c : ℝ}

/-- Equality of the projected endpoints of a monotone arc puts the
entire straight segment in its image. -/
theorem flat_segment (hc : Continuous γ) {w : ℂ} (hw : w ≠ 0)
    (hmono : MonotoneOn (fun x => (w * γ x).re) (Icc a c))
    {p q : ℝ} (hp : a ≤ p) (hpq : p ≤ q) (hq : q ≤ c)
    (he : (w * γ p).re = (w * γ q).re) :
    segment ℝ (γ p) (γ q) ⊆ γ '' Icc p q := by
  intro z hz
  rw [segment_eq_image'] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  let f := fun x => (w * γ x).im
  have cf : Continuous f := by unfold f; fun_prop
  have hy : (w * (γ p + t • (γ q - γ p))).im ∈ uIcc (f p) (f q) := by
    rw [← segment_eq_uIcc, segment_eq_image']
    refine ⟨t, ht, ?_⟩
    rw [mul_add, mul_smul_comm, mul_sub, Complex.add_im, Complex.smul_im, Complex.sub_im]
  obtain ⟨r, hr, er⟩ := intermediate_value_uIcc cf.continuousOn hy
  rw [uIcc_of_le hpq] at hr
  have hrc : r ∈ Icc a c := ⟨hp.trans hr.1, hr.2.trans hq⟩
  have lo := hmono (show p ∈ Icc a c from ⟨hp,hpq.trans hq⟩) hrc hr.1
  have hi := hmono hrc (show q ∈ Icc a c from ⟨hp.trans hpq,hq⟩) hr.2
  refine ⟨r,hr,mul_left_cancel₀ hw (Complex.ext ?_ er)⟩
  rw [mul_add, mul_smul_comm, mul_sub, Complex.add_re, Complex.smul_re, Complex.sub_re,
    ← he, sub_self, smul_zero, add_zero]
  exact le_antisymm (hi.trans he.ge) lo

private theorem square_from_sides {S : Set ℂ} {X u v : ℂ}
    (h₀ : X ∈ S) (h₁ : X + u ∈ S) (h₂ : X + u + v ∈ S) (h₃ : X + v ∈ S)
    (hv : v ≠ 0) (he : ‖u‖ = ‖v‖)
    (hp : u.re * v.re + u.im * v.im = 0) : HasCenteredSquare S := by
  let p : InvariantFour.Four := ((X,X+u),(X+u+v,X+v))
  have gen : InvariantFour.Genuine S p := by
    refine ⟨h₀,h₁,h₂,h₃,?_,?_,?_⟩
    · change X + v + (X + u) = X + u + v + X
      ring
    · change X ≠ X + v
      simpa using hv
    · change X + u ≠ X + u + v
      simpa using hv
  have first : InvariantFour.firstDiag p = u + v := by
    change X + u + v - X = u + v
    ring
  have second : InvariantFour.secondDiag p = v - u := by
    change X + v - (X + u) = v - u
    ring
  apply InvariantFour.square_of_joint_zero gen
  · have he' := congrArg (fun r : ℝ => r ^ 2) he
    simp only [InvariantFour.dot, first, second, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.sq_norm, Complex.normSq_apply] at he' ⊢
    linarith only [he']
  · simp only [InvariantFour.imbalance, first, second, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    linarith only [hp]

theorem square (hc : Continuous γ) (hab : a < b) (hbd : b < d) (hdc : d < c)
    (hu : γ a ≠ γ b) (hv : γ b ≠ γ d) (hm : γ b + γ c = γ a + γ d)
    (hlen : ‖γ d - γ b‖ < ‖γ b - γ a‖)
    (hperp : (γ b - γ a).re * (γ d - γ b).re + (γ b - γ a).im * (γ d - γ b).im = 0)
    {w : ℂ} (hw : w ≠ 0)
    (hmono : MonotoneOn (fun x => (w * γ x).re) (Icc a c)) :
    HasCenteredSquare (range γ) := by
  have had := hab.le.trans hbd.le
  have hbc := hbd.le.trans hdc.le
  have hac := had.trans hdc.le
  have hab' : (w * γ a).re ≤ (w * γ b).re :=
    hmono ⟨le_rfl,hac⟩ ⟨hab.le,hbc⟩ hab.le
  have hdc' : (w * γ d).re ≤ (w * γ c).re :=
    hmono ⟨had,hdc.le⟩ ⟨hac,le_rfl⟩ hdc.le
  have hp := congrArg (fun z => (w * z).re) hm
  simp only [mul_add, Complex.add_re] at hp
  have ab := flat_segment hc hw hmono le_rfl hab.le hbc
    (by linarith only [hp,hab',hdc'])
  have dc := flat_segment hc hw hmono had hdc.le le_rfl
    (by linarith only [hp,hab',hdc'])
  let t := ‖γ d - γ b‖ / ‖γ b - γ a‖
  have hden := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
  have hnum := norm_pos_iff.mpr (sub_ne_zero.mpr hv.symm)
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨(div_pos hnum hden).le, ((div_lt_one hden).mpr hlen).le⟩
  let u := t • (γ b - γ a)
  let v := γ d - γ b
  have hca : γ a + v = γ c := by unfold v; linear_combination -hm
  have hdcvec : γ d - γ c = γ b - γ a := by linear_combination -hm
  have h₁ : γ a + u ∈ range γ := by
    apply image_subset_range γ (Icc a b)
    apply ab
    rw [segment_eq_image']
    exact ⟨t,ht,rfl⟩
  have h₂ : γ a + u + v ∈ range γ := by
    rw [add_right_comm, hca]
    apply image_subset_range γ (Icc d c)
    apply dc
    rw [segment_symm, segment_eq_image', hdcvec]
    exact ⟨t,ht,rfl⟩
  have h₃ : γ a + v ∈ range γ := hca.symm ▸ mem_range_self c
  apply square_from_sides (mem_range_self a) h₁ h₂ h₃ (sub_ne_zero.mpr hv.symm)
  · rw [show u = t • (γ b - γ a) from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact div_mul_cancel₀ _ hden.ne'
  · simp only [u, v, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linear_combination t * hperp

end SquarePeg.FlatRectangle
end
