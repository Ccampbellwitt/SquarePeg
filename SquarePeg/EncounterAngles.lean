import SquarePeg.EncounterSwitch
import SquarePeg.AlignedIncidence

/-!
# Two calibrated triangles with a common right vertex

Write z = (R-D)/(P-D) and w = (C-D)/(P'-D). Thus zw = 1/2.
Read a,b,c about 0,1,1 in the two normalized frames, in turns.
All three readings are on the same encounter space.
-/
noncomputable section
namespace SquarePeg.Encounter
open Real Set AlignedIncidence
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]

structure Readings (t : X → I) (z w : X → ℂ) where
  cz : Continuous z
  cw : Continuous w
  pair : ∀ x, z x * w x = 1/2
  miss : ∀ x, z x ≠ 1 ∧ w x ≠ 1
  a : X → ℝ
  b : X → ℝ
  c : X → ℝ
  ca : Continuous a
  cb : Continuous b
  cc : Continuous c
  la : ∀ x, Circle.exp (2*π*a x) = bearing (z x)
  lb : ∀ x, Circle.exp (2*π*b x) = bearing (z x-1)
  lc : ∀ x, Circle.exp (2*π*c x) = bearing (w x-1)
  lo : ∀ x, t x = 0 → a x = -1/8 ∧ b x = -3/8 ∧ c x = 3/8
  hi : ∀ x, t x = 1 → a x = 1/8 ∧ b x = 3/8 ∧ c x = -3/8

namespace Readings
variable {t : X → I} {z w : X → ℂ} (l : Readings t z w)

include l in
theorem nz (x) : z x ≠ 0 ∧ w x ≠ 0 := by
  have h := l.pair x
  constructor <;> intro e <;> simp [e] at h

include l in
theorem norm_pair (x) : ‖z x‖ * ‖w x‖ = 1/2 := by
  rw [← norm_mul,l.pair,norm_div,norm_one]
  norm_num

private theorem ray {p : ℂ} (ne : p ≠ 1) (eq : bearing (p-1) = 1) :
    ∃ u : ℝ, 1 < u ∧ p = u ∧ ‖p‖ = u := by
  have h : (‖p-1‖ : ℂ) * (bearing (p-1) : ℂ) = p-1 :=
    Complex.norm_mul_exp_arg_mul_I _
  rw [eq,Circle.coe_one,mul_one] at h
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have hu : p = ((1+‖p-1‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_add,Complex.ofReal_one,h]
    ring
  exact ⟨1+‖p-1‖,by linarith,hu,by rw [congrArg norm hu,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1+‖p-1‖)]⟩

theorem outer (x) {n : ℤ} (h : l.b x = n) :
    ∃ u : ℝ, 1 < u ∧ z x = u ∧ ‖z x‖ = u := by
  apply ray (l.miss x).1
  rw [← l.lb,h,Circle.exp_two_pi_mul_int]

theorem reverse_outer (x) {n : ℤ} (h : l.c x = n) :
    ∃ u : ℝ, 1 < u ∧ w x = u ∧ ‖w x‖ = u := by
  apply ray (l.miss x).2
  rw [← l.lc,h,Circle.exp_two_pi_mul_int]

theorem above (x) {n : ℤ} (h : l.b x = n) : 1 < ‖z x‖ := by
  obtain ⟨u,a,_,b⟩ := l.outer x h
  exact b.symm ▸ a

theorem below (x) {n : ℤ} (h : l.c x = n) : ‖z x‖ < 1/2 := by
  obtain ⟨u,a,_,b⟩ := l.reverse_outer x h
  rw [← l.norm_pair x,b]
  exact lt_mul_of_one_lt_right (norm_pos_iff.mpr (l.nz x).1) a

end Readings
end SquarePeg.Encounter
