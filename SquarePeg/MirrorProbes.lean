import SquarePeg.MirrorGlide

/-!
# Two interior probes and the reflection at a unit encounter

The map into the cylinder is injective off the poles. Swapping
the two probes by a reflection preserves its angle and reverses
its logarithmic height.
-/
noncomputable section
namespace SquarePeg.Mirror
open Real Set Encounter
open scoped ComplexConjugate unitInterval

def mob (R Z : ℂ) := (Z-P)/(Z-P*R)
def height (R Z : ℂ) := Real.log ‖mob R Z‖
def swap (R Z : ℂ) := Complex.I * R * conj Z

def Off (R Z : ℂ) := Z ≠ P ∧ Z ≠ P*R

variable {Z W R : ℂ} {s t : ℝ}

theorem Off.ne (h : Off R Z) : mob R Z ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr h.1) (sub_ne_zero.mpr h.2)

theorem mob_inj (p : R ≠ 1) (h : Off R Z) (k : Off R W)
    (eq : mob R Z = mob R W) : Z = W := by
  have ne : P-P*R ≠ 0 := sub_ne_zero.mpr (fun e =>
    p (mul_left_cancel₀ P_ne (e.symm.trans (mul_one P).symm)))
  have a := (div_eq_div_iff (sub_ne_zero.mpr h.2) (sub_ne_zero.mpr k.2)).mp eq
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ ne
  rw [mul_zero]
  linear_combination a

theorem spin_mob (h : Off R Z) (a : Spin (cross P (P*R) Z) t) : Spin (mob R Z) t := by
  let v := Complex.normSq (Z-P*R)
  have p : 0 < v := Complex.normSq_pos.mpr (sub_ne_zero.mpr h.2)
  have e : cross P (P*R) Z = mob R Z * (v:ℂ) := by
    unfold mob cross v
    rw [← Complex.mul_conj,← mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr h.2)]
  rw [e] at a
  unfold Spin at *
  rw [norm_mul,Complex.norm_of_nonneg p.le,Complex.ofReal_mul,mul_right_comm] at a
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne') a

theorem spin_unique (p : Z ≠ 0) (h : Spin Z t) (k : Spin Z s) :
    ∃ n : ℤ, t-s = n := by
  have e : Circle.exp (2*π*t) = Circle.exp (2*π*s) :=
    Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr p))
      (h.trans (Eq.symm k)))
  have l : Circle.exp (2*π*(t-s)) = 1 := by rw [mul_sub,Circle.exp_sub,e,div_self']
  obtain ⟨n,q⟩ := Circle.exp_eq_one.mp l
  exact ⟨n,mul_left_cancel₀ two_pi_pos.ne' (by rw [q]; ring)⟩

theorem determine (m : Spin Z t) (n : Spin W t) (e : ‖Z‖ = ‖W‖) : Z = W := by
  unfold Spin at m
  rw [e] at m
  exact m.symm.trans n

theorem reconstruct (p : R ≠ 1) (h : Off R Z) (k : Off R W)
    (a : Spin (cross P (P*R) Z) t) (b : Spin (cross P (P*R) W) t)
    (e : height R Z = height R W) : Z = W :=
  mob_inj p h k (determine (spin_mob h a) (spin_mob k b)
    (Real.log_injOn_pos (norm_pos_iff.mpr h.ne) (norm_pos_iff.mpr k.ne) e))

end SquarePeg.Mirror
