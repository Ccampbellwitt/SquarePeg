import SquarePeg.MirrorChange

/-! Argument increments of differences after an isometry. -/
noncomputable section
namespace SquarePeg.Mirror
open Real Set AlignedIncidence Exchange
open scoped ComplexConjugate unitInterval

theorem bearing_mul {z w : ℂ} (p : z ≠ 0) (q : w ≠ 0) :
    bearing (z*w) = bearing z * bearing w := by
  apply Circle.ext
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (mul_ne_zero p q)))
  rw [radial,Circle.coe_mul,norm_mul,Complex.ofReal_mul,mul_mul_mul_comm,radial,radial]

variable {u : I → ℂ}

theorem Clear.neg (p : Clear u) : change (fun s => -u s) = change u := by
  obtain ⟨l,r⟩ := p.lift
  have a : Reads (fun s => -u s) (fun s => Complex.arg (-1) + l s) := by
    refine ⟨continuous_const.add r.1,fun s => ?_⟩
    rw [Circle.exp_add,r.2]
    change bearing (-1) * bearing (u s) = _
    rw [← bearing_mul (by simp) (p.2 s),neg_one_mul]
  rw [a.eval,r.eval]
  ring

theorem Clear.star (p : Clear u) : change (fun s => conj (u s)) = -change u := by
  obtain ⟨l,r⟩ := p.lift
  have a : Reads (fun s => conj (u s)) (fun s => -l s) := by
    refine ⟨r.1.neg,fun s => ?_⟩
    rw [Circle.exp_neg,r.2,bearing_conj (p.2 s)]
  rw [a.eval,r.eval]
  ring

theorem Clear.neg_star (p : Clear u) : change (fun s => -conj (u s)) = -change u := by
  have c : Clear (fun s => conj (u s)) :=
    ⟨Complex.continuous_conj.comp p.1,fun s => by simp [p.2 s]⟩
  exact c.neg.trans p.star

def around (u : I → ℂ) (q : ℂ) := change (fun s => u s - q)

theorem inside_exp {q : ℂ} (c : Continuous u) (e : q ∉ range u) :
    Circle.exp (around u q) = bearing (u 1 - q) / bearing (u 0 - q) :=
  Clear.exp (u := fun s => u s - q)
    ⟨c.sub continuous_const,fun s => sub_ne_zero.mpr fun h => e ⟨s,h⟩⟩

end SquarePeg.Mirror
