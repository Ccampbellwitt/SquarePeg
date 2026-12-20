import SquarePeg.TransportContinuity
import SquarePeg.JumpMark
import SquarePeg.MirrorArcs

/-! Compare signs on the two open wings by reading one direction along a reversed path. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {W : I → ℂ} {d z : ℝ}

def Measures (Z : I → ℂ) (r : I → ℝ) : Prop :=
  Continuous r ∧ ∃ b : Circle, ∀ t, Circle.exp (2*π*r t) = bearing (Z t) / b

theorem Measures.equal {Y Z : I → ℂ} {r s : I → ℝ} {w : ℂ}
    (m : Measures Z r) (n : Measures Y s) (k : w ≠ 0)
    (e : ∀ t, Y t = w * Z t) (p : ∀ t, Z t ≠ 0) :
    r 1 - r 0 = s 1 - s 0 := by
  obtain ⟨c,b,v⟩ := m
  obtain ⟨j,a,u⟩ := n
  let f := fun t => 2*π*r t - 2*π*s t
  have h : Continuous f :=
    (continuous_const.mul c).sub (continuous_const.mul j)
  have eq (t) : Circle.exp (f t) = Circle.exp (f 0) := by
    have l (x) : Circle.exp (f x) = (1/b)/(bearing w/a) := by
      rw [show f x = 2*π*r x - 2*π*s x from rfl,Circle.exp_sub,v,u,e,bearing_mul k (p x)]
      rw [div_div_div_comm,div_div_div_comm (1 : Circle)]
      simp [div_eq_mul_inv,mul_inv_rev,← mul_assoc]
    exact (l t).trans (l 0).symm
  have v := same_shift h (continuous_const (y := f 0)) eq 1 0
  apply mul_left_cancel₀ two_pi_pos.ne'
  unfold f at v
  linarith

theorem aligned {X Y : ℂ} :
    -Complex.I*Y - X = Complex.I*(Complex.I*X-Y) := by
  linear_combination -X*Complex.I_mul_I

end SquarePeg.Transport
