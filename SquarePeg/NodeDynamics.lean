import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A Lagrangian plane and two symplectic branches

Write the base coordinate as u + iv and the momentum as p + iq.
The Lagrangian plane is the zero section. The ordinary planes are
p + iq + id(u + iv) = 0 for two distinct d > 0. We use the form
dp ∧ du + dq ∧ dv. The radial logarithm may have any coefficient k.
-/
noncomputable section
namespace SquarePeg.PegScale.Node

def normP (p q : ℝ) := p^2+q^2
def dotP (u v p q : ℝ) := u*p+v*q
def crossP (u v p q : ℝ) := u*q-v*p
def pole (u v p q d : ℝ) := (p-d*v)^2+(q+d*u)^2
def weight (u v p q d a : ℝ) := a / pole u v p q d

theorem nonneg_weight {u v p q d a : ℝ} (ha : 0 ≤ a) :
    0 ≤ weight u v p q d a :=
  div_nonneg ha (add_nonneg (sq_nonneg _) (sq_nonneg _))

structure Rates (u v p q b k d e w z : ℝ) where
  du : ℝ
  dv : ℝ
  dp : ℝ
  dq : ℝ
  base₁ : du = (k*p-b*q)/normP p q + w*(q+d*u)+z*(q+e*u)
  base₂ : dv = (k*q+b*p)/normP p q - w*(p-d*v)-z*(p-e*v)
  momentum₁ : dp = -p + w*d*(p-d*v) + z*e*(p-e*v)
  momentum₂ : dq = -q + w*d*(q+d*u) + z*e*(q+e*u)

namespace Rates
variable {u v p q b k d e w z : ℝ} (V : Rates u v p q b k d e w z)

theorem dot_rate (hp : normP p q ≠ 0) :
    V.du*p + u*V.dp + V.dv*q + v*V.dq =
    -dotP u v p q + k + 2*(w*d+z*e)*dotP u v p q := by
  rw [V.base₁,V.base₂,V.momentum₁,V.momentum₂]
  unfold dotP
  field_simp
  unfold normP
  ring

theorem cross_rate (hp : normP p q ≠ 0) :
    V.du*q + u*V.dq - V.dv*p - v*V.dp =
    -crossP u v p q - b + w*pole u v p q d + z*pole u v p q e := by
  rw [V.base₁,V.base₂,V.momentum₁,V.momentum₂]
  unfold crossP pole
  field_simp
  unfold normP
  ring

theorem normal_rate :
    p*V.dp+q*V.dq = -normP p q +
      w*d*(normP p q+d*crossP u v p q) +
      z*e*(normP p q+e*crossP u v p q) := by
  rw [V.momentum₁,V.momentum₂]
  unfold normP crossP
  ring

theorem lower_bound (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hy : 0 ≤ crossP u v p q) :
    -normP p q ≤ p*V.dp+q*V.dq := by
  rw [V.normal_rate]
  have h : 0 ≤ normP p q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hw hd) (add_nonneg h (mul_nonneg hd hy))))
    (mul_nonneg (mul_nonneg hz he) (add_nonneg h (mul_nonneg he hy)))

theorem drift {a f : ℝ} (hp : normP p q ≠ 0)
    (pd : pole u v p q d ≠ 0) (pe : pole u v p q e ≠ 0)
    (dw : w = weight u v p q d a) (ez : z = weight u v p q e f) :
    V.du*q + u*V.dq - V.dv*p - v*V.dp = -crossP u v p q - (b-(a+f)) := by
  rw [V.cross_rate hp,dw,ez]
  unfold weight
  rw [div_mul_cancel₀ _ pd,div_mul_cancel₀ _ pe]
  ring

end Rates
end SquarePeg.PegScale.Node
