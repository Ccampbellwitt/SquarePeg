import SquarePeg.NodeBarrier
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A balanced cluster of symplectic planes

Use the same real coordinates as NodeDynamics. In complex notation a
plane has equation P + i d Q = 0. Its signed angular coefficient a
has the same sign as the slope d. Both signs are allowed here.

This calculation needs no Lagrangian plane. The cross product decays
exactly, so an approach to the vertex in finite time would have to be
in the zero level. On that level the total squared radius has a lower
differential bound. These statements concern a single chart.
-/
noncomputable section
namespace SquarePeg.PegScale.Node
open Finset Set

variable {ι : Type*} {F : Finset ι} {u v p q : ℝ} {d w : ι → ℝ}

structure Cluster (F : Finset ι) (u v p q : ℝ) (d w : ι → ℝ) where
  du : ℝ
  dv : ℝ
  dp : ℝ
  dq : ℝ
  base₁ : du = ∑ i ∈ F, w i * (q+d i*u)
  base₂ : dv = -∑ i ∈ F, w i * (p-d i*v)
  momentum₁ : dp = -p + ∑ i ∈ F, w i*d i*(p-d i*v)
  momentum₂ : dq = -q + ∑ i ∈ F, w i*d i*(q+d i*u)

namespace Cluster
variable (V : Cluster F u v p q d w)

theorem cross_rate :
    V.du*q + u*V.dq - V.dv*p - v*V.dp =
      -crossP u v p q + ∑ i ∈ F, w i * pole u v p q (d i) := by
  rw [V.base₁,V.base₂,V.momentum₁,V.momentum₂]
  have e : (∑ i ∈ F, w i * pole u v p q (d i)) =
      (∑ i ∈ F, w i * (q+d i*u))*q +
      u*(∑ i ∈ F, w i*d i*(q+d i*u)) +
      (∑ i ∈ F, w i * (p-d i*v))*p -
      v*(∑ i ∈ F, w i*d i*(p-d i*v)) := by
    simp only [sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold pole
    ring
  rw [e]
  unfold crossP
  ring

theorem radius_rate :
    u*V.du + v*V.dv + p*V.dp + q*V.dq =
      -normP p q + ∑ i ∈ F, w i *
        (d i * (normP u v + normP p q) + (1 + d i^2)*crossP u v p q) := by
  rw [V.base₁,V.base₂,V.momentum₁,V.momentum₂]
  have e : (∑ i ∈ F, w i *
       (d i * (normP u v + normP p q) + (1 + d i^2)*crossP u v p q)) =
      u*(∑ i ∈ F, w i * (q+d i*u)) -
      v*(∑ i ∈ F, w i * (p-d i*v)) +
      p*(∑ i ∈ F, w i*d i*(p-d i*v)) +
      q*(∑ i ∈ F, w i*d i*(q+d i*u)) := by
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold normP crossP
    ring
  rw [e]
  unfold normP
  ring

theorem balanced {a : ι → ℝ}
    (hp : ∀ i ∈ F, pole u v p q (d i) ≠ 0)
    (hw : ∀ i ∈ F, w i = weight u v p q (d i) (a i))
    (ha : ∑ i ∈ F, a i = 0) :
    V.du*q + u*V.dq - V.dv*p - v*V.dp = -crossP u v p q := by
  rw [V.cross_rate]
  have e : ∑ i ∈ F, w i * pole u v p q (d i) = ∑ i ∈ F, a i := by
    apply sum_congr rfl
    intro i hi
    rw [hw i hi,weight,div_mul_cancel₀ _ (hp i hi)]
  rw [e,ha,add_zero]

theorem radius_bound {a : ι → ℝ}
    (hw : ∀ i ∈ F, w i = weight u v p q (d i) (a i))
    (hs : ∀ i ∈ F, 0 ≤ a i*d i)
    (hy : crossP u v p q = 0) :
    -2*(normP u v + normP p q) ≤
      2*(u*V.du + v*V.dv + p*V.dp + q*V.dq) := by
  rw [V.radius_rate]
  have h1 : 0 ≤ normP u v := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : 0 ≤ normP p q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have e : 0 ≤ ∑ i ∈ F, w i *
      (d i * (normP u v + normP p q) + (1 + d i^2)*crossP u v p q) := by
    apply sum_nonneg
    intro i hi
    rw [hy, mul_zero,add_zero, ←mul_assoc,hw i hi,weight,div_mul_eq_mul_div]
    exact mul_nonneg (div_nonneg (hs i hi)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) (add_nonneg h1 h2)
  linarith

end Cluster

theorem balanced_exclusion {l t : ℝ} {y r : ℝ → ℝ} (lt : l ≤ t)
    (cy : ContinuousOn y (Icc l t)) (cr : ContinuousOn r (Icc l t))
    (pr : 0 < r l)
    (dy : ∀ s ∈ Ioo l t, HasDerivAt y (-y s) s)
    (dr : ∀ s ∈ Ioo l t, y s = 0 → ∃ d ≥ -2*r s, HasDerivAt r d s)
    (yt : y t = 0) : 0 < r t := by
  have h := twice_decay lt cr (by
    intro s hs
    have j : Icc s t ⊆ Icc l t := Icc_subset_Icc hs.1.le le_rfl
    have e : Ioo s t ⊆ Ioo l t := Ioo_subset_Ioo hs.1.le le_rfl
    have yp := final_zero hs.2.le (cy.mono j)
      (fun u hu => ⟨_,le_rfl,dy u (e hu)⟩) yt
    have yn := final_zero (y := fun u => -y u) hs.2.le (cy.neg.mono j)
      (fun u hu => ⟨_,le_rfl,(dy u (e hu)).neg⟩) (neg_eq_zero.mpr yt)
    exact dr s hs (le_antisymm (neg_nonneg.mp yn) yp))
  exact pos_of_mul_pos_right
    (lt_of_lt_of_le (mul_pos (Real.exp_pos _) pr) h) (Real.exp_pos _).le

end SquarePeg.PegScale.Node
