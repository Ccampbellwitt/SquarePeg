import SquarePeg.ActionEscape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scalar test at a negative intersection

The two surfaces have equations v = ±c conj(m). Write u = c².
An additional angular term of twice the weight along m = conj(v)
balances the signed radius. On its zero level the remaining angular
derivative is strictly positive.
-/
noncomputable section
namespace SquarePeg.PegScale.Node
open Set Real Filter Topology

def density (u x : ℝ) : ℝ :=
  2*(1-u*x) / (1+u^2-2*u*x) - 1

theorem den_pos {u x : ℝ} (p : 0 ≤ u) (h : u < 1) (t : x ≤ 1) :
    0 < 1+u^2-2*u*x := by
  nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

theorem formula {u x : ℝ} (p : 0 ≤ u) (h : u < 1) (t : x ≤ 1) :
    density u x = (1-u^2)/(1+u^2-2*u*x) := by
  have d := (den_pos p h t).ne'
  unfold density
  field_simp
  ring

theorem density_pos {u x : ℝ} (p : 0 ≤ u) (h : u < 1) (t : x ≤ 1) :
    0 < density u x := by
  rw [formula p h t]
  exact div_pos (by nlinarith) (den_pos p h t)

/-- A lower barrier for a scalar quantity. -/
theorem decay {t : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t) (cf : ContinuousOn f (Icc 0 t))
    (df : ∀ s ∈ Ioo 0 t, ∃ d ≥ -f s, HasDerivAt f d s) :
    f 0 * exp (-t) ≤ f t := by
  let g := fun s => exp s * f s
  have k (x : ℝ) (hx : x ∈ interior (Icc 0 t)) :
      DifferentiableAt ℝ g x ∧ 0 ≤ deriv g x := by
    rw [interior_Icc] at hx
    obtain ⟨d,h,w⟩ := df x hx
    have l := (hasDerivAt_exp x).mul w
    refine ⟨l.differentiableAt,?_⟩
    unfold g
    rw [l.deriv]
    linarith [mul_le_mul_of_nonneg_left h (exp_pos x).le]
  have hg : MonotoneOn g (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (continuous_exp.continuousOn.mul cf)
      (fun x hx => (k x hx).1.differentiableWithinAt) (fun x hx => (k x hx).2)
  have e := hg (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [g,exp_zero,one_mul] at e
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos t),mul_comm]
  exact e

theorem no_hit {t : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t) (h0 : f 0 ≠ 0)
    (cf : ContinuousOn f (Icc 0 t)) (df : ∀ s ∈ Ioo 0 t, HasDerivAt f (-f s) s) :
    f t ≠ 0 := by
  rcases lt_or_gt_of_ne h0 with n|n
  · have k := decay ht cf.neg (fun s hs => ⟨_,le_rfl,(df s hs).neg⟩)
    exact (neg_pos.mp (lt_of_lt_of_le (mul_pos (neg_pos.mpr n) (exp_pos _)) k)).ne
  exact (lt_of_lt_of_le (mul_pos n (exp_pos _))
    (decay ht cf fun s hs => ⟨_,le_rfl,df s hs⟩)).ne'

theorem along_cone {u a t : ℝ} {f x : ℝ → ℝ}
    (pu : 0 ≤ u) (u1 : u < 1) (pa : 0 ≤ a) (ht : 0 ≤ t) (p : 0 < f 0)
    (cf : ContinuousOn f (Icc 0 t)) (xh : ∀ s ∈ Ioo 0 t, x s ≤ 1)
    (df : ∀ s ∈ Ioo 0 t, HasDerivAt f (-f s + a*density u (x s)) s) :
    0 < f t := by
  apply lt_of_lt_of_le (mul_pos p (exp_pos (-t)))
  refine decay ht cf (fun s hs => ⟨_,?_,df s hs⟩)
  exact le_add_of_nonneg_right (mul_nonneg pa (density_pos pu u1 (xh s hs)).le)

end SquarePeg.PegScale.Node
