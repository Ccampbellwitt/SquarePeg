import SquarePeg.ActionNode
import SquarePeg.NodeDynamics

/-!
# A finite-time test near the auxiliary disk

The lower bound for the last quantity is required only on x = 0, y ≥ 0.
The estimates hold in different coordinate charts along a trajectory.
Only three scalar functions need to extend to the endpoint.
-/
noncomputable section
namespace SquarePeg.PegScale.Node
open Set Real

theorem twice_decay {l t : ℝ} {f : ℝ → ℝ} (lt : l ≤ t) (cf : ContinuousOn f (Icc l t))
    (df : ∀ s ∈ Ioo l t, ∃ d ≥ -2*f s, HasDerivAt f d s) :
    exp (2*l)*f l ≤ exp (2*t)*f t := by
  let g := fun s => exp (2*s)*f s
  have cg : ContinuousOn g (Icc l t) := by
    exact (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul cf
  have h (s : ℝ) (hs : s ∈ interior (Icc l t)) :
      DifferentiableAt ℝ g s ∧ 0 ≤ deriv g s := by
    rw [interior_Icc] at hs
    obtain ⟨d,b,r⟩ := df s hs
    have u := ((hasDerivAt_id' s).const_mul 2).exp.mul r
    refine ⟨u.differentiableAt,?_⟩
    unfold g
    rw [u.deriv]
    nlinarith [mul_le_mul_of_nonneg_left b (exp_pos (2*s)).le]
  have hg : MonotoneOn g (Icc l t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc l t) cg
      (fun s hs => (h s hs).1.differentiableWithinAt) (fun s hs => (h s hs).2)
  exact hg (left_mem_Icc.mpr lt) (right_mem_Icc.mpr lt) lt

theorem final_zero {l t : ℝ} {y : ℝ → ℝ} (lt : l ≤ t) (cy : ContinuousOn y (Icc l t))
    (dy : ∀ s ∈ Ioo l t, ∃ d ≤ -y s, HasDerivAt y d s)
    (yt : y t = 0) : 0 ≤ y l := by
  let g := fun s => exp s*y s
  have h (s : ℝ) (hs : s ∈ interior (Icc l t)) :
      DifferentiableAt ℝ g s ∧ deriv g s ≤ 0 := by
    rw [interior_Icc] at hs
    obtain ⟨d,b,r⟩ := dy s hs
    have u := (hasDerivAt_exp s).mul r
    refine ⟨u.differentiableAt,?_⟩
    unfold g
    rw [u.deriv]
    linarith [mul_le_mul_of_nonneg_left b (exp_pos s).le]
  have hg : AntitoneOn g (Icc l t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc l t) (continuous_exp.continuousOn.mul cy)
      (fun s hs => (h s hs).1.differentiableWithinAt) (fun s hs => (h s hs).2)
  have u := hg (left_mem_Icc.mpr lt) (right_mem_Icc.mpr lt) lt
  simp only [g,yt,mul_zero] at u
  exact nonneg_of_mul_nonneg_right u (exp_pos _)

theorem forced_axis {l t : ℝ} {x : ℝ → ℝ} (lt : l ≤ t) (cx : ContinuousOn x (Icc l t))
    (dx : ∀ s ∈ Ioo l t, ∃ d, -x s ^ 2 ≤ x s * d ∧ HasDerivAt x d s)
    (xt : x t = 0) : x l = 0 := by
  have h := twice_decay (f := fun s => x s*x s) lt (cx.mul cx) (by
    intro s hs
    obtain ⟨d,hd,r⟩ := dx s hs
    exact ⟨_,by dsimp only; linarith,r.mul r⟩)
  dsimp only at h
  rw [xt, mul_zero, mul_zero, ← sq] at h
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h (exp_pos _)) (sq_nonneg _))

theorem disk_exclusion {l t : ℝ} {x y n : ℝ → ℝ} (lt : l ≤ t)
    (cx : ContinuousOn x (Icc l t)) (cy : ContinuousOn y (Icc l t))
    (cn : ContinuousOn n (Icc l t)) (pn : 0 < n l)
    (dx : ∀ s ∈ Ioo l t, ∃ d, -x s ^ 2 ≤ x s * d ∧ HasDerivAt x d s)
    (dy : ∀ s ∈ Ioo l t, ∃ d ≤ -y s, HasDerivAt y d s)
    (dn : ∀ s ∈ Ioo l t, x s = 0 → 0 ≤ y s → ∃ d ≥ -2*n s, HasDerivAt n d s)
    (xt : x t = 0) (yt : y t = 0) : 0 < n t := by
  have h := twice_decay lt cn (by
    intro s hs
    have j : Icc s t ⊆ Icc l t := Icc_subset_Icc hs.1.le le_rfl
    have e : Ioo s t ⊆ Ioo l t := Ioo_subset_Ioo hs.1.le le_rfl
    exact dn s hs
      (forced_axis hs.2.le (cx.mono j) (fun u hu => dx u (e hu)) xt)
      (final_zero hs.2.le (cy.mono j) (fun u hu => dy u (e hu)) yt))
  exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (exp_pos _) pn) h) (exp_pos _).le

end SquarePeg.PegScale.Node
