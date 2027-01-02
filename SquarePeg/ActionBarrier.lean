import SquarePeg.ActionContract
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A comparison outside a cylinder

The scalar differential inequality is needed only where the moving
radius is above the prescribed threshold. It can fail on the entire
inner region, including every point on the axis.
-/
noncomputable section
namespace SquarePeg.PegScale
open Real Set Filter Topology

theorem barrier_bound {f : ℝ → ℝ} {H M t : ℝ} (t₀ : 0 ≤ t) (mp : 0 ≤ M)
    (cont : ContinuousOn f (Icc 0 t)) (start : f 0 ≤ H + M)
    (flow : ∀ s ∈ Ioo 0 t, H < f s → ∃ d ≤ H - f s, HasDerivAt f d s) :
    f t ≤ H + M * exp (-t) := by
  let g := fun s => exp s * (f s - H)
  have cg : ContinuousOn g (Icc 0 t) :=
    continuous_exp.continuousOn.mul (cont.sub continuousOn_const)
  have g0 : g 0 ≤ M := by simp [g]; linarith
  have gt : g t ≤ M := by
    by_contra! n
    have c : IsCompact (Icc 0 t ∩ g ⁻¹' Iic M) :=
      isCompact_Icc.of_isClosed_subset
        (cg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨r,⟨hr,w⟩,last⟩ := c.exists_isGreatest ⟨0,left_mem_Icc.mpr t₀,g0⟩
    change g r ≤ M at w
    have dg (x : ℝ) (hx : x ∈ interior (Icc r t)) :
        DifferentiableAt ℝ g x ∧ deriv g x ≤ 0 := by
      rw [interior_Icc] at hx
      have e : H < f x := by
        by_contra! y
        have v : g x ≤ M := (mul_nonpos_of_nonneg_of_nonpos (exp_pos x).le
          (sub_nonpos.mpr y)).trans mp
        exact (not_le_of_gt hx.1) (last (show x ∈ Icc 0 t ∩ g ⁻¹' Iic M from
          ⟨⟨hr.1.trans hx.1.le,hx.2.le⟩,v⟩))
      obtain ⟨d,le,hd⟩ := flow x ⟨hr.1.trans_lt hx.1,hx.2⟩ e
      have h := (hasDerivAt_exp x).mul (hd.sub_const H)
      refine ⟨h.differentiableAt,?_⟩
      unfold g
      rw [h.deriv]
      linarith [mul_le_mul_of_nonneg_left le (exp_pos x).le]
    have ar : AntitoneOn g (Icc r t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc r t) (cg.mono (Icc_subset_Icc hr.1 le_rfl))
        (fun x hx => (dg x hx).1.differentiableWithinAt) (fun x hx => (dg x hx).2)
    exact (not_le_of_gt n) ((ar (left_mem_Icc.mpr hr.2) (right_mem_Icc.mpr hr.2) hr.2).trans w)
  unfold g at gt
  rw [exp_neg,← div_eq_mul_inv,← sub_le_iff_le_add',le_div_iff₀ (exp_pos t),mul_comm]
  exact gt

end SquarePeg.PegScale
