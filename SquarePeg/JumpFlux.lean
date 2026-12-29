import SquarePeg.TwoMotions
import SquarePeg.GapDeformation

/-! Read the initial circulation from the original two-corner jump. -/

noncomputable section
namespace SquarePeg.FluxBridge
open Set Grid DiagonalMeans Support AlignedIncidence GapDeformation
open scoped unitInterval

private theorem safe_change (f : I → ℂ) (c : Continuous f) (s : ∀ t, Safe (f t)) :
    Mirror.change f = cut 0 (bearing (f 1)) - cut 0 (bearing (f 0)) := by
  have nz (t) : f t ≠ 0 := by
    intro e
    have h := s t
    simp [Safe,e] at h
  have b := continuous_bearing c nz
  have v := cut_cont (S := univ) (t := fun _ : I => 0) continuousOn_const
    b.continuousOn (fun t _ => (s t).avoid)
  exact Mirror.Reads.eval ⟨continuous_iff_continuousOn_univ.mpr v,fun _ => exp_cut _ _⟩

theorem jump_flux (F : I × I → ℂ) (cf : Continuous F)
    (jump : Changes (fun u => bearing (F (u,0))) 0 1)
    (ends : ∀ u : I, u = 0 ∨ u = 1 → ∀ t, Safe (F (u,t)))
    (top : ∀ u, Safe (F (u,1))) : circulation F ≠ 0 := by
  obtain ⟨l,cl,el,ne⟩ := jump
  have all (t : I) : t ∈ Icc (0:I) 1 := ⟨unitInterval.nonneg t,unitInterval.le_one t⟩
  have bot : Mirror.Reads (fun t => F (t,0)) l := by
    refine ⟨continuous_iff_continuousOn_univ.mpr (cl.mono (fun t _ => all t)),fun t => el t (all t)⟩
  unfold circulation
  rw [safe_change _ (by fun_prop) (ends 1 (.inr rfl)),
    safe_change _ (by fun_prop) (ends 0 (.inl rfl)),
    safe_change _ (by fun_prop) top,bot.eval]
  intro h
  apply ne
  linarith

end SquarePeg.FluxBridge
