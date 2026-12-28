import SquarePeg.SlantedSelection
import SquarePeg.SlantedScale

/-! A common length scale and a common probe bound for a half-line of sweeps. -/
noncomputable section
namespace SquarePeg.Slanted
open Set Real Support Exchange RelativePhase SideIndex
open scoped unitInterval
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

theorem probe_margin (d : Defining γ ρ) (hγ : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ)) {ε : ℝ} (pos : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ a b, ε ≤ ‖γ b - γ a‖ → τ ≤ ‖probe ρ (γ a) (γ b)‖ := by
  let m := fun p : Circle × Circle =>
    ‖probe ρ (γ p.1) (γ p.2)‖ + max 0 (ε - ‖γ p.2 - γ p.1‖)
  have cr := d.cont
  have cm : Continuous m := by unfold m probe; fun_prop
  obtain ⟨p,_,lo⟩ := isCompact_univ.exists_isMinOn univ_nonempty cm.continuousOn
  refine ⟨m p,?_,fun a b h => ?_⟩
  · by_cases e : p.1 = p.2
    · simpa [m,e,pos.le] using add_pos_of_nonneg_of_pos
        (norm_nonneg (probe ρ (γ p.2) (γ p.2))) pos
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (d.nonzero miss inj e)) (le_max_left _ _)
  · have l : m p ≤ m (a,b) := lo (mem_univ _)
    simpa only [m,max_eq_left (sub_nonpos.mpr h),add_zero] using l

/-- No tilt or arc is given. The same constants work on every selected
closed gap for every sufficiently negative k. The winding input is explicit. -/
theorem uniform_selection (d : Defining γ ρ) (hγ : Continuous γ)
    (inj : Function.Injective γ) (miss : ¬ HasCenteredSquare (range γ))
    (ess : Essential ∅ (halfTest (phase γ ρ))) :
    ∃ k₀ ε τ : ℝ, k₀ < 0 ∧ 0 < ε ∧ 0 < τ ∧ ∀ k ≤ k₀,
      ∃ (f : I → Position) (x y : I), Gap k γ f x y ∧
        Changes (readPhase (phase γ ρ) ∘ f) x y ∧ InsideRoles γ ρ f x y ∧
        (∀ s ∈ Icc x y, ε ≤ ‖γ (f s).2.2 - γ (f s).2.1‖ ∧
          τ ≤ ‖probe ρ (γ (f s).2.1) (γ (f s).2.2)‖) ∧
        (∀ a ∈ Icc 0 (π/2), ∃ t ∈ Ioo x y, readPhase (phase γ ρ) (f t) = Circle.exp a) ∧
        ∃ t ∈ Ioo x y, BothInside γ ρ (f t) := by
  obtain ⟨k₀,ε,neg,pe,all⟩ := uniform_gap_scale hγ inj
  obtain ⟨τ,pt,margin⟩ := probe_margin d hγ inj miss pe
  refine ⟨k₀,ε,τ,neg,pe,pt,fun k hk => ?_⟩
  obtain ⟨sep,scale⟩ := all k hk
  obtain ⟨f,x,y,g,c,roles,inside⟩ := selection sep d hγ inj miss ess
  refine ⟨f,x,y,g,c,roles,?_,g.hit (d.phase_cont hγ inj miss) (fun _ hp => avoid sep d hp) c,
    inside⟩
  intro s hs
  have l := scale g s hs
  exact ⟨l,margin _ _ l⟩

end SquarePeg.Slanted
