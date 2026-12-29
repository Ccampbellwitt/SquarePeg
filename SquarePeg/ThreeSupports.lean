import SquarePeg.ThreeMarks
import SquarePeg.RightAngleSupport

/-! Three supporting right angles imply a square, using the external winding input. -/
noncomputable section
namespace SquarePeg.Quadrant
open Set Real Support RelativePhase Exchange Slanted

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {a b c : Circle}

/-- The entire curve fits in a closed quadrant based at this mark.
The choice of frame may depend on the mark. -/
def CornerAt (γ : Circle → ℂ) (a : Circle) : Prop :=
  ∃ n : Circle, ∀ u : Circle, depth n (γ a) ≤ depth n (γ u) ∧ Y n (γ a) ≤ Y n (γ u)

/-- The only general topological input besides the defining function and
the embedding is nonliftability under square exclusion. -/
theorem square_of_three_supports (d : Defining γ ρ) (cg : Continuous γ)
    (inj : Function.Injective γ)
    (wind : ¬ HasCenteredSquare (range γ) → Essential ∅ (halfTest (phase γ ρ)))
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : CornerAt γ a) (hb : CornerAt γ b) (hc : CornerAt γ c) :
    HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨x,_,_,all⟩ := three_marks d cg inj miss (wind miss)
  obtain ⟨p,hp,_,_,hit⟩ := all a b c ab ac bc
  have avoid (u : Circle) (h : CornerAt γ u) : ¬ (p.1 = u ∨ p.2 = u) := by
    obtain ⟨n,s⟩ := h
    exact not_or.mpr ((RightAngleSupport.of_curve d s).exclude d (pathComponentIn_subset hp))
  exact hit.elim (avoid a ha) (fun h => h.elim (avoid b hb) (avoid c hc))

end SquarePeg.Quadrant
