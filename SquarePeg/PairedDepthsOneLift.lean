import SquarePeg.PairedDepthsGridTransfer
import SquarePeg.PairedDepthsSwitch

/-!
# Three contacts using only the outer angular lift

The inner chart is recovered at scale L/3. The failed smooth cuts
remain an explicit hypothesis.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g F G : ℝ → ℝ} {L T : ℝ}

/-- One outer corner lift and the failed smooth cuts suffice for
two positive exits and a negative placement on a common cutoff. -/
theorem three_at_cut_of_outer (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 6*T ≤ L) (fail : ∀ y ∈ Ioc 0 T, TopFailures f g F G y) :
    ∃ y ∈ Ioo 0 T, ∃ p q r : DepthTriple,
      CommonLevel f g y p ∧ CommonLevel f g y q ∧ CommonLevel f g y r ∧
      p ≠ q ∧ ExitOn f g F G p ∧ ExitOn f g F G q ∧
      0 < outerGap f g p ∧ 0 < outerGap f g q ∧ outerGap f g r < 0 := by
  obtain ⟨⟨wo⟩,⟨wi⟩⟩ :=
    transfer_corners (R := 2*T) w hf hg cf cg (by positivity) (by linarith only [tl])
  exact three_at_cut wo wi hf hg cf cg e j tp le_rfl fail

end SquarePeg.ArcReturn.PairedDepths
end
