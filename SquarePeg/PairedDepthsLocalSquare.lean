import SquarePeg.PairedDepthsOscillation
import SquarePeg.PairedDepthsOuterIndex

/-!
# A square, a zero index, or oscillation on each arm

The graph hypotheses concern actual boundary points. A nonzero index
still needs to be supplied or obtained by a global localization argument.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set AlignedIncidence Exchange

variable {f g : ℝ → ℝ} {L : ℝ} {Γ : Set ℂ} {o d : ℂ}

theorem square_of_outer_zero (nd : d ≠ 0)
    (upper : ∀ y ∈ Ioc 0 L, o+d*coords y (g y) ∈ Γ)
    (lower : ∀ y ∈ Ioc 0 L, o+d*coords y (-f y) ∈ Γ)
    (hf : InCone f) (hg : InCone g) {s t : ℝ} (c : (s,t) ∈ chart L)
    (zero : outerVector f g s t = 0) : HasCenteredSquare Γ := by
  have l : leftChange f s t (f s+g t) = 0 := by
    simpa only [outerVector,changes,coords_re,Complex.zero_re] using congrArg Complex.re zero
  have r : rightChange g s t (f s+g t) = 0 := by
    simpa only [outerVector,changes,coords_im,Complex.zero_im] using congrArg Complex.im zero
  have p := chart_positive hf hg c
  apply graph_square nd upper lower c.1.2 c.2.1.2 p (genuine_negative hf hg p l.le r.le) rfl _ l
  unfold leftChange at l
  unfold rightChange at r
  linarith only [l,r]

theorem square_or_index_or_oscillation (nd : d ≠ 0)
    (upper : ∀ y ∈ Ioc 0 L, o+d*coords y (g y) ∈ Γ)
    (lower : ∀ y ∈ Ioc 0 L, o+d*coords y (-f y) ∈ Γ)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (lp : 0 < L) :
    HasCenteredSquare Γ ∨ Nonempty (IndexedLift (outerVector f g) L 0) ∨
      (Nonempty (IndexedLift (outerVector f g) L 1) ∧
        ∀ S > 0, ArmOscillation f S ∧ ArmOscillation g S) := by
  by_cases sq : HasCenteredSquare Γ
  · exact .inl sq
  right
  have nz : ∀ p ∈ chart L, outerVector f g p.1 p.2 ≠ 0 :=
    fun _ hp z => sq (square_of_outer_zero nd upper lower hf hg hp z)
  rcases outer_dichotomy hf hg cf cg lp nz with z|one
  · exact .inl z
  obtain ⟨w⟩ := one
  exact .inr ⟨⟨w⟩,both_arms_oscillate (w.corner zero_lt_one) hf hg cf cg lp⟩

end SquarePeg.ArcReturn.PairedDepths
end
