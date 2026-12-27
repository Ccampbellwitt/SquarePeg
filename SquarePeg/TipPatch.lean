import SquarePeg.LocalProjectionSquare

/-! # A local criterion against connected collapse of rectangles -/

noncomputable section
namespace SquarePeg.TipPatch
open Set Real InvariantFour ShortRectangles PhysicalLevel

def Rects (γ : ℝ → ℂ) (t r : ℝ) : Set Four :=
  {q | ∃ a b d c : ℝ, t-r < a ∧ c < t+r ∧ OnArc γ a b d c ∧
    q = ((γ a,γ b),(γ d,γ c))}

/-- Any connected set of rectangles reaching a prescribed positive size
stays above a positive size depending only on that prescription. -/
def Barrier (γ : ℝ → ℂ) (t r : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
    ∀ S ⊆ Rects γ t r, IsConnected S → (∃ q ∈ S, δ ≤ side q) →
      ∀ q ∈ S, ε ≤ side q

def Straddles (γ : ℝ → ℂ) (t r : ℝ) : Prop :=
  ∀ a b d c, t-r < a → c < t+r → OnArc γ a b d c → a < t ∧ t < c

/-- A patch can have no long-side rectangles, or it can contain a
single exceptional parameter with a local barrier. -/
def Stops (γ : ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧ Straddles γ t r ∧ Barrier γ t r

end SquarePeg.TipPatch
end
