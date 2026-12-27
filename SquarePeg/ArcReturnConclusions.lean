import SquarePeg.ArcReturnTraceInterval
import SquarePeg.ArcReturnHullTest
import SquarePeg.ArcReturnAltWindow
import SquarePeg.ArcReturnLeak

noncomputable section
namespace SquarePeg.ArcReturn
open Set
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

def TraceBlock (γ : Circle → ℂ) (ρ : ℂ → ℝ) (b : Bool) :=
  ∃ (r e : ℝ) (f g : ℝ → ℝ), 0 < r ∧ 0 < e ∧ VerticalTrace γ ρ b r f g ∧
    ¬ ExchangeInterval f g e ∧ ¬ ExchangeInterval g f e

theorem square_of_no_exchange (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) → RelativePhase.Essential ∅ (test γ ρ (1/2)))
    (s : SplitSlab γ) (left : TraceBlock γ ρ true) (right : TraceBlock γ ρ false) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨b,h⟩ := balanced_end c inj cr pos bd miss (wrap miss) s
  have w : TraceBlock γ ρ b := by cases b <;> assumption
  obtain ⟨r,e,f,g,rp,ep,tr,n1,n2⟩ := w
  exact (h.exchanges c inj cr pos bd miss s rp tr e ep).elim n1 n2

end SquarePeg.ArcReturn
