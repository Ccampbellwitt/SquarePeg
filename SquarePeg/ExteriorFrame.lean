import SquarePeg.SupportContacts
import SquarePeg.SupportDepth

/-! ## A lateral gap viewed from the fixed support -/

noncomputable section
namespace SquarePeg.Support
open Set SideIndex AlignedIncidence
open scoped unitInterval

/-- In both orientations B is adjacent to P and M is opposite it. -/
def cornerB (rev : Bool) (P C : ℂ) := if rev then second C P else first P C
def cornerM (rev : Bool) (P C : ℂ) := if rev then first C P else second P C

/-- Keep the order of the signed coordinates from the original sweep. -/
def test (rev : Bool) (ρ : ℂ → ℝ) (P C : ℂ) :=
  if rev then probe ρ C P else probe ρ P C

/-- The outward normal n puts the curve in the strip of real depths
from −W to 0 relative to Q. The parameter of C is rescaled to [0,1]. -/
structure Frame (γ : Circle → ℂ) (ρ : ℂ → ℝ) (rev : Bool)
    (n : Circle) (Q : ℂ) (C : I → ℂ) (W : ℝ) : Prop where
  anchor : Q ∈ range γ
  cont : Continuous C
  inj : Function.Injective C
  mark : ∀ s, C s ∈ range γ
  strip : ∀ z, 0 ≤ ρ z → -W ≤ depth n (z - Q) ∧ depth n (z - Q) ≤ 0
  width : ∀ s, depth n (C s - Q) < 0
  left : depth n (C 0 - Q) = -W
  right : depth n (C 1 - Q) = -W
  interior : ∀ s ∈ Ioo (0 : I) 1, -W < depth n (C s - Q)
  change : Changes (fun s => bearing (test rev ρ Q (C s))) 0 1

end SquarePeg.Support
