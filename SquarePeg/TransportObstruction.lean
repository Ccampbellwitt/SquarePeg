import SquarePeg.TransportTest
import SquarePeg.TransportRoutes

/-! One connected part of the four images blocks every detour in the chosen domain. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {d : ℝ}

open Exchange

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s : ℝ}

namespace UnitPair
variable (u : UnitPair A k b s d T)
include u

theorem closed : IsClosed (barrier A b s d) := by
  have l : Continuous (plus A.γ d b A.r) := probe_cont _ u.calibrated _ _
  have r : Continuous (minus A.γ d A.c s) := probe_cont _ u.calibrated _ _
  have c := ((isCompact_range l).union (isCompact_range r)).isClosed
  exact c.union (c.preimage (swap_cont _))

theorem avoids : 0 ∉ barrier A b s d := by
  have g : 0 ∉ wall A b s d := by
    obtain ⟨m,n⟩ := u.parents.both u.calibrated u.left u.right
    rintro (⟨x,e⟩|⟨x,e⟩)
    · exact m.nontrivial u.calibrated x (e.trans u.origin.symm)
    exact n.nontrivial u.calibrated x (e.trans u.origin.symm)
  rintro (a|a)
  · exact g a
  apply g
  change Mirror.swap A.R 0 ∈ wall A b s d at a
  simpa [Mirror.swap] using a

theorem blocks (miss : ¬ HasCenteredSquare (range A.γ)) (no : ¬ Both A k b s d)
    {B : Set ℂ} (h : Convex ℝ B) (c : IsCompact B) (p : 0 ∈ B) (q : Complex.I ∈ B) :
    ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧ K ⊆ B ∩ barrier A b s d ∧
      Blocks K B 0 Complex.I := by
  have e : Complex.I ∉ connectedComponentIn (barrier A b s d)ᶜ 0 := by
    intro a
    apply no
    apply u.join miss isPreconnected_connectedComponentIn a
      (mem_connectedComponentIn (show 0 ∈ (barrier A b s d)ᶜ from u.avoids))
    exact disjoint_left.mpr fun _ r t => connectedComponentIn_subset _ _ r t
  obtain ⟨f,cf,l,r,z⟩ := signed u.closed u.avoids e
  obtain ⟨K,g,i,j,v⟩ := restrict_sign h c p q cf l r
  exact ⟨K,g,i,fun x hx => ⟨(j x hx).1,z x (j x hx).2⟩,v⟩

end UnitPair

end SquarePeg.Transport
