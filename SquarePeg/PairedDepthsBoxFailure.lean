import SquarePeg.PairedDepthsBoundarySum
import SquarePeg.PairedDepthsEuler

/-!
# A shortening obstruction on the top face of a scalar box

Without a failed positive shortening, all sufficiently fine grids in the
chosen ultrafilter have connected high set and connected complement.
The high set then has Euler characteristic at most one. But the two
end faces contribute one each and the selected top contributes zero.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Filter Set

theorem RegularBox.failure {U m : Vec → ℝ} {D : Vec → Vec}
    (reg : RegularBox U D) (sel : Selected D m)
    (rails : ∀ η : ℝ, 0 < η → ∃ b ∈ Ioo 0 (min η 1), Rail U b) : Failed U D := by
  by_contra neg
  obtain ⟨b,c,h⟩ := margins_of_not_failed reg sel rails neg
  obtain ⟨n,hi,lo,total⟩ := ((fine_high reg sel h).and
    ((fine_low reg h.pos).and (fine_total reg sel h))).exists
  have bound := euler_bound (high U n c) hi lo
  omega

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
