import SquarePeg.ObserverMarker

/-! Algebra of the ray marker on the actual opposite arc.
The signed ray-crossing winding identity and its geometric degree
realization are paper hypotheses, not assertions about arbitrary
Jordan curves made in this file. -/
namespace SquarePeg.RayMarker

theorem positive_ray {nA nB nC qA qB qC : ℤ} :
    (1+nA-qA)+qA = nA+1 ∧
    (nB-qB)+qB = nB ∧ (nC-qC)+qC = nC := by
  omega

theorem reverse_ray {nA nB nC qA qB qC : ℤ} :
    -(1-(nA-qA))+qA = nA-1 ∧
    -(qB-nB)+qB = nB ∧ -(qC-nC)+qC = nC := by
  omega

/-- At least one positive ray has odd marker degree in the
positive-order class, independently of the predicted sign. -/
theorem positive_odd {nA nB nC : ℤ} (h : nA+nB+nC=0) :
    (nA+1)%2=1 ∨ nB%2=1 ∨ nC%2=1 := by
  omega

/-- The reverse class has an odd negative-ray mark.
These are extensions behind the true observer, not square contacts. -/
theorem reverse_negative_odd {nA nB nC : ℤ} (h : nA+nB+nC=1) :
    (-nA)%2=1 ∨ (-nB)%2=1 ∨ (-nC)%2=1 := by
  omega

theorem reverse_positive_zero {nA nB nC : ℤ} :
    (nA-1=0 ∧ nB=0 ∧ nC=0) ↔ (nA=1 ∧ nB=0 ∧ nC=0) := by
  omega

/-- Common physical orientation, with segment and extension
counts not allowed to use different fiber directions. -/
theorem kite_charge {i e : ℤ} (hi : i = -1) (he : e=1) :
    i*(-1)=1 ∧ e*(-1) = -1 := by
  omega

end SquarePeg.RayMarker
