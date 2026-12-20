import SquarePeg.NestedCompare
import SquarePeg.NestedDepth

/-! One outer right mark inside the inner wall span suffices for a midpoint. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange
variable {j o : Test} {K L : Set Plane} {p q : Plane} {b r c s l u : ℝ}

def Encloses (j o : Test) (a : Sectors γ) (K L : Set Plane) (d : ℝ) :=
  ∃ y ∈ L, base o y = d ∧
    (∃ v ∈ K, base j v = d ∧ reading j a v < leg o y) ∧
    (∃ v ∈ K, base j v = d ∧ leg o y < reading j a v)

theorem forced (h : Calibrated a) (g : Opposing j o) (ne : e ≠ 0)
    (i : Protected j a K) (v : Protected o a L)
    (s : Shields (project j a d e K) (project o a d e L))
    (w : Encloses j o a K L d) : Mid j o a K L := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp i.compact
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp i.connected
  letI : CompactSpace L := isCompact_iff_compactSpace.mp v.compact
  letI : ConnectedSpace L := isConnected_iff_connectedSpace.mp v.connected
  by_contra no
  obtain ⟨y,t,b,⟨x,hx,f,p⟩,⟨z,hz,u,q⟩⟩ := w
  apply s.no_reverse (rightMark_cont o d e L) (fun _ => rfl)
    (project_inj h g.product.1 ne i.actual) (right_avoid h g ne i.actual v.actual no) ⟨y,t⟩
  exact ⟨by simp [rightMark,b],⟨_,⟨⟨_,hz⟩,rfl⟩,by simp [project,u],q⟩,
    ⟨_,⟨⟨_,hx⟩,rfl⟩,by simp [project,f],p⟩⟩

end SquarePeg.Nested
