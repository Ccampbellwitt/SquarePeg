import SquarePeg.NestedPosition

/-! Four genuine triangles on one connected family, including every inner configuration. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange
variable {j o : Test} {K L : Set Plane} {p q : Plane} {b r c s l u : ℝ}

structure Quad (a : Sectors γ) (j o : Test) (e : ℝ) (p q x y : Plane) : Prop where
  farther : e * (base o q - base j p) > 0
  match_read : reading j a p = reading o a q
  match_low : base j p = base o x
  match_high : base j p = base o y
  lower : reading o a x < reading j a p
  higher : reading j a p < reading o a y

def All (a : Sectors γ) (j o : Test) (e : ℝ) (K L : Set Plane) :=
  ∃ S : Set (Four K L), Projects S ∧ ∀ w ∈ S,
    Quad a j o e w.1.val w.2.1.val w.2.2.1.val w.2.2.2.val

theorem all_matches (h : Protected j a K) (t : Protected o a L)
    (s : Shields (project j a d e K) (project o a d e L)) (n : e ≠ 0) :
    All a j o e K L := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp h.compact
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp h.connected
  letI : CompactSpace L := isCompact_iff_compactSpace.mp t.compact
  letI : ConnectedSpace L := isConnected_iff_connectedSpace.mp t.connected
  obtain ⟨S,k,i⟩ := s.profile
  refine ⟨S,k,fun x hx => ?_⟩
  have a := i x hx
  refine ⟨?_,a.exact_height,equal_base n a.left,equal_base n a.right,a.below,a.above⟩
  have v := a.far
  simp only [project] at v
  linarith

theorem Families.four {T : Set Triple} (f : Families a b r c s d e z l u K L)
    (v : Parents a T) (m : (b,c,d) ∈ T) (n : (r,s,d) ∈ T)
    (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ)) :
    All a Test.F Test.E e K L ∨ All a Test.E Test.F e L K := by
  have ne : e ≠ 0 := by rcases f.sign with rfl|rfl <;> norm_num
  exact (f.position v m n h miss).imp
    (fun s => all_matches f.first.1 f.second.1 s ne)
    (fun s => all_matches f.second.1 f.first.1 s ne)

end SquarePeg.Nested
