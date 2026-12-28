import SquarePeg.PairedDepthsCells
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Tallying each elementary cell at its least vertex -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Finset

theorem owner_exists {X : Finset Node} (r : Node → ℕ) {p : Cell} (hp : p ∈ cellsOn X) :
    ∃ v ∈ X, Owns r v p := by
  classical
  let Y := X.filter (Corner p)
  have n : Y.Nonempty :=
    ⟨p.1,mem_filter.mpr ⟨mem_cellsOn.mp hp _ (lower_corner p),lower_corner p⟩⟩
  obtain ⟨v,hv,m⟩ := exists_min_image Y r n
  obtain ⟨vx,c⟩ := mem_filter.mp hv
  exact ⟨v,vx,c,fun w hw => m w (mem_filter.mpr ⟨mem_cellsOn.mp hp _ hw,hw⟩)⟩

theorem sum_count (X : Finset Node) (r : Node → ℕ) (ir : Set.InjOn r ↑X) :
    (∑ v ∈ X, count X r v) = euler X := by
  classical
  unfold count owned euler
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  obtain ⟨v,hv,vo⟩ := owner_exists r hp
  rw [sum_eq_single_of_mem v hv]
  · exact if_pos vo
  intro w hw ne
  exact if_neg (fun wo => ne (ir hw hv (le_antisymm (wo.2 v vo.1) (vo.2 w wo.1))))

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
