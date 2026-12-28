import SquarePeg.PairedDepthsCells
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-! ## Indexing edges, squares and cubes by their lower vertices -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Finset Module
namespace Cubical

def edgeMask (i : Axis) : Finset Axis := {i}
def faceMask (i : Axis) : Finset Axis := univ.erase i

def layer (X : Finset Node) (m : Axis → Finset Axis) : Finset (Node × Axis) :=
  (X ×ˢ univ).filter (fun z => (z.1,m z.2) ∈ cellsOn X)

abbrev edges (X : Finset Node) := layer X edgeMask
abbrev faces (X : Finset Node) := layer X faceMask
def cubes (X : Finset Node) := X.filter fun x => (x,univ) ∈ cellsOn X

variable {X : Finset Node} {x : Node} {i : Axis}

theorem layer_iff (m : Axis → Finset Axis) :
    (x,i) ∈ layer X m ↔ (x,m i) ∈ cellsOn X := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_cellsOn.mp h _ (lower_corner _),mem_univ _⟩,h⟩

theorem cube_iff : x ∈ cubes X ↔ (x,univ) ∈ cellsOn X := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_cellsOn.mp h _ (lower_corner _),h⟩

theorem corner_step (x : Node) (i : Axis) : Corner (x,edgeMask i) (x+dir i) := by
  intro j
  by_cases h : j = i
  · subst j
    exact Or.inr ⟨mem_singleton_self _,by simp [dir]⟩
  · exact Or.inl (by simp [dir,h])

theorem edges_iff : (x,i) ∈ edges X ↔ x ∈ X ∧ x + dir i ∈ X := by
  rw [layer_iff,mem_cellsOn]
  refine ⟨fun h => ⟨h _ (lower_corner _),h _ (corner_step x i)⟩,?_⟩
  rintro ⟨a,b⟩ v hv
  have e (j) (hj : j ≠ i) : v j = x j :=
    (hv j).resolve_right (fun z => hj (mem_singleton.mp z.1))
  rcases hv i with l|r
  · have : v = x := funext fun j => by
      by_cases hj : j = i
      · subst j; exact l
      exact e j hj
    exact this.symm ▸ a
  · have : v = x+dir i := funext fun j => by
      by_cases hj : j = i
      · subst j; simpa [dir] using r.2
      simp [dir,hj,e j hj]
    rw [this]
    exact b

theorem faces_edges {j k : Axis} (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k)
    (h : (x,i) ∈ faces X) :
    (x,k) ∈ edges X ∧ (x+dir j,k) ∈ edges X := by
  have hf := mem_cellsOn.mp ((layer_iff _).mp h)
  rw [edges_iff, edges_iff]
  refine ⟨⟨hf _ (lower_corner _),hf _ ?_⟩,hf _ ?_,hf _ ?_⟩
  · intro l
    by_cases he : l = k
    · subst l; right; simp [faceMask,dir,hk]
    left; simp [dir,he]
  · intro l
    by_cases he : l = j
    · subst l; right; simp [faceMask,dir,hj]
    left; simp [dir,he]
  · intro l
    by_cases he : l = j
    · subst l; right; simp [faceMask,dir,hj,hjk]
    by_cases hf' : l = k
    · subst l; right; simp [faceMask,dir,hk,he]
    left; simp [dir,he,hf']

private theorem masks :
    (univ : Finset (Finset Axis)) =
    {∅,edgeMask 0,edgeMask 1,edgeMask 2,faceMask 0,faceMask 1,faceMask 2,univ} := by
  decide

private theorem only_lower (x : Node) (h : x ∈ X) : (x,∅) ∈ cellsOn X := by
  refine mem_cellsOn.mpr fun v hv => ?_
  have : v = x := funext fun i => (hv i).resolve_right (fun b => notMem_empty i b.1)
  rwa [this]

private theorem point_sum (x : Node) (h : x ∈ X) :
    (∑ m : Finset Axis, if (x,m) ∈ cellsOn X then weight (x,m) else 0) =
    1 - (∑ i : Axis, if (x,edgeMask i) ∈ cellsOn X then (1:ℤ) else 0) +
      (∑ i : Axis, if (x,faceMask i) ∈ cellsOn X then (1:ℤ) else 0) -
      (if (x,univ) ∈ cellsOn X then (1:ℤ) else 0) := by
  rw [masks]
  have e : (univ : Finset Axis) = {0,1,2} := by decide
  simp only [e]
  repeat rw [sum_insert (by decide)]
  simp only [sum_singleton, if_pos (only_lower x h),weight, card_empty, pow_zero,
    show (edgeMask 0).card = 1 by decide, show (edgeMask 1).card = 1 by decide,
    show (edgeMask 2).card = 1 by decide, show (faceMask 0).card = 2 by decide,
    show (faceMask 1).card = 2 by decide, show (faceMask 2).card = 2 by decide,
    show ({0,1,2} : Finset Axis).card = 3 by decide, pow_one, neg_one_sq,
    show (-1:ℤ)^3 = -1 by decide, show ∀ (P : Prop) [Decidable P], (if P then (-1:ℤ) else 0) = -(if P then 1 else 0) by intro P d; split <;> simp]
  ring

theorem euler_eq (X : Finset Node) :
    euler X = (X.card : ℤ) - (edges X).card + (faces X).card - (cubes X).card := by
  unfold euler
  have e : ∀ x ∈ X, (∑ m : Finset Axis, if (x,m) ∈ cellsOn X then weight (x,m) else 0) =
    _ := fun x h => point_sum x h
  conv_lhs => unfold cellsOn
  rw [sum_filter, sum_product]
  simp only [← mem_cellsOn]
  rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, sum_sub_distrib]
  simp only [edges,faces,layer,cubes,← sum_boole, sum_product,sum_const,nsmul_eq_mul,mul_one]
end Cubical
end SquarePeg.ArcReturn.PairedDepths.Lattice
end
