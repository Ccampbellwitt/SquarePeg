import SquarePeg.PairedDepthsEulerChain

/-!
# Euler bound for an induced cubical complex in three dimensions

Connectivity gives all differences of vertices as edge boundaries.
Exterior connectivity gives a cube filling for each closed collection
of squares via the lattice potential. Rank-nullity then bounds the
alternating cell count. Only rational vector spaces are needed.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Finset Module
namespace Cubical

variable {X : Finset Node}

private def pulse (X : Finset Node) (x : Node) : X → ℚ :=
  fun v => if v.1 = x then 1 else 0

private theorem step {x : Node} {i : Axis} (h : (x,i) ∈ edges X) :
    pulse X x - pulse X (x+dir i) ∈ LinearMap.range (edgeBoundary X) := by
  let f : edges X → ℚ := fun e => if e.1 = (x,i) then 1 else 0
  have e (j : Axis) (v : Node) :
      spread (edges X) f j v = if (v,j) = (x,i) then 1 else 0 := by
    by_cases k : (v,j) ∈ edges X
    · rw [spread,dif_pos k]
    rw [spread_out f v j k,if_neg (show (v,j) ≠ (x,i) by
      intro z
      rw [z] at k
      exact k h)]
  refine ⟨f,?_⟩
  funext v
  change divg (spread (edges X) f) v.1 = _
  simp only [divg,diff,e,Prod.mk.injEq,sub_eq_iff_eq_add,Pi.sub_apply,pulse]
  fin_cases i <;> simp

private theorem linked_diff (hi : Linked (X : Set Node)) (r v : X) :
    pulse X v.1 - pulse X r.1 ∈ LinearMap.range (edgeBoundary X) := by
  let S := LinearMap.range (edgeBoundary X)
  refine hi (fun x => pulse X x - pulse X r.1 ∈ S) ?_ r.1 r.2 v.1 v.2 ?_
  · intro x a i b
    have p := step (edges_iff.mpr ⟨a,b⟩)
    constructor
    · intro e
      simpa only [sub_sub_sub_cancel_left] using S.sub_mem e p
    · intro e
      simpa only [sub_add_sub_cancel] using S.add_mem p e
  · simp only [sub_self]
    exact S.zero_mem

private def total (X : Finset Node) : (X → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ v, f v
  map_add' := by simp [sum_add_distrib]
  map_smul' := by simp [mul_sum]

private theorem exact_vertices (hi : Linked (X : Set Node)) :
    LinearMap.ker (total X) ≤ LinearMap.range (edgeBoundary X) := by
  intro f h
  change ∑ v, f v = 0 at h
  by_cases ne : Nonempty X
  · obtain ⟨r⟩ := ne
    have eq : ∑ v : X, f v • (pulse X v.1 - pulse X r.1) = f := by
      simp only [smul_sub,sum_sub_distrib,← sum_smul,h,zero_smul,sub_zero]
      funext u
      simp [sum_apply,pulse,← Subtype.ext_iff]
    rw [← eq]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (linked_diff hi r v)
  · have : f = 0 := funext fun v => (ne ⟨v⟩).elim
    rw [this]
    exact Submodule.zero_mem _

theorem bound (hi : Linked (X : Set Node)) (lo : Linked (X : Set Node)ᶜ) :
    X.card + (faces X).card ≤ (edges X).card + (cubes X).card + 1 := by
  have a := (total X).finrank_range_add_finrank_ker
  have b := (edgeBoundary X).finrank_range_add_finrank_ker
  have c := (faceBoundary X).finrank_range_add_finrank_ker
  have u := Submodule.finrank_mono (exact_vertices hi)
  have v := Submodule.finrank_mono (chain X)
  have w := (Submodule.finrank_mono (exact_faces lo)).trans (cubeBoundary X).finrank_range_le
  have t := Submodule.finrank_le (LinearMap.range (total X))
  rw [finrank_self] at t
  simp only [finrank_pi,Fintype.card_coe] at a b c w
  omega

end Cubical

theorem euler_bound (X : Finset Node) (hi : Linked (X : Set Node)) (lo : Linked (X : Set Node)ᶜ) :
    euler X ≤ 1 := by
  have h := Cubical.bound hi lo
  rw [Cubical.euler_eq]
  omega

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
