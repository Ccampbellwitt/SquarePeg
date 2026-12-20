import SquarePeg.CommonSeparator

/-! Turn failure of a connected test into a genuine continuous sign separator. -/
noncomputable section
namespace SquarePeg.Transport
open Set
open scoped unitInterval

open Metric

theorem signed {A : Set ℂ} (k : IsClosed A) {p q : ℂ} (hp : p ∉ A)
    (e : q ∉ connectedComponentIn Aᶜ p) :
    ∃ f : ℂ → ℝ, Continuous f ∧ f p ≤ 0 ∧ 0 ≤ f q ∧ ∀ x, f x = 0 → x ∈ A := by
  let U := connectedComponentIn Aᶜ p
  have u : IsOpen U := k.isOpen_compl.connectedComponentIn
  have t : p ∈ U := mem_connectedComponentIn hp
  have m : q ∈ Uᶜ := e
  have r : U ⊆ Aᶜ := connectedComponentIn_subset _ _
  refine ⟨fun x => infDist x U - infDist x Uᶜ,
    (continuous_infDist_pt _).sub (continuous_infDist_pt _),
    sub_nonpos.mpr (by rw [infDist_zero_of_mem t]; exact infDist_nonneg),
    sub_nonneg.mpr (by rw [infDist_zero_of_mem m]; exact infDist_nonneg),?_⟩
  intro x hx
  have g := sub_eq_zero.mp hx
  have n : x ∉ U := by
    intro l
    have a := (u.isClosed_compl.notMem_iff_infDist_pos ⟨q,m⟩).mp
      (show x ∉ Uᶜ from fun b => b l)
    rw [← g,infDist_zero_of_mem l] at a
    exact lt_irrefl _ a
  have c : x ∈ closure U := (mem_closure_iff_infDist_zero ⟨p,t⟩).mpr
    (g.trans (infDist_zero_of_mem (show x ∈ Uᶜ from n)))
  by_contra v
  have b : IsPreconnected (insert x U) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset c subset_closure)
  exact n (b.subset_connectedComponentIn (mem_insert_of_mem _ t)
    (insert_subset v r) (mem_insert _ _))

end SquarePeg.Transport
