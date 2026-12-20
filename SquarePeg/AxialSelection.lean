import SquarePeg.AxialMarks

/-! The normal form follows from a single ordered selection.
No condition is required on the discarded geometric roots. -/
noncomputable section
namespace SquarePeg.Axial
open FreeGroup

variable {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
  {γ : ℝ → ℂ} {g : Chart γ T} {w : Row}

theorem Realizes.peak (a : Realizes g w) : Peak w := by
  obtain ⟨l,rfl,loc,ord⟩ := a
  intro x y z s i j k
  obtain ⟨p,sub,eq⟩ := List.sublist_map_iff.mp s
  obtain ⟨u,p,rfl,rfl,h⟩ := List.map_eq_cons_iff.mp eq.symm
  obtain ⟨v,p₂,rfl,rfl,h₂⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨r,p₃,rfl,rfl,h₃⟩ := List.map_eq_cons_iff.mp h₂
  have f := ord.sublist sub
  rw [List.pairwise_cons,List.pairwise_cons] at f
  exact no_peak (loc u (sub.subset (by simp))) (loc v (sub.subset (by simp)))
    (loc r (sub.subset (by simp))) i j k (f.1 _ (by simp)) (f.2.1 _ (by simp))

theorem selected_test (h : Walk 0 0 w) (a : Realizes g (reduce w))
    (t : credit w = 1) :
    ∃ k, reduce w = normal k ∧ Realizes g (normal k) ∧
      (ordered w ((normal k).map Prod.fst) = 1 ∨
       ordered w ((normal k).map Prod.fst) = -1) ∧
      score k 0 w = 1 ∧
      ∀ j : ℤ, ordered w [(j,true)] = if k = j then 1 else 0 := by
  obtain ⟨k,e⟩ := unit_case h a.peak t
  exact ⟨k,e,e ▸ a,by rw [← e]; exact h.test.2,middle_degree k e⟩

end SquarePeg.Axial
