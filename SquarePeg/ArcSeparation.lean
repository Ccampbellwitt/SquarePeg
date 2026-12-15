import SquarePeg.ContactPasting

/-! Separation of closed sets by clopen neighborhoods in compact metric spaces. -/

namespace SquarePeg.OuterArc

open Set

variable {X : Type*} [MetricSpace X] [CompactSpace X] {L R : Set X}

/-- A clopen separator exists exactly when no component meeting the left
set meets the right set. Disjointness follows from either condition. -/
theorem clopen_separation_iff (hL : IsClosed L) (hR : IsClosed R) :
    (∃ V : Set X, IsClopen V ∧ L ⊆ V ∧ Disjoint V R) ↔
      ∀ x ∈ L, Disjoint (connectedComponent x) R := by
  constructor
  · rintro ⟨V,hV,hLV,hVR⟩ x hx
    refine hVR.mono_left ?_
    rw [connectedComponent_eq_iInter_isClopen]
    exact iInter_subset (fun U : {S : Set X // IsClopen S ∧ x ∈ S} => U.val)
      ⟨V,hV,hLV hx⟩
  · intro h
    let P := fun S : Set X => ∃ V : Set X, IsClopen V ∧ S ⊆ V ∧ Disjoint V R
    apply hL.isCompact.induction_on (p := P)
    · exact ⟨∅,isClopen_empty,Subset.rfl,(disjoint_empty R).symm⟩
    · rintro S T hST ⟨V,hV,hT,hd⟩
      exact ⟨V,hV,hST.trans hT,hd⟩
    · rintro S T ⟨V,hV,hS,hv⟩ ⟨U,hU,hT,hu⟩
      exact ⟨V ∪ U,hV.union hU,union_subset_union hS hT,disjoint_union_left.mpr ⟨hv,hu⟩⟩
    · intro x hx
      obtain ⟨V,hV,hxV,hsub⟩ := RelativePhase.clopen_neighborhood (x := x)
        hR.isOpen_compl (fun _ hy => fun hz => Set.disjoint_left.mp (h x hx) hy hz)
      exact ⟨V,mem_nhdsWithin_of_mem_nhds (hV.isOpen.mem_nhds hxV),
        V,hV,Subset.rfl,Set.disjoint_left.mpr (fun _ hy hz => hsub hy hz)⟩

end SquarePeg.OuterArc
