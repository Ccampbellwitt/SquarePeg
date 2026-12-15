import SquarePeg.ContactPasting

namespace SquarePeg.Exchange
open Set

variable {Z ι : Type*} [MetricSpace Z] [CompactSpace Z]

/-- The union of components meeting a fixed closed set is closed. -/
theorem component_meets_closed
    {F : Set Z} (hF : IsClosed F) :
    IsClosed {x : Z | (connectedComponent x ∩ F).Nonempty} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨V,hV,hxV,hsub⟩ := RelativePhase.clopen_neighborhood (x := x)
    hF.isOpen_compl (fun y hy hz => hx ⟨y,hy,hz⟩)
  refine ⟨V,?_,hV.isOpen,hxV⟩
  rintro y hy ⟨z,hz,hzi⟩
  exact hsub (hV.connectedComponent_subset hy hz) hzi

/-- A component meets an arbitrary family of closed sets if every finite
subfamily is met by a single component. -/
theorem component_hits (F : ι → Set Z) (hF : ∀ i, IsClosed (F i))
    (h : ∀ s : Finset ι, ∃ x : Z, ∀ i ∈ s, (connectedComponent x ∩ F i).Nonempty) :
    ∃ x : Z, ∀ i, (connectedComponent x ∩ F i).Nonempty := by
  let T := fun i => {x : Z | (connectedComponent x ∩ F i).Nonempty}
  have hc (i : ι) : IsClosed (T i) := component_meets_closed (hF i)
  have hf (s : Finset ι) : (univ ∩ ⋂ i ∈ s, T i).Nonempty := by
    obtain ⟨x,hx⟩ := h s
    exact ⟨x,mem_univ _,mem_iInter₂.mpr hx⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty T hc hf
  exact ⟨x,mem_iInter.mp hx⟩

end SquarePeg.Exchange
