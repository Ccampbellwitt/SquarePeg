import SquarePeg.ArcSeparation

namespace SquarePeg.Exchange

open Set

/-- A closed strip traversed by a compact connected space has a component
meeting both boundary levels. -/
theorem strip_crossing {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) {l r : ℝ} (hlt : l < r) (a b : X)
    (ha : f a ≤ l) (hb : r ≤ f b) :
    ∃ S : Set X, IsCompact S ∧ IsConnected S ∧ (∃ x ∈ S, f x = l) ∧
      (∃ x ∈ S, f x = r) ∧ ∀ x ∈ S, f x ∈ Set.Icc l r := by
  let Z := f ⁻¹' Icc l r
  have hz : IsClosed Z := isClosed_Icc.preimage hf
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hz.isCompact
  let L := {x : Z | f x = l}
  let R := {x : Z | f x = r}
  have hl : IsClosed L := isClosed_eq (hf.comp continuous_subtype_val) continuous_const
  have hr : IsClosed R := isClosed_eq (hf.comp continuous_subtype_val) continuous_const
  by_cases h : ∀ x ∈ L, Disjoint (connectedComponent x) R
  · obtain ⟨V,hv,hL,hR⟩ := (OuterArc.clopen_separation_iff hl hr).mpr h
    let A := {x | f x ≤ l} ∪ Subtype.val '' V
    let B := {x | r ≤ f x} ∪ Subtype.val '' Vᶜ
    have hc : IsClosed A := (isClosed_le hf continuous_const).union
      (hv.isClosed.isCompact.image continuous_subtype_val).isClosed
    have hd : IsClosed B := (isClosed_le continuous_const hf).union
      (hv.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
    have hdis : Disjoint A B := by
      apply disjoint_left.mpr
      rintro x (hx | ⟨y,hy,rfl⟩) (hx' | ⟨z,hz',he⟩)
      · exact not_le_of_gt hlt (le_trans hx' hx)
      · subst x
        exact hz' (hL (le_antisymm hx z.property.1))
      · exact disjoint_left.mp hR hy (le_antisymm y.property.2 hx')
      · exact hz' ((Subtype.ext he : z = y).symm ▸ hy)
    have heq : Aᶜ = B := by
      ext x
      constructor
      · intro hx
        by_cases hu : r ≤ f x
        · exact Or.inl hu
        have hlo : l ≤ f x := le_of_not_ge fun h => hx (Or.inl h)
        exact Or.inr ⟨⟨x,hlo,le_of_not_ge hu⟩,fun h => hx (Or.inr ⟨_,h,rfl⟩),rfl⟩
      · exact fun h hx => disjoint_left.mp hdis hx h
    have hcl : IsClopen A := ⟨hc,isClosed_compl_iff.mp (heq.symm ▸ hd)⟩
    have he : A = univ := hcl.eq_univ ⟨a,Or.inl ha⟩
    exact (disjoint_left.mp hdis (show b ∈ A by rw [he]; exact mem_univ _) (Or.inl hb)).elim
  · push_neg at h
    obtain ⟨x,hx,hn⟩ := h
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hn
    refine ⟨Subtype.val '' connectedComponent x,
      isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
      ⟨x,⟨x,mem_connectedComponent,rfl⟩,hx⟩, ⟨y,⟨y,hy,rfl⟩,hy'⟩, ?_⟩
    rintro _ ⟨z,_,rfl⟩
    exact z.property

end SquarePeg.Exchange
