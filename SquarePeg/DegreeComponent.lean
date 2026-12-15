import SquarePeg.ContactPasting

/-!
# Components detected by an additive index

An index assigned to clopen parts of a compact solution space may
cancel on large neighborhoods. A component detected at every resolution
still exists, and meets every closed set detecting nonzero index.
-/

namespace SquarePeg.LocalDegree

open Set

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable {R : Type*} [AddZeroClass R] (d : Set X → R)

/-- A clopen piece is null if even its subpieces have zero index. -/
def Null (S : Set X) := ∀ V, IsClopen V → V ⊆ S → d V = 0

/-- One component can be approached inside every open neighborhood
by a clopen piece of nonzero index. This holds for integer indices
as well as mod-two counts. -/
theorem detected_component (h0 : d ∅ = 0) (ht : d univ ≠ 0)
    (add : ∀ V W, IsClopen V → IsClopen W → Disjoint V W → d (V ∪ W) = d V + d W) :
    ∃ x : X, ∀ U, IsOpen U → connectedComponent x ⊆ U →
      ∃ V, IsClopen V ∧ V ⊆ U ∧ d V ≠ 0 := by
  by_contra! h
  let P := fun S : Set X => ∃ T, IsClopen T ∧ S ⊆ T ∧ Null d T
  have hh : P univ := by
    apply (show IsCompact (univ : Set X) from isCompact_univ).induction_on (p := P)
    · exact ⟨∅,isClopen_empty,Subset.rfl,fun V _ hv => by
        rw [Set.eq_empty_of_subset_empty hv,h0]⟩
    · rintro S T hs ⟨U,ho,hu,hz⟩
      exact ⟨U,ho,hs.trans hu,hz⟩
    · rintro S T ⟨U,ho,hu,hz⟩ ⟨V,hv,hw,he⟩
      refine ⟨U ∪ V,ho.union hv,union_subset_union hu hw,?_⟩
      intro A ha hsub
      have hd : Disjoint (A ∩ U) (A \ U) :=
        disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
      have eq := add _ _ (ha.inter ho) (ha.diff ho) hd
      rwa [inter_union_diff,hz _ (ha.inter ho) inter_subset_right,
        he _ (ha.diff ho) (diff_subset_iff.mpr hsub),add_zero] at eq
    · intro x _
      obtain ⟨U,hu,hs,hz⟩ := h x
      obtain ⟨V,hv,hx,hsub⟩ := RelativePhase.clopen_neighborhood hu hs
      exact ⟨V,mem_nhdsWithin_of_mem_nhds (hv.isOpen.mem_nhds hx),V,hv,
        Subset.rfl,fun A ha hA => hz A ha (hA.trans hsub)⟩
  obtain ⟨T,_,ht',hz⟩ := hh
  exact ht (hz univ isClopen_univ ht')

/-- The same component meets all closed tests simultaneously in the
sense that it has a point on each test. No common point is required. -/
theorem hits_all_closed (h0 : d ∅ = 0) (ht : d univ ≠ 0)
    (add : ∀ V W, IsClopen V → IsClopen W → Disjoint V W → d (V ∪ W) = d V + d W) :
    ∃ x : X, ∀ F : Set X, IsClosed F →
      (∀ V, IsClopen V → Disjoint V F → d V = 0) →
      (connectedComponent x ∩ F).Nonempty := by
  obtain ⟨x,hx⟩ := detected_component d h0 ht add
  refine ⟨x,fun F hf hz => ?_⟩
  by_contra h
  have hu : connectedComponent x ⊆ Fᶜ := fun y hy hy' => h ⟨y,hy,hy'⟩
  obtain ⟨V,hv,hsub,hn⟩ := hx _ hf.isOpen_compl hu
  exact hn (hz V hv (disjoint_left.mpr fun _ hV => hsub hV))

/-- Applied to a parameterized zero set, a component projects onto
the entire parameter space if missing a fiber forces zero index. -/
theorem full_projection {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (f : X → Y) (hc : Continuous f)
    (h0 : d ∅ = 0) (ht : d univ ≠ 0)
    (add : ∀ V W, IsClopen V → IsClopen W → Disjoint V W → d (V ∪ W) = d V + d W)
    (miss : ∀ V, IsClopen V → ∀ y, y ∉ f '' V → d V = 0) :
    ∃ S : Set X, IsCompact S ∧ IsConnected S ∧ f '' S = univ := by
  obtain ⟨x,hx⟩ := hits_all_closed d h0 ht add
  refine ⟨connectedComponent x,isClosed_connectedComponent.isCompact,
    isConnected_connectedComponent,eq_univ_of_forall fun y => ?_⟩
  have hz (V) (hv : IsClopen V) (hd : Disjoint V (f ⁻¹' {y})) : d V = 0 := by
    apply miss V hv y
    rintro ⟨t,ht',he⟩
    exact disjoint_left.mp hd ht' he
  obtain ⟨p,hp,he⟩ := hx _ (isClosed_singleton.preimage hc) hz
  exact ⟨p,hp,he⟩

end SquarePeg.LocalDegree
