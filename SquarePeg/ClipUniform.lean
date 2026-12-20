import SquarePeg.ClipFilling

/-!
# A common clopen neighborhood for the boundary of the cut

The boundary points in one level component need only be paired
individually at first. Compactness on the product provides uniformity
for every potential supported in a sufficiently small clopen.
-/
noncomputable section
namespace SquarePeg.LocalDegree.Potential
open Set Filter Topology

variable {X Z : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace Z]
    {f : Z → ℝ}

def Confined (P : Potential f) (V : Set (Zeros f)) :=
  ∀ z : Zeros f, z ∉ V → P.jump z = 0

theorem Confined.mono {P : Potential f} {V U : Set (Zeros f)}
    (a : P.Confined V) (s : V ⊆ U) : P.Confined U :=
  fun z m => a z fun h => m (s h)

def EqualNear (ξ : Zeros f) (x y : Z) : Prop :=
  ∃ V, IsClopen V ∧ ξ ∈ V ∧ ∀ P : Potential f, P.Confined V → P.value x = P.value y

theorem uniform {u : X → Z} {S : Set X} {ξ : Zeros f} (c : IsCompact S)
    (near : ∀ x ∈ S, ∃ V, IsClopen V ∧ ξ ∈ V ∧
      ∀ᶠ y in 𝓝 x, ∀ P : Potential f, P.Confined V → P.value (u y) = P.value (u x))
    (same : ∀ x ∈ S, ∀ y ∈ S, y ∈ connectedComponent x → EqualNear ξ (u x) (u y)) :
    ∃ V, IsClopen V ∧ ξ ∈ V ∧ ∀ P : Potential f, P.Confined V →
      ∀ x ∈ S, ∀ y ∈ S, y ∈ connectedComponent x → P.value (u x) = P.value (u y) := by
  let A := fun T : Set (X × X) => ∃ V, IsClopen V ∧ ξ ∈ V ∧
    ∀ P : Potential f, P.Confined V → ∀ t ∈ T,
      t.2 ∈ connectedComponent t.1 → P.value (u t.1) = P.value (u t.2)
  have a : A (S ×ˢ S) := by
    apply (c.prod c).induction_on (p := A)
    · exact ⟨univ,isClopen_univ,mem_univ _,fun _ _ _ m => m.elim⟩
    · rintro T U s ⟨V,o,m,k⟩
      exact ⟨V,o,m,fun P h _ g => k P h _ (s g)⟩
    · rintro T U ⟨V,o,m,k⟩ ⟨W,w,n,l⟩
      refine ⟨V ∩ W,o.inter w,⟨m,n⟩,?_⟩
      rintro P h t (e|e)
      · exact k P (h.mono inter_subset_left) t e
      exact l P (h.mono inter_subset_right) t e
    rintro ⟨x,y⟩ ⟨m,n⟩
    by_cases e : y ∈ connectedComponent x
    · obtain ⟨V,o,v,h⟩ := same x m y n e
      obtain ⟨W,w,r,b⟩ := near x m
      obtain ⟨U,l,t,d⟩ := near y n
      have i := (continuous_fst.tendsto (x,y)).eventually b
      have j := (continuous_snd.tendsto (x,y)).eventually d
      refine ⟨_,mem_nhdsWithin_of_mem_nhds (i.and j),V ∩ W ∩ U,
        (o.inter w).inter l,⟨⟨v,r⟩,t⟩,?_⟩
      intro P p z hz _
      exact ((hz.1 P ((p.mono inter_subset_left).mono inter_subset_right)).trans
        (h P ((p.mono inter_subset_left).mono inter_subset_left))).trans
        (hz.2 P (p.mono inter_subset_right)).symm
    obtain ⟨V,o,v,t⟩ := RelativePhase.clopen_neighborhood
      (isClosed_singleton (x := y)).isOpen_compl (show connectedComponent x ⊆ {y}ᶜ by
        exact fun z a u => e (mem_singleton_iff.mp u ▸ a))
    have yv : y ∉ V := fun k => t k rfl
    refine ⟨V ×ˢ Vᶜ,mem_nhdsWithin_of_mem_nhds
      ((o.isOpen.prod o.isClosed.isOpen_compl).mem_nhds ⟨v,yv⟩),
      univ,isClopen_univ,mem_univ _,?_⟩
    exact fun _ _ _ m c => (m.2 (o.connectedComponent_subset m.1 c)).elim
  obtain ⟨V,v,m,b⟩ := a
  exact ⟨V,v,m,fun P h x e y t => b P h (x,y) ⟨e,t⟩⟩

end SquarePeg.LocalDegree.Potential
