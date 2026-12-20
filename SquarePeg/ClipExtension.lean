import SquarePeg.ClipPotential

/-! Extend prescribed boundary values to all components of a compact level. -/
namespace SquarePeg.LocalDegree
open Set

variable {X : Type*} [MetricSpace X] [CompactSpace X] {S : Set X}

/-- No parametrization or local connectedness of the level is required. -/
theorem extend_on_components (c : IsCompact S) {f : X → ℤ} (h : ContinuousOn f S)
    (e : ∀ x ∈ S, ∀ y ∈ S, y ∈ connectedComponent x → f x = f y) :
    ∃ g : X → ℤ, Continuous g ∧ EqOn g f S := by
  classical
  let P := fun A : Set X => ∃ U, IsClopen U ∧ A ⊆ U ∧
    ∃ g : X → ℤ, Continuous g ∧ EqOn g f (U ∩ S)
  have k : P S := by
    apply c.induction_on (p := P)
    · exact ⟨∅,isClopen_empty,Subset.rfl,fun _ => 0,continuous_const,fun _ m => m.1.elim⟩
    · rintro A B s ⟨U,u,m,t⟩
      exact ⟨U,u,s.trans m,t⟩
    · rintro A B ⟨U,u,m,g,cg,a⟩ ⟨V,v,n,l,cl,b⟩
      refine ⟨U ∪ V,u.union v,union_subset_union m n,
        fun x => if x ∈ U then g x else l x,?_,?_⟩
      · rw [continuous_iff_continuousAt]
        intro x
        by_cases k : x ∈ U
        · apply cg.continuousAt.congr_of_eventuallyEq
          filter_upwards [u.isOpen.mem_nhds k] with y hy
          exact if_pos hy
        apply cl.continuousAt.congr_of_eventuallyEq
        filter_upwards [u.isClosed.isOpen_compl.mem_nhds k] with y hy
        exact if_neg (show y ∉ U from hy)
      intro x hx
      dsimp only
      split
      · next u => exact a ⟨u,hx.2⟩
      · next u => exact b ⟨hx.1.resolve_left u,hx.2⟩
    intro x hx
    let T := {y : S | f y ≠ f x}
    haveI : CompactSpace S := isCompact_iff_compactSpace.mp c
    have ct : IsClosed T :=
      ((isOpen_discrete {f x}).isClosed_compl.preimage
        (continuousOn_iff_continuous_restrict.mp h))
    have sub : connectedComponent x ⊆ (Subtype.val '' T)ᶜ := by
      rintro _ m ⟨y,v,rfl⟩
      exact v (e x hx y y.property m).symm
    obtain ⟨U,u,xu,s⟩ := RelativePhase.clopen_neighborhood
      (ct.isCompact.image continuous_subtype_val).isClosed.isOpen_compl sub
    refine ⟨U,mem_nhdsWithin_of_mem_nhds (u.isOpen.mem_nhds xu),U,u,Subset.rfl,
      fun _ => f x,continuous_const,?_⟩
    intro y v
    change f x = f y
    by_contra bad
    exact s v.1 ⟨⟨y,v.2⟩,Ne.symm bad,rfl⟩
  obtain ⟨_,_,p,g,cg,v⟩ := k
  exact ⟨g,cg,fun _ m => v ⟨p m,m⟩⟩

end SquarePeg.LocalDegree
