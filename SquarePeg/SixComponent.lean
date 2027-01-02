import SquarePeg.SixTilt

/-!
# One balanced component reaches both length orders

Balance means that the three squared direction vectors are in
no common open half-plane through the origin. This does not
impose perpendicularity throughout the component.
-/
noncomputable section
namespace SquarePeg.Six
open Set

variable {X : Type*} [MetricSpace X]

theorem Cut.up_sub (T : Cut X) : T.up ⊆ T.region := by
  intro x hx
  apply T.orthogonal
  rcases hx with h|h|h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  exact Or.inr (Or.inr h.1)

theorem Cut.down_sub (T : Cut X) : T.down ⊆ T.region := by
  intro x hx
  apply T.orthogonal
  rcases hx with h|h|h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  exact Or.inr (Or.inr h.1)

variable [CompactSpace X]

theorem Cut.component (T : Cut X) (f : T.full) :
    ∃ S : Set X, IsCompact S ∧ IsConnected S ∧ S ⊆ T.region ∧
      (S ∩ T.up).Nonempty ∧ (S ∩ T.down).Nonempty := by
  classical
  letI : CompactSpace T.region := isCompact_iff_compactSpace.mp T.closed_region.isCompact
  let U := (Subtype.val : T.region → X) ⁻¹' T.up
  let D := (Subtype.val : T.region → X) ⁻¹' T.down
  have cu : IsClosed U := T.closed_up.preimage continuous_subtype_val
  have cd : IsClosed D := T.closed_down.preimage continuous_subtype_val
  by_cases s : ∀ x ∈ U, Disjoint (connectedComponent x) D
  · obtain ⟨V,hv,hu,hd⟩ := (OuterArc.clopen_separation_iff cu cd).mpr s
    let a : C(T.region,ℝ) := ⟨V.piecewise (fun _ => 1) (fun _ => -1),
      continuous_piecewise (by rw [hv.frontier_eq]; simp)
        continuousOn_const continuousOn_const⟩
    obtain ⟨b,be⟩ := ContinuousMap.exists_restrict_eq T.closed_region a
    have val (x : T.region) : b x = if x ∈ V then 1 else -1 := ContinuousMap.ext_iff.mp be x
    have sign : Signs T b := by
      refine ⟨b.continuous,?_,?_⟩
      · intro x hx
        have h : (⟨x,T.up_sub hx⟩ : T.region) ∈ U := hx
        rw [val ⟨x,T.up_sub hx⟩,if_pos (hu h)]
      intro x hx
      have h : (⟨x,T.down_sub hx⟩ : T.region) ∈ D := hx
      rw [val ⟨x,T.down_sub hx⟩,if_neg (fun i => disjoint_left.mp hd i h)]
    obtain ⟨x,_,hx,e⟩ := sign.zero f
    rw [val ⟨x,hx⟩] at e
    split at e <;> norm_num at e
  push_neg at s
  obtain ⟨x,hx,h⟩ := s
  obtain ⟨y,hy,ky⟩ := not_disjoint_iff.mp h
  have cc : IsConnected (connectedComponent x) := isConnected_connectedComponent
  refine ⟨Subtype.val '' connectedComponent x,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    cc.image _ continuous_subtype_val.continuousOn,?_,
    ⟨x,⟨x,mem_connectedComponent,rfl⟩,hx⟩,⟨y,⟨y,hy,rfl⟩,ky⟩⟩
  rintro _ ⟨w,_,rfl⟩
  exact w.2

end SquarePeg.Six
