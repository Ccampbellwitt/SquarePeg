import SquarePeg.ClipUniform

/-! Local constancy off a selected component, uniformly in all
potentials whose jumps are confined to a small clopen neighborhood. -/
noncomputable section
namespace SquarePeg.Run.Window
open Set Filter Topology LocalDegree

variable {r : Plane → ℝ} {j : Plane → ℤ} {p q : Plane} (w : Window r j p q)

abbrev residual := r ∘ (Subtype.val : w.D → Plane)
abbrev part (ξ : w.Z) := w.position '' connectedComponent ξ

theorem part_compact (ξ : w.Z) : IsCompact (w.part ξ) :=
  isClosed_connectedComponent.isCompact.image w.continuous_position

theorem limit_jumps {ξ : w.Z} {S : Set Plane} (c : IsClosed S)
    (miss : Disjoint (w.part ξ) S) :
    ∃ V, IsClopen V ∧ ξ ∈ V ∧ ∀ P : Potential w.residual, P.Confined V →
      ∀ z : w.Z, w.position z ∈ S → P.jump z = 0 := by
  have a : connectedComponent ξ ⊆ (w.position ⁻¹' S)ᶜ := by
    intro x m k
    exact disjoint_left.mp miss ⟨x,m,rfl⟩ k
  obtain ⟨V,o,m,s⟩ := RelativePhase.clopen_neighborhood
    (c.preimage w.continuous_position).isOpen_compl a
  exact ⟨V,o,m,fun _ l z h => l z fun v => s v h⟩

theorem local_values {ξ : w.Z} {X : Type*} [TopologicalSpace X]
    {u : X → w.D} (cu : Continuous u) {x : X} (m : (u x).val ∉ w.part ξ) :
    ∃ V, IsClopen V ∧ ξ ∈ V ∧ ∀ᶠ y in 𝓝 x,
      ∀ P : Potential w.residual, P.Confined V → P.value (u y) = P.value (u x) := by
  obtain ⟨ε,e,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((w.part_compact ξ).isClosed.isOpen_compl.mem_nhds m)
  obtain ⟨V,o,t,h⟩ := w.limit_jumps Metric.isClosed_closedBall
    (show Disjoint (w.part ξ) (Metric.closedBall (u x).val ε) from
       disjoint_left.mpr fun _ a s => b s a)
  refine ⟨V,o,t,?_⟩
  let S := Metric.closedBall (u x).val ε
  have hs : IsPreconnected ((Subtype.val : w.D → Plane) ⁻¹' S) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_inter_range,Subtype.range_coe]
    exact ((convex_closedBall _ _).inter w.convex).isPreconnected
  filter_upwards [((continuous_subtype_val.comp cu).tendsto x)
    (Metric.closedBall_mem_nhds (u x).val e)] with y hy
  intro P k
  exact sub_eq_zero.mp (P.index_zero w.test.cont hs hy
    (show u x ∈ (Subtype.val : w.D → Plane) ⁻¹' S from Metric.mem_closedBall_self e.le)
    (h P k))

end SquarePeg.Run.Window
