import SquarePeg.DegreeComponent

/-!
# Support of a clopen index under continuous pushforward

The index may cancel even on every large neighborhood. Support means
that each clopen neighborhood contains a subpiece of nonzero index.
No index is assigned to a non-open component.
-/
namespace SquarePeg.LocalDegree
open Set

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
  {R : Type*} [AddZeroClass R]

structure Weight (X : Type*) [TopologicalSpace X] (R : Type*) [AddZeroClass R] where
  val : Set X → R
  empty : val ∅ = 0
  add : ∀ V W, IsClopen V → IsClopen W → Disjoint V W → val (V ∪ W) = val V + val W

namespace Weight
variable (d : Weight X R)

def support : Set X :=
  {x | ∀ U, IsClopen U → x ∈ U → ∃ V, IsClopen V ∧ V ⊆ U ∧ d.val V ≠ 0}

omit [CompactSpace X] in
theorem saturated {x : X} (hx : x ∈ d.support) : connectedComponent x ⊆ d.support := by
  intro y hy U hu h
  have e := connectedComponent_eq hy
  exact hx U hu (hu.connectedComponent_subset h (e ▸ mem_connectedComponent))

omit [CompactSpace X] in
theorem support_closed : IsClosed d.support := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  change ¬ ∀ U, IsClopen U → x ∈ U → ∃ V, IsClopen V ∧ V ⊆ U ∧ d.val V ≠ 0 at hx
  push_neg at hx
  obtain ⟨U,hU,hxU,z⟩ := hx
  refine ⟨U,?_,hU.isOpen,hxU⟩
  intro y hy h
  obtain ⟨V,c,s,ne⟩ := h _ hU hy
  exact ne (z V c s)

theorem supported_piece {U : Set X} (hU : IsClopen U) (nz : d.val U ≠ 0) :
    (U ∩ d.support).Nonempty := by
  let f := fun V : Set X => d.val (V ∩ U)
  have a (V W : Set X) (v : IsClopen V) (w : IsClopen W) (e : Disjoint V W) :
      f (V ∪ W) = f V + f W := by
    unfold f
    rw [union_inter_distrib_right]
    exact d.add _ _ (v.inter hU) (w.inter hU) (e.mono inter_subset_left inter_subset_left)
  obtain ⟨x,hx⟩ := detected_component f (by simp [f,d.empty]) (by simpa [f] using nz) a
  refine ⟨x,?_,?_⟩
  · by_contra n
    obtain ⟨V,_,sub,ne⟩ := hx _ hU.compl.isOpen (hU.compl.connectedComponent_subset n)
    exact ne (by unfold f; rw [disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr
      (fun _ h h' => sub h h')),d.empty])
  intro V v xv
  obtain ⟨W,w,s,e⟩ := hx V v.isOpen (v.connectedComponent_subset xv)
  exact ⟨W ∩ U,w.inter hU,inter_subset_left.trans s,e⟩

theorem meets {x : X} (hx : x ∈ d.support) {F : Set X} (hc : IsClosed F)
    (hz : ∀ V, IsClopen V → Disjoint V F → d.val V = 0) :
    (connectedComponent x ∩ F).Nonempty := by
  by_contra h
  obtain ⟨U,c,xu,s⟩ := RelativePhase.clopen_neighborhood (x := x)
    hc.isOpen_compl (fun y hy hy' => h ⟨y,hy,hy'⟩)
  obtain ⟨V,v,b,ne⟩ := hx U c xu
  exact ne (hz V v (disjoint_left.mpr fun _ hv => s (b hv)))

/-- Every supported component of the target receives a supported
component of the source, even in the presence of cancellation. -/
theorem lift_component (e : Weight Y R) {f : X → Y} (c : Continuous f)
    (comp : ∀ U, IsClopen U → e.val U = d.val (f ⁻¹' U))
    {y : Y} (hy : y ∈ e.support) : ∃ x ∈ d.support, f x ∈ connectedComponent y := by
  obtain ⟨_,m,x,hx,rfl⟩ := e.meets hy (d.support_closed.isCompact.image c).isClosed (by
    intro V v h
    rw [comp _ v]
    by_contra n
    obtain ⟨x,xv,xs⟩ := d.supported_piece (v.preimage c) n
    exact disjoint_left.mp h xv ⟨x,xs,rfl⟩)
  exact ⟨x,hx,m⟩

end Weight
end SquarePeg.LocalDegree
