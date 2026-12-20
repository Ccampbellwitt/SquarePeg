import SquarePeg.ClipIndex

/-!
# A nonzero clipped index separates two ends on one level component

The return comparison need only be preconnected. The proof extends
values on each component of the cut, creates an auxiliary scalar jump
and uses it on both comparisons.
-/
noncomputable section
namespace SquarePeg.LocalDegree.Potential
open Set

variable {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] {f q : X → ℝ} (P : Potential f)

theorem level_potential (h : Liftable X) (cf : Continuous f) (cq : Continuous q)
    {E : Set X} (c : IsCompact E)
    (off : ∀ z : Zeros f, z.val ∈ E → q z = 0 → P.jump z = 0)
    (same : ∀ x : Zeros q, x.val ∈ E → ∀ y : Zeros q, y.val ∈ E →
      y ∈ connectedComponent x → P.value x = P.value y) :
    ∃ R : Potential q, ∀ z : Zeros q, z.val ∈ E → R.jump z = P.value z := by
  let T : Set (Zeros q) := Subtype.val ⁻¹' E
  haveI : CompactSpace (Zeros q) :=
    isCompact_iff_compactSpace.mp (isClosed_eq cq continuous_const).isCompact
  have cv : ContinuousOn (fun z : Zeros q => P.value z) T := by
    have ce := P.value_on cf (S := E ∩ {z | q z = 0}) (fun z m => off z m.1 m.2)
    exact ce.comp continuous_subtype_val.continuousOn fun z m => ⟨m,z.property⟩
  have ct : IsCompact T := (c.isClosed.preimage continuous_subtype_val).isCompact
  obtain ⟨g,cg,e⟩ := extend_on_components ct cv same
  obtain ⟨R,r⟩ := h.realize cq cg
  exact ⟨R,fun z m => (r z).trans (e m)⟩

theorem cut_zero (h : Liftable X) (cf : Continuous f) (cq : Continuous q)
    {u : Y → X} (cu : Continuous u) {S : Set Y} (s : IsPreconnected S)
    {a b : Y} (ma : a ∈ S) (mb : b ∈ S)
    {B E : Set X} (l : IsPreconnected B) (pa : u a ∈ B) (pb : u b ∈ B)
    (c : IsCompact E) (se : u '' S ⊆ E) (be : B ⊆ E)
    (free : ∀ z : Zeros f, z.val ∈ B → P.jump z = 0)
    (off : ∀ z : Zeros f, z.val ∈ E → q z = 0 → P.jump z = 0)
    (same : ∀ x : Zeros q, x.val ∈ E → ∀ y : Zeros q, y.val ∈ E →
      y ∈ connectedComponent x → P.value x = P.value y)
    (T : Potential (f ∘ u))
    (j : ∀ z : Zeros (f ∘ u), z.val ∈ S →
      T.jump z = if q (u z) ≤ 0 then P.jump ⟨u z,z.property⟩ else 0) :
    T.index a b = 0 := by
  obtain ⟨R,e⟩ := P.level_potential h cf cq c off same
  exact (P.compare R cf cq cu s ma mb (fun z m => off z (se m))
    (fun z m => e z (se m)) T j).trans
      (P.free_clipped R cf cq l pa pb free (fun z m => e z (be m)))

end SquarePeg.LocalDegree.Potential
