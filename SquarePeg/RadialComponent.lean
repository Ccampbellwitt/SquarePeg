import SquarePeg.RadialTags

/-!
# Comparison on one actual component of a folded path

The compact core can contain infinitely many time parameters. It need
only be separated from the complement of the larger allowed time set.
In particular there is no upper bound on radial multiplicity here.
-/

noncomputable section
namespace SquarePeg.RadialPhase
open Set Filter Cubical
open scoped unitInterval Topology

variable {ι X : Type*} {K S : Set I} {A B : Family ι Unit}
    {u : I → X} {y : Domain ι → I} {d F : X → ℝ} {p E : I → ℝ} {l r : ℝ}

/-- The second time depends on the spatial variables only. Both
assignments have the same second-time projection. -/
structure Trace (A : Family ι Unit) (u : I → X) (y : Domain ι → I)
    (K : Set I) (d F : X → ℝ) (p E : I → ℝ) (l r : ℝ) where
  point : TimeBox ι → Hit X I
  first : ∀ z, (point z).first = u z.1
  second : ∀ z, (point z).second = y z.2
  cont : ContinuousOn (Hit.phase F E ∘ point) {z | A.field z = 0}
  geom : ∀ z, A.field z = 0 → y z.2 ∈ K ∧
    (point z).m ∈ Icc l r ∧ (point z).n ∈ Icc l r ∧
    d (point z).first + p (point z).second = (point z).m + (point z).n
  det : ∀ z, A.field z = 0 → ∃ c : ℝ, 1 ≤ c ∧
    A.score z = c * Real.sin (Hit.phase F E (point z)) - ((point z).n - (point z).m)

def Trace.tagged (a : Trace A u y K d F p E l r) (cy : Continuous y)
    (hm : ∀ x ∈ K, S ∈ 𝓝 x) : Family ι (Option ↥(connectedComponentIn S '' K)) where
  field := A.field
  score := A.score
  tag := fun z => componentTag K S (y z.2)
  cont := A.cont
  contScore := A.contScore
  strict := A.strict
  clear := A.clear
  stable := fun z hz => ((cy.comp continuous_snd).tendsto z).eventually
    (componentTag_stable (hm _ (a.geom _ hz).1))

def Trace.read (a : Trace A u y K d F p E l r) (cy : Continuous y)
    (hm : ∀ x ∈ K, S ∈ 𝓝 x) : Reading (a.tagged cy hm) u tagPart d F p E l r where
  point := a.point
  first := a.first
  cont := fun _ => a.cont.mono (fun _ hz => hz.1)
  geometry := by
    intro z hz
    obtain ⟨hx,he⟩ := a.geom z hz
    refine ⟨?_,he⟩
    change (a.point z).second ∈ tagPart (componentTag K S (y z.2))
    rw [a.second,tagPart_componentTag hx]
    exact mem_connectedComponentIn (mem_of_mem_nhds (hm _ hx))
  det := a.det

variable [Fintype ι] [DecidableEq ι]

/-- A pair of opposite remote signs gives a full two-sided phase
comparison into a single parametrizable component. -/
theorem component_passage (a : Trace A u y K d F p E l r) (b : Trace B u y K d F p E l r)
    (cy : Continuous y) (hc : IsCompact K) (hs : IsClosed S) (hm : ∀ x ∈ K, S ∈ 𝓝 x)
    (i : ι)
    (row : ∀ x, A.field (0,x) i = B.field (0,x) i)
    (core : ∀ x, A.field (0,x) i = 0 → y x ∈ K)
    (C D : Family ι Unit)
    (ac : ∀ x, A.field (0,x) = C.field (0,x)) (as' : ∀ x, A.score (0,x) = C.score (0,x))
    (bd : ∀ x, B.field (0,x) = D.field (0,x)) (bs : ∀ x, B.score (0,x) = D.score (0,x))
    (ha : ∀ x, C.field (1,x) = 0 → 0 < C.score (1,x))
    (hb : ∀ x, D.field (1,x) = 0 → D.score (1,x) < 0)
    (hw : r-l < 1) :
    ∃ x ∈ K, ∃ v : I → I, Continuous v ∧ range v = connectedComponentIn S x ∧
      ∃ j : ℤ, Passage (range u) (range v) d F p E l r j := by
  classical
  letI := (component_finite hc hm).fintype
  obtain ⟨k,U,V,h⟩ := remote_corridor (a.read cy hm) (b.read cy hm)
    i row (fun _ => rfl)
    (fun x hx => (cy.tendsto x).eventually (componentTag_stable (hm _ (core x hx))))
    C D ac as' bd bs ha hb
  obtain ⟨z,hz,-⟩ := h.coverA (u 0) ⟨0,rfl⟩
  have hx := (h.geometry z (.inl hz)).1
  cases k with
  | none => exact (notMem_empty _ hx).elim
  | some k =>
    obtain ⟨x,hx',he⟩ := k.property
    obtain ⟨v,cv,hv⟩ := component_path hs (mem_of_mem_nhds (hm x hx'))
    refine ⟨x,hx',v,cv,hv,?_⟩
    rw [hv,he]
    exact h.passage hw

end SquarePeg.RadialPhase
