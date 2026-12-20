import SquarePeg.EncounterSlice

/-!
A barrier criterion which only uses two open colors on compact
projected traces. The omitted boundary may contain limits of either color.
-/
namespace SquarePeg.Encounter
open Set Topology
open scoped unitInterval

variable {K Z : Type*} [MetricSpace K] [TopologicalSpace Z]

/-- In the strip, close an access path on the right and take the two
colors given by zero and nonzero winding. The path may depend on L. -/
def Barrier (wall H : Set Z) (a b : Z) : Prop :=
  ∀ L : Set Z, IsCompact L → Disjoint L H →
    ∃ U V : Set Z, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      a ∈ U ∧ b ∈ V ∧ L ⊆ (U ∪ V) ∪ wall

/-- Retain the full mark interval on each genuine parent. -/
def inc (T : Set K) : ↥T × I → K × I := Prod.map Subtype.val id

theorem embedding (T : Set K) : IsEmbedding (inc T) :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.id

variable {T : Set K} {π₀ : K × I → Z} {a b : Z} {wall H : Set Z}

theorem near_slice (cp : Continuous π₀) {x : K} (hx : x ∈ closure T)
    (hx' : ∀ t, π₀ (x,t) = a) {U : Set Z} (hu : IsOpen U) (ha : a ∈ U) :
    ∃ y : T, ∀ t, π₀ (inc T (y,t)) ∈ U := by
  have sub : ({x} : Set K) ×ˢ (univ : Set I) ⊆ π₀ ⁻¹' U := by
    rintro ⟨p,t⟩ ⟨hp,_⟩
    change p = x at hp
    simpa only [mem_preimage,hp,hx'] using ha
  obtain ⟨A,B,ho,_,hxA,allB,f⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hu.preimage cp) sub
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx A ho (hxA rfl)
  exact ⟨⟨y,hy'⟩,fun t => f (show (y,t) ∈ A ×ˢ B from ⟨hy,allB (mem_univ _)⟩)⟩

omit [TopologicalSpace Z] in
/-- Strict failure of the scalar cutoff at every extra, nonwall
projection prevents spurious barrier contacts in the compact closure. -/
theorem trace_avoids {g : K × I → ℝ} (cg : Continuous g)
    (drop : ∀ p, p.1 ∉ T → π₀ p ∈ H → g p < 0)
    {L : Set (↥T × I)} (cl : IsClosed L)
    (safe : ∀ q ∈ L, 0 ≤ g (inc T q) ∧ π₀ (inc T q) ∉ H) :
    Disjoint (π₀ '' closure (inc T '' L)) H := by
  have sub : closure (inc T '' L) ⊆ {p | 0 ≤ g p} := by
    apply closure_minimal _ (isClosed_le continuous_const cg)
    rintro _ ⟨q,hq,rfl⟩
    exact (safe q hq).1
  apply disjoint_left.mpr
  rintro _ ⟨⟨x,t⟩,h,rfl⟩ k
  by_cases e : x ∈ T
  · let q : ↥T × I := (⟨x,e⟩,t)
    have hq : q ∈ L := by
      rw [← cl.closure_eq,(embedding T).closure_eq_preimage_closure_image]
      exact h
    exact (safe q hq).2 k
  exact not_le.mpr (drop (x,t) e k) (sub h)

/-- Two uniform end projections to different sides of a barrier. -/
structure Passage (T : Set K) (π₀ : K × I → Z) (H : Set Z) (g : K × I → ℝ) : Prop where
  cont : Continuous π₀
  cut : Continuous g
  drop : ∀ p, p.1 ∉ T → π₀ p ∈ H → g p < 0
  ends : ∃ (wall : Set Z) (x y : K) (a b : Z),
    Barrier wall H a b ∧ x ∈ closure T ∧ y ∈ closure T ∧
    (∀ t, π₀ (x,t) = a) ∧ (∀ t, π₀ (y,t) = b) ∧
    (∀ q, π₀ (inc T q) ∉ wall)

variable [CompactSpace K] [PreconnectedSpace ↥T] {g : K × I → ℝ}

/-- A scalar test with the two endpoint values, protected at its
middle level, has a genuine barrier incidence at that level. -/
theorem Passage.hit (d : Passage T π₀ H g)
    {u : ↥T × I → ℝ} (hu : Continuous u)
    (lo : ∀ x, u (x,0) = 0) (hi : ∀ x, u (x,1) = 1)
    (safe : ∀ p, u p = 1/2 → 0 ≤ g (inc T p)) :
    ∃ p, u p = 1/2 ∧ π₀ (inc T p) ∈ H := by
  by_contra! h
  let L := {p | u p = 1/2}
  have cl : IsClosed L := isClosed_eq hu continuous_const
  have avoid := trace_avoids d.cut d.drop cl (fun p hp => ⟨safe p hp,h p hp⟩)
  obtain ⟨W,x,y,a,b,barr,cx,cy,xa,yb,off⟩ := d.ends
  obtain ⟨U,V,ho,ho',dis,ha,hb,cov⟩ :=
    barr _ (isClosed_closure.isCompact.image d.cont) avoid
  obtain ⟨s,hs⟩ := near_slice d.cont cx xa ho ha
  obtain ⟨t,ht⟩ := near_slice d.cont cy yb ho' hb
  let f := π₀ ∘ inc T
  have cf : Continuous f := d.cont.comp (embedding T).continuous
  have sep : Disjoint (L ∩ f ⁻¹' Uᶜ) (L ∩ f ⁻¹' Vᶜ) := by
    apply disjoint_left.mpr
    rintro p ⟨hp,pU⟩ ⟨_,pV⟩
    have k := cov (show f p ∈ π₀ '' closure (inc T '' L) from
      ⟨_,subset_closure ⟨p,hp,rfl⟩,rfl⟩)
    exact (k.resolve_right (off p)).elim pU pV
  rcases slices hu lo hi (cl.inter (ho.isClosed_compl.preimage cf))
    (cl.inter (ho'.isClosed_compl.preimage cf)) sep (fun p hp => by
      by_cases e : f p ∈ U
      · exact .inr ⟨hp,disjoint_left.mp dis e⟩
      exact .inl ⟨hp,e⟩) with left|right
  · obtain ⟨v,_,hv⟩ := left s
    exact hv (hs v)
  · obtain ⟨v,_,hv⟩ := right t
    exact hv (ht v)

end SquarePeg.Encounter
