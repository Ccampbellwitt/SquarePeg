import SquarePeg.PocketContactOrder

/-!
# Threaded spiral-corridor design

Thirty-seventh pass (December 25).  The design target was
an explicit spiral-corridor polygon: simple, `NoExtra`
endpoint contacts, interior predictions, gap crossings
`1/1`, fat equality, `T`-joining, halves unjoined, at
floored height/leg -- protected incoherence realizable
modulo the chart bundle.  No realization was obtained.
The computational evidence (float, script
`research/2026-12-25-spiral-corridor.py`) instead
identifies the mechanism that every design family hits:
the bottleneck of the best admissible candidate is not
an interior corridor waiting to be widened but an
exterior bay closing.  The optimal locus route is the
direct two-piece route, and its prediction segment
squeezes through the exterior slit between two pinch
strands -- the gap-arc initial strand and the far-arc
return strand -- at exterior depth `0.00013`.  Narrowing
the bay lowers the depth without making the crossing
interior; the limit is the strands touching, a
height-zero point at positive leg, i.e. a square
completion, not a joining design.  Reversing the contact
order to thread the prediction route over the bay clips
against the `NoExtra` rotated-wing barriers and loses
the predictions to the exterior in every variant tried.

This module formalizes the bay mechanism at the level
the package can state.  A *bay* is any set `J` with
`ρ ≤ 0` on it -- the pinch strands, being curve arcs,
are the motivating example (`pinchBay`).  If a bay
separates the predictions (`SeparatesPredictions`, pass
33), every preconnected joining family contains a triple
of height `≤ 0`
(`exists_height_nonpos_of_bay_separates`), so no joining
family inside the parent locus exists
(`not_joining_parent_of_bay_separates`).  This
generalizes sheet separation from the two wing loops to
an arbitrary bay, in particular to a pinch-strand union
(`not_joining_parent_of_pinch_separates`): threading a
corridor between the pinch strands is impossible exactly
when the strands separate, and separation is the Jordan
input the package does not supply.  Both hypotheses are
sharp: `{P}` separates but is not a bay, and `∅` is a
bay but does not separate
(`separates_singleton_left`, `not_bay_singleton_left`,
`bay_empty`, `not_separates_empty`).

Conversely a joining family threads a plane corridor for
free: its prediction image is preconnected, contains
both predictions, lies in the interior, and avoids every
bay (`predImage_corridor`).  The obstruction is never
corridor existence in the plane; it is liftability of
the corridor to parent triples, which is what the
bottleneck measures.  A compact joining family has
positive height clearance (`exists_height_clearance`),
so a bottleneck tending to zero is a noncompactness /
height-infimum phenomenon, the pass-28 non-collapse end
in corridor language.  Disjoint compact pinch strands
have positive separation (`exists_strand_separation`):
the pinch limit `δ = 0` is strands touching, outside
the simple-polygon design space.  Route (2), C4, and
ROOT remain open.
-/

noncomputable section
namespace SquarePeg.SpiralCorridor
open Set Filter Topology Real SidePasting Transport Mirror Nested
  AlignedIncidence
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
  NonCollapseEnd ChartBundle PhaseHeightChart PhasePivotBound
  WingWinding SheetSeparation FatRightWing NestingCrossing
  PocketContactOrder
open scoped unitInterval ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- A bay: a set on which the signed test is
nonpositive.  Curve arcs are bays with `ρ = 0`; the
exterior wing loop of pass 33 is a bay on its exterior
side. -/
def IsBay (k : Sectors A.γ) (J : Set ℂ) : Prop :=
  ∀ z ∈ J, k.ρ z ≤ 0

/-- The pinch bay of two curve strands
`γ[a,b] ∪ γ[c,d]`: the gap-arc initial strand and the
far-arc return strand in the design picture. -/
def pinchBay (A : Reading) (a b c d : ℝ) : Set ℂ :=
  A.γ '' Icc a b ∪ A.γ '' Icc c d

theorem pinchBay_subset_range (a b c d : ℝ) :
    pinchBay A a b c d ⊆ range A.γ := by
  rintro z (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) <;> exact ⟨x, rfl⟩

/-- Pinch strands are a bay: `ρ = 0` on the curve. -/
theorem isBay_pinchBay (a b c d : ℝ) :
    IsBay k (pinchBay A a b c d) := by
  intro z hz
  exact le_of_eq ((k.boundary z).mpr
    (pinchBay_subset_range a b c d hz))

/-- Bay separation: if a bay separates the predictions,
every preconnected family joining the wall parents
contains a triple of height `≤ 0`.  The prediction
image is preconnected and contains both predictions,
so it meets the bay, where height is nonpositive. -/
theorem exists_height_nonpos_of_bay_separates
    (u : UnitPair A k b s d T) {J : Set ℂ}
    (hbay : IsBay k J)
    (hsep : SeparatesPredictions A J)
    {T' : Set Triple} (hpre : IsPreconnected T')
    (hL : (b, A.c, d) ∈ T') (hR : (A.r, s, d) ∈ T') :
    ∃ t ∈ T', height k t ≤ 0 := by
  obtain ⟨q, ⟨t, htT, rfl⟩, hqJ⟩ := hsep (predPoint A '' T')
    (hpre.image _ continuous_predPoint.continuousOn)
    ⟨(b, A.c, d), hL, predPoint_left u⟩
    ⟨(A.r, s, d), hR, predPoint_right u⟩
  exact ⟨t, htT, by
    rw [height_eq_rho_predPoint]; exact hbay _ hqJ⟩

/-- No joining family inside the parent locus when a bay
separates the predictions: height is strictly positive
on the locus.  Threading a corridor through a
separating bay is impossible; separation itself is the
Jordan input not supplied by the package. -/
theorem not_joining_parent_of_bay_separates
    (u : UnitPair A k b s d T) {J : Set ℂ}
    (hbay : IsBay k J)
    (hsep : SeparatesPredictions A J)
    {T' : Set Triple} (hpre : IsPreconnected T')
    (hsub : T' ⊆ parentLocus k)
    (hL : (b, A.c, d) ∈ T') (hR : (A.r, s, d) ∈ T') :
    False := by
  obtain ⟨t, htT, hle⟩ :=
    exists_height_nonpos_of_bay_separates u hbay hsep
      hpre hL hR
  have hpos : 0 < height k t := (hsub htT).2.2
  linarith

/-- Pinch form: if the pinch-strand union separates the
predictions, no joining parent family exists.  The
bottleneck route of the design search squeezes between
exactly these strands; in the limit they touch and the
crossing point is height zero at positive leg. -/
theorem not_joining_parent_of_pinch_separates
    (u : UnitPair A k b s d T) {a₁ b₁ c₁ d₁ : ℝ}
    (hsep : SeparatesPredictions A (pinchBay A a₁ b₁ c₁ d₁))
    {T' : Set Triple} (hpre : IsPreconnected T')
    (hsub : T' ⊆ parentLocus k)
    (hL : (b, A.c, d) ∈ T') (hR : (A.r, s, d) ∈ T') :
    False :=
  not_joining_parent_of_bay_separates u
    (isBay_pinchBay a₁ b₁ c₁ d₁) hsep hpre hsub hL hR

/-- Sharpness, separation without bay: `{P}` separates
the predictions trivially, since every candidate set
contains `P`. -/
theorem separates_singleton_left :
    SeparatesPredictions A {P} := by
  intro Q _ hP _
  exact ⟨P, hP, rfl⟩

/-- Sharpness: `{P}` is not a bay, the left prediction
being interior. -/
theorem not_bay_singleton_left
    (u : UnitPair A k b s d T) : ¬ IsBay k {P} := by
  intro hbay
  have hle := hbay P rfl
  have hpos : 0 < k.ρ P := by
    have h := (parents_iff_subset_parentLocus.mp
      u.parents).2 u.left
    have heq : height k (b, A.c, d) = k.ρ P := by
      rw [height_eq_rho_predPoint, predPoint_left u]
    exact heq ▸ h.2.2
  linarith

/-- Sharpness, bay without separation: the empty set is
a bay. -/
theorem bay_empty : IsBay k (∅ : Set ℂ) :=
  fun z hz => absurd hz (notMem_empty z)

/-- Sharpness: the empty set does not separate, the
segment image being a preconnected set containing both
predictions and meeting nothing. -/
theorem not_separates_empty :
    ¬ SeparatesPredictions A (∅ : Set ℂ) := by
  intro hsep
  obtain ⟨q, -, hq⟩ := hsep (segPoint A '' Icc 0 1)
    ((isPreconnected_Icc).image _ continuous_segPoint.continuousOn)
    ⟨0, ⟨le_refl 0, zero_le_one⟩, segPoint_zero⟩
    ⟨1, ⟨zero_le_one, le_refl 1⟩, segPoint_one⟩
  exact notMem_empty q hq

/-- A joining family threads a plane corridor for free:
its prediction image is preconnected, contains both
predictions, lies in the interior, and avoids every
bay.  Corridor existence in the plane is never the
obstruction; liftability to parent triples is. -/
theorem predImage_corridor
    (u : UnitPair A k b s d T)
    {T' : Set Triple} (hpre : IsPreconnected T')
    (hsub : T' ⊆ parentLocus k)
    (hL : (b, A.c, d) ∈ T') (hR : (A.r, s, d) ∈ T') :
    IsPreconnected (predPoint A '' T') ∧
    P ∈ predPoint A '' T' ∧ P * A.R ∈ predPoint A '' T' ∧
    (∀ z ∈ predPoint A '' T', 0 < k.ρ z) ∧
    ∀ J : Set ℂ, IsBay k J →
      Disjoint (predPoint A '' T') J := by
  refine ⟨hpre.image _ continuous_predPoint.continuousOn,
    ⟨(b, A.c, d), hL, predPoint_left u⟩,
    ⟨(A.r, s, d), hR, predPoint_right u⟩, ?_, ?_⟩
  · rintro z ⟨t, htT, rfl⟩
    have hpos : 0 < height k t := (hsub htT).2.2
    rwa [height_eq_rho_predPoint] at hpos
  · intro J hbay
    rw [Set.disjoint_left]
    rintro z ⟨t, htT, rfl⟩ hzJ
    have hpos : 0 < height k t := (hsub htT).2.2
    rw [height_eq_rho_predPoint] at hpos
    exact not_lt_of_ge (hbay _ hzJ) hpos

/-- Positive height clearance of a compact joining
family: height is continuous and positive on the locus,
so on a compact family it attains a positive minimum.
A bottleneck tending to zero across designs is therefore
a noncompactness / height-infimum phenomenon, not a
property of any single compact corridor. -/
theorem exists_height_clearance
    {T' : Set Triple} (hcompact : IsCompact T')
    (hne : T'.Nonempty) (hsub : T' ⊆ parentLocus k) :
    ∃ ε > 0, ∀ t ∈ T', ε ≤ height k t := by
  obtain ⟨t₀, ht₀, hmin⟩ := hcompact.exists_isMinOn hne
    (continuous_height A.cg).continuousOn
  exact ⟨height k t₀, (hsub ht₀).2.2,
    fun t ht => hmin ht⟩

/-- Disjoint compact pinch strands have positive
separation.  The pinch limit in the design search is
`δ = 0`, strands touching: outside the simple-polygon
design space, and the touching point is a height-zero
square completion at positive leg. -/
theorem exists_strand_separation
    {K₁ K₂ : Set ℂ} (h₁ : IsCompact K₁) (hne : K₁.Nonempty)
    (h₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ δ > 0, ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ dist x y := by
  by_cases hK₂ : K₂ = ∅
  · exact ⟨1, one_pos, fun x _ y hy => by
      rw [hK₂] at hy; exact absurd hy (notMem_empty y)⟩
  have hne₂ : K₂.Nonempty := nonempty_iff_ne_empty.mpr hK₂
  obtain ⟨x₀, hx₀, hmin⟩ := h₁.exists_isMinOn hne
    (Metric.continuous_infDist_pt K₂).continuousOn
  have hpos : 0 < Metric.infDist x₀ K₂ := by
    apply (Metric.infDist_pos_iff_notMem_closure hne₂).mp
    intro hmem
    have hx₂ : x₀ ∈ K₂ := h₂.isClosed.closure_subset hmem
    exact Set.disjoint_left.mp hdisj hx₀ hx₂
  refine ⟨Metric.infDist x₀ K₂, hpos, fun x hx y hy => ?_⟩
  exact le_trans (hmin hx)
    (Metric.infDist_le_dist_of_mem hy)

end SquarePeg.SpiralCorridor
