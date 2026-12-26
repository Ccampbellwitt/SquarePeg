import SquarePeg.SpiralCorridor

/-!
# Pinch-bay separation / barrier-clip lemma

Thirty-eighth pass (December 25).  Pass 37 classified
the design failures two ways: the exterior bay between
the pinch strands closes to a height-zero square limit,
or threading the other way clips the `NoExtra`
rotated-wing barriers and loses the predictions.  This
pass asked for the lemma behind the first failure:
pinch strands separate the predictions, from contact
order plus the rotated-wing barriers, modulo named
Jordan/winding hypotheses -- which by pass 37 would
exclude joining in the incoherent sector.

The headline is a kill of that statement inside the
package, for a reason the design picture hides: joining
is already a package hypothesis.  `UnitPair` carries a
preconnected parent family `T` joining the wall
parents, and its prediction image is a preconnected
interior corridor avoiding every bay
(`predImage_corridor`, pass 37).  Hence *no* bay
separates the predictions in the package
(`not_separates_bay_of_joining`), pinch strands
included, whatever the contact order and whatever
`NoExtra` says (`not_separates_pinchBay_of_joining`).
Pinch separation in the designs is exactly their
joining failure, restated in the plane; it cannot be
proved from package data that already contains a
joining family, and contact order plus barriers cannot
repair that.  The barrier-clip alternative is likewise
already excluded for the package curve: crossing a
rotated wing interior is a `NoExtra` failure by
definition (pass 35), and the exterior rotated wing is
itself a bay the corridor avoids
(`isBay_rotatedWingRight_of_exterior`, mirror left).

What separation *does* measure is isolated exactly.
Call a preconnected interior set containing both
predictions a corridor (`InteriorCorridor`).  Joining
supplies one (`corridor_of_joining`), as does interior
preconnectedness (`corridor_of_interior_preconnected`,
the Jordan input the `Sectors` axioms do not state).
The maximal bay `{ρ ≤ 0}` separates if and only if no
corridor exists
(`separates_maximalBay_iff_not_corridor`): separation
of the maximal bay is corridor absence, nothing more.
Separation of a sub-bay such as the pinch strands is
strictly stronger (`separates_mono`,
`separates_maximalBay_not_pinch_of_not_corridor` with
the empty sub-bay): no corridor does not imply the
pinch strands specifically separate, so a design-side
pinch-separation proof would have to identify the
pinch strands, not merely the exterior region, as the
obstruction -- and in the package the corridor already
refutes it.

Every candidate route is therefore classified
(`route_clip_trichotomy`): a preconnected set
containing both predictions either meets the pinch bay
(clip at the strands), meets the maximal bay elsewhere
(exterior slit, the best candidate's direct route), or
is a corridor.  The segment route always clips: it
meets the maximal bay at the gap and far contacts
(`segment_route_meets_maximalBay`), in either contact
order, and between the contacts it either re-enters
the interior or the between-segment is itself a bay
(`segment_between_contacts_dichotomy`,
`segment_clip_dichotomy`).  The pinch strands in the
design range are disjoint arcs
(`pinch_strands_disjoint`); two disjoint arcs do not
separate the plane at all (Alexander duality,
paper-level), so strand separation is false even
without `UnitPair`, and Jordan input points the wrong
way: interior preconnectedness refutes separation by
every bay (`not_separates_bay_of_interior_preconnected`).
Closing the strands with the between-segment gives a
pinch loop whose separation is the genuine linking
content (`pinchLoop`, `isBay_pinchLoop_of_segment_nonpos`,
`not_separates_pinchLoop_of_joining`): a winding
difference around the predictions would supply it, no
winding API exists in Mathlib or the repo, and for a
simple arc the difference is zero.  Route (2), C4, and
ROOT remain open.
-/

noncomputable section
namespace SquarePeg.PinchBay
open Set Filter Topology Real SidePasting Transport Mirror Nested
  AlignedIncidence
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
  NonCollapseEnd ChartBundle PhaseHeightChart PhasePivotBound
  WingWinding SheetSeparation FatRightWing NestingCrossing
  PocketContactOrder SpiralCorridor
open scoped unitInterval ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- The maximal bay: every point of nonpositive signed
test.  Every bay is contained in it. -/
def maximalBay (k : Sectors A.γ) : Set ℂ :=
  {z | k.ρ z ≤ 0}

theorem isBay_maximalBay : IsBay k (maximalBay k) :=
  fun _ hz => hz

theorem subset_maximalBay {J : Set ℂ} (hbay : IsBay k J) :
    J ⊆ maximalBay k :=
  fun _ hz => hbay _ hz

/-- Separation is monotone in the separating set:
separation by a sub-bay is the stronger statement. -/
theorem separates_mono {J J' : Set ℂ} (hsub : J ⊆ J')
    (hsep : SeparatesPredictions A J) :
    SeparatesPredictions A J' := by
  intro Q hpre hP hPR
  obtain ⟨q, hqQ, hqJ⟩ := hsep Q hpre hP hPR
  exact ⟨q, hqQ, hsub hqJ⟩

/-- An interior corridor: a preconnected set containing
both predictions and lying in the interior.  This is
what a joining family's prediction image is, and what
interior preconnectedness would supply directly. -/
def InteriorCorridor (A : Reading) (k : Sectors A.γ) : Prop :=
  ∃ Q : Set ℂ, IsPreconnected Q ∧ P ∈ Q ∧ P * A.R ∈ Q ∧
    ∀ z ∈ Q, 0 < k.ρ z

/-- No bay separates the predictions in the package.
Joining is a hypothesis of `UnitPair`, and the joining
family's prediction image avoids every bay.  In
particular pinch-bay separation cannot be proved from
contact order, `NoExtra` barriers, or any other
package data: it is false in the package, and in the
designs it is exactly the joining failure restated. -/
theorem not_separates_bay_of_joining
    (u : UnitPair A k b s d T) {J : Set ℂ}
    (hbay : IsBay k J) :
    ¬ SeparatesPredictions A J := by
  intro hsep
  obtain ⟨hpre, hP, hPR, -, havoid⟩ := predImage_corridor u
    u.parents.1
    (parents_iff_subset_parentLocus.mp u.parents).2
    u.left u.right
  obtain ⟨q, hqQ, hqJ⟩ := hsep _ hpre hP hPR
  exact Set.disjoint_left.mp (havoid J hbay) hqQ hqJ

/-- Pinch form: no choice of pinch strands separates
the predictions under `UnitPair`, in either contact
order.  The bay-closing bottleneck of the design search
measures absence of a joining family in those designs,
not a separation theorem about package curves. -/
theorem not_separates_pinchBay_of_joining
    (u : UnitPair A k b s d T) (a₁ b₁ c₁ d₁ : ℝ) :
    ¬ SeparatesPredictions A (pinchBay A a₁ b₁ c₁ d₁) :=
  not_separates_bay_of_joining u (isBay_pinchBay a₁ b₁ c₁ d₁)

/-- Joining supplies a corridor: the prediction image
of the package family. -/
theorem corridor_of_joining (u : UnitPair A k b s d T) :
    InteriorCorridor A k := by
  obtain ⟨hpre, hP, hPR, hpos, -⟩ := predImage_corridor u
    u.parents.1
    (parents_iff_subset_parentLocus.mp u.parents).2
    u.left u.right
  exact ⟨_, hpre, hP, hPR, hpos⟩

/-- Interior preconnectedness supplies a corridor
directly: the interior itself, which contains both
predictions.  This is the Jordan input the `Sectors`
axioms do not state; joining makes it unnecessary for
corridor existence, though not for liftability. -/
theorem corridor_of_interior_preconnected
    (u : UnitPair A k b s d T)
    (hint : IsPreconnected (interiorSet k)) :
    InteriorCorridor A k :=
  ⟨interiorSet k, hint, u.interior.1, u.interior.2,
    fun _ hz => hz⟩

/-- A corridor refutes separation by every bay. -/
theorem not_separates_bay_of_corridor
    (hcorr : InteriorCorridor A k) {J : Set ℂ}
    (hbay : IsBay k J) :
    ¬ SeparatesPredictions A J := by
  obtain ⟨Q, hpre, hP, hPR, hpos⟩ := hcorr
  intro hsep
  obtain ⟨q, hqQ, hqJ⟩ := hsep Q hpre hP hPR
  exact not_lt_of_ge (hbay q hqJ) (hpos q hqQ)

/-- Maximal-bay separation is exactly corridor absence:
every preconnected candidate meeting `{ρ ≤ 0}` is the
same statement as no preconnected interior candidate.
Separation therefore measures corridor absence and
nothing about which strands obstruct. -/
theorem separates_maximalBay_iff_not_corridor :
    SeparatesPredictions A (maximalBay k) ↔
      ¬ InteriorCorridor A k := by
  constructor
  · intro hsep hcorr
    exact not_separates_bay_of_corridor hcorr
      isBay_maximalBay hsep
  · intro hcorr Q hpre hP hPR
    by_contra hdisj
    apply hcorr
    refine ⟨Q, hpre, hP, hPR, fun z hzQ => ?_⟩
    by_contra hnonpos
    push_neg at hnonpos
    exact hdisj ⟨z, hzQ, hnonpos⟩

/-- Sub-bay separation is strictly stronger than maximal
separation: corridor absence gives maximal separation
while the empty sub-bay never separates.  A pinch
separation proof must identify the pinch strands
specifically; exterior-region topology alone cannot. -/
theorem separates_maximalBay_not_empty_of_not_corridor
    (hcorr : ¬ InteriorCorridor A k) :
    SeparatesPredictions A (maximalBay k) ∧
      ¬ SeparatesPredictions A (∅ : Set ℂ) :=
  ⟨separates_maximalBay_iff_not_corridor.mpr hcorr,
    not_separates_empty⟩

/-- The exterior rotated right wing is a bay: negative
signed test on the open wing, zero at the endpoints
`1, R`.  The corridor avoids it; crossing it is the
barrier clip, and for the package curve a crossing by
another arc is a `NoExtra` failure by definition
(pass 35). -/
theorem isBay_rotatedWingRight_of_exterior
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0) :
    IsBay k ((fun z => -Complex.I * z) '' (A.γ '' Icc A.c s)) := by
  rintro _ ⟨w, ⟨z, hz, rfl⟩, rfl⟩
  show k.ρ (-Complex.I * A.γ z) ≤ 0
  by_cases hzc : z = A.c
  · have h1 : -Complex.I * A.γ z = 1 := by
      rw [hzc, A.data.atC]; simp
    rw [h1]
    exact le_of_eq ((k.boundary _).mpr ⟨b, u.one⟩)
  by_cases hzs : z = s
  · have h1 : -Complex.I * A.γ z = A.R := by
      rw [hzs, u.last_mark]
      linear_combination -A.R * Complex.I_mul_I
    rw [h1]
    exact le_of_eq ((k.boundary _).mpr ⟨A.r, A.data.atR⟩)
  · exact le_of_lt (hsign z
      ⟨hz.1.lt_of_ne' hzc, hz.2.lt_of_ne hzs⟩)

/-- Mirror: the exterior rotated left wing is a bay. -/
theorem isBay_rotatedWingLeft_of_exterior
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0) :
    IsBay k ((fun z => Complex.I * z) '' (A.γ '' Icc b A.r)) := by
  rintro _ ⟨w, ⟨z, hz, rfl⟩, rfl⟩
  show k.ρ (Complex.I * A.γ z) ≤ 0
  by_cases hzb : z = b
  · have h1 : Complex.I * A.γ z = Complex.I := by
      rw [hzb, u.one, mul_one]
    rw [h1]
    exact le_of_eq ((k.boundary _).mpr ⟨A.c, A.data.atC⟩)
  by_cases hzr : z = A.r
  · have h1 : Complex.I * A.γ z = Complex.I * A.R := by
      rw [hzr, A.data.atR]
    rw [h1]
    exact le_of_eq ((k.boundary _).mpr ⟨s, u.last_mark⟩)
  · exact le_of_lt (hsign z
      ⟨hz.1.lt_of_ne' hzb, hz.2.lt_of_ne hzr⟩)

/-- Route classification: every preconnected set
containing both predictions either meets the pinch bay
(clip at the strands), meets the maximal bay elsewhere
(the exterior slit of the best candidate's direct
route), or is a corridor.  The joining prediction
image is always the third; the design routes are the
first two, which is their joining failure. -/
theorem route_clip_trichotomy
    {Q : Set ℂ} {a₁ b₁ c₁ d₁ : ℝ}
    (_hpre : IsPreconnected Q) (_hP : P ∈ Q)
    (_hPR : P * A.R ∈ Q) :
    (Q ∩ pinchBay A a₁ b₁ c₁ d₁).Nonempty ∨
    (∃ z ∈ Q, k.ρ z ≤ 0 ∧ z ∉ pinchBay A a₁ b₁ c₁ d₁) ∨
    (∀ z ∈ Q, 0 < k.ρ z) := by
  by_cases hpinch : (Q ∩ pinchBay A a₁ b₁ c₁ d₁).Nonempty
  · exact Or.inl hpinch
  by_cases hbay : ∃ z ∈ Q, k.ρ z ≤ 0
  · obtain ⟨z, hzQ, hzρ⟩ := hbay
    refine Or.inr (Or.inl ⟨z, hzQ, hzρ, fun hzpinch => ?_⟩)
    exact hpinch ⟨z, hzQ, hzpinch⟩
  · refine Or.inr (Or.inr fun z hzQ => ?_)
    by_contra hnonpos
    push_neg at hnonpos
    exact hbay ⟨z, hzQ, hnonpos⟩

/-- The segment route always clips the maximal bay: the
gap contact is a curve point on the open segment, in
either contact order.  The direct segment is never a
corridor; threading must leave the segment, and where
it leaves is the liftability question. -/
theorem segment_route_meets_maximalBay :
    ∃ τ ∈ Ioo 0 1, segPoint A τ ∈ maximalBay k ∧
      segPoint A τ ∈ range A.γ := by
  obtain ⟨⟨u, -, τg, hτg, hg⟩, -⟩ := segment_contacts_of_reading A
  refine ⟨τg, hτg, ?_, ?_⟩
  · show k.ρ (segPoint A τg) ≤ 0
    have hγ : segPoint A τg = A.γ u := by
      rw [hg]; simp [segPoint]
    rw [hγ]
    exact le_of_eq ((k.boundary _).mpr ⟨u, rfl⟩)
  · have hγ : segPoint A τg = A.γ u := by
      rw [hg]; simp [segPoint]
    exact ⟨u, hγ.symm⟩

/-- Between the two segment contacts, in either order,
the segment either re-enters the interior or the whole
between-segment is a bay.  In the admissible designs
the second alternative holds at depth `0.00013`: the
exterior slit.  Neither alternative separates the
predictions by itself -- a segment piece does not
separate its endpoints' sides in the plane, and the
corridor goes around or through the interior lobe. -/
theorem segment_between_contacts_dichotomy
    {τ₁ τ₂ : ℝ} (_hτ : τ₁ < τ₂)
    (h₁ : k.ρ (segPoint A τ₁) = 0)
    (h₂ : k.ρ (segPoint A τ₂) = 0) :
    (∃ τ ∈ Ioo τ₁ τ₂, 0 < k.ρ (segPoint A τ)) ∨
    (∀ τ ∈ Icc τ₁ τ₂, k.ρ (segPoint A τ) ≤ 0) := by
  by_cases hpos : ∃ τ ∈ Ioo τ₁ τ₂, 0 < k.ρ (segPoint A τ)
  · exact Or.inl hpos
  · refine Or.inr fun τ hτmem => ?_
    by_contra hnonpos
    push_neg at hnonpos
    rcases hτmem.1.eq_or_lt with h | h1
    · rw [← h, h₁] at hnonpos; exact lt_irrefl 0 hnonpos
    · rcases hτmem.2.eq_or_lt with h | h2
      · rw [h, h₂] at hnonpos; exact lt_irrefl 0 hnonpos
      · exact hpos ⟨τ, ⟨h1, h2⟩, hnonpos⟩


/-- Interior preconnectedness refutes separation by
every bay, generalizing the wing-loop forms of pass 34.
Jordan input therefore points the wrong way for a
separation proof: it refutes separation. -/
theorem not_separates_bay_of_interior_preconnected
    (u : UnitPair A k b s d T)
    (hint : IsPreconnected (interiorSet k))
    {J : Set ℂ} (hbay : IsBay k J) :
    ¬ SeparatesPredictions A J :=
  not_separates_bay_of_corridor
    (corridor_of_interior_preconnected u hint) hbay

/-- The two pinch strands in the design range are
disjoint compact arcs: gap strand `γ[r,u]`, far strand
`γ[v,w]` with `u < v` and `w < r + 1`, by period
injectivity.  Two disjoint arcs do not separate the
plane (Alexander duality, paper-level; no such API in
Mathlib or the repo), so strand separation is false
even without `UnitPair`; the slit between them is open
in the plane and exterior only in signed-test sign
along liftable routes. -/
theorem pinch_strands_disjoint {u v w : ℝ}
    (_hu : A.r ≤ u) (huv : u < v) (hw : w < A.r + 1) :
    Disjoint (A.γ '' Icc A.r u) (A.γ '' Icc v w) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  exact A.inj x y (by linarith [hx.2, hy.1])
    (by linarith [hx.1, hy.2]) hyx.symm

/-- The pinch loop: close the curve arc between the
contacts with the segment piece between them.  Unlike
the two strands, this is a closed loop, so separation
is not excluded by arc topology; it is exactly the
linking/winding content. -/
def pinchLoop (A : Reading) (u v τ₁ τ₂ : ℝ) : Set ℂ :=
  A.γ '' Icc u v ∪ segPoint A '' Icc τ₁ τ₂

/-- The pinch loop is a bay when the between-segment
has nonpositive signed test -- the exterior-slit
alternative of `segment_between_contacts_dichotomy`,
not a consequence of contact order. -/
theorem isBay_pinchLoop_of_segment_nonpos {u v τ₁ τ₂ : ℝ}
    (hseg : ∀ τ ∈ Icc τ₁ τ₂, k.ρ (segPoint A τ) ≤ 0) :
    IsBay k (pinchLoop A u v τ₁ τ₂) := by
  rintro z (⟨x, -, rfl⟩ | ⟨τ, hτ, rfl⟩)
  · exact le_of_eq ((k.boundary _).mpr ⟨x, rfl⟩)
  · exact hseg τ hτ

/-- Conditional pinch-loop form: if the between-segment
is a bay piece and the pinch loop separates, joining
is impossible -- hence, under `UnitPair`, the loop does
not separate.  The separation hypothesis is the missing
linking input: a winding difference of the loop around
the predictions would supply it, and no winding API
exists in Mathlib or the repo.  For a simple arc the
winding difference is zero; nonzero difference requires
the arc to link one prediction, which is the
linking-invariant attack, not contact order. -/
theorem not_separates_pinchLoop_of_joining
    (u : UnitPair A k b s d T) {u' v' τ₁ τ₂ : ℝ}
    (hseg : ∀ τ ∈ Icc τ₁ τ₂, k.ρ (segPoint A τ) ≤ 0) :
    ¬ SeparatesPredictions A (pinchLoop A u' v' τ₁ τ₂) :=
  not_separates_bay_of_joining u
    (isBay_pinchLoop_of_segment_nonpos hseg)

/-- Segment clip dichotomy: between two segment zeros
the signed test is either nonnegative throughout or
negative somewhere inside.  Contact order alone does
not decide which; the admissible designs realize the
negative alternative, and either way the straight route
is clipped at the contacts themselves. -/
theorem segment_clip_dichotomy {τ₁ τ₂ : ℝ} (_hτ : τ₁ < τ₂)
    (h₁ : k.ρ (segPoint A τ₁) = 0)
    (h₂ : k.ρ (segPoint A τ₂) = 0) :
    (∀ τ ∈ Icc τ₁ τ₂, 0 ≤ k.ρ (segPoint A τ)) ∨
    ∃ τ ∈ Ioo τ₁ τ₂, k.ρ (segPoint A τ) < 0 := by
  by_cases hneg : ∃ τ ∈ Ioo τ₁ τ₂, k.ρ (segPoint A τ) < 0
  · exact Or.inr hneg
  · refine Or.inl fun τ hτmem => ?_
    by_contra hnonpos
    push_neg at hnonpos
    rcases hτmem.1.eq_or_lt with h | h1
    · rw [← h, h₁] at hnonpos; exact lt_irrefl 0 hnonpos
    · rcases hτmem.2.eq_or_lt with h | h2
      · rw [h, h₂] at hnonpos; exact lt_irrefl 0 hnonpos
      · exact hneg ⟨τ, ⟨h1, h2⟩, hnonpos⟩

end SquarePeg.PinchBay
