import SquarePeg.PinchBay

/-!
# Linking invariant for the prediction path

Thirty-ninth pass (December 25).  Passes 33--38 isolated
sheet/bay separation as the mechanism and then showed
separation itself is false or circular in the package:
joining is a hypothesis, and its prediction image
`q(T)`, `q t = γ x + γ y - γ p`, is a preconnected
interior corridor from `P` to `P * R` avoiding every bay.
The remaining suggestion was a linking invariant of the
prediction path around the segment contacts, coupling the
wing excursions `α, β` to the height infimum or pivot
sign.  Pass criteria, stated in advance.  Close: an
invariant of `q(T)` around the contacts or pinch loop,
invariant under joining-family choices, coupling wing
excursions to height infimum or pivot sign, hence a
half-subfamily or square via the earlier conditionals,
modulo named winding hypotheses.  Kill: the invariant is
trivial, ill-defined, or independent of height/pivot in
the package or an abstract model.  Conditional: the exact
extra hypothesis named and shown sufficient, with its
strength identified.

Verdict: conditional, with the plane-linking candidates
killed as package invariants.  Three independent reasons,
each formalized.  First, the natural closing arc is the
segment `P--P*R` itself, and it passes through the
contacts it would link (`closing_loop_meets_contact`):
the loop `q(T) ∪ segment` meets the maximal bay at a
curve point on the open segment, while `q(T)` avoids
every bay, so winding of that loop around a contact is
undefined, not an integer invariant.  Second, the sector
lift `ψ` has no values along `q`: its axioms constrain
only pairs whose first point lies on the curve, and
modifying `ψ` off the curve by an arbitrary constant
preserves the whole package -- `Sectors`, calibration,
`UnitPair`, the parent locus, the maximal component --
while shifting `ψ (q t) Z` by that constant
(`sectorsPsiOffCurve`, `unitPair_sectorsPsiOffCurve`,
`psi_predPoint_sectorsPsiOffCurve`).  An argument lift
along the prediction path is therefore not package data.
Third, corridor data alone does not determine linking:
two abstract corridors with the same endpoints avoiding
the same contact bay link it from opposite sides
(`abstract_corridor_linking_independent`), and the
component invariant that does exist -- both predictions
in one component of the interior -- is supplied by
joining itself and carries no pivot or height content
(`same_interior_component_of_joining`).

What survives is the invariant already in the package:
the phase difference `Φ t = φ y - φ x`.  It is defined
on all triples, continuous, depends only on the
`Reading` (not on the `Sectors` bundle or the joining
family), its image on the maximal component is
preconnected and contains both wall values, and every
joining subfamily has the same wall values with image
contained in the maximal one
(`phaseDiff_image_maximalComponent`,
`phaseDiff_image_subset_maximalComponent`).  Its wall
variation is `β - α`.  But coupling that variation to
height is exactly `PhaseHeightCompatibility`, square-
strength in the incoherent subcase by pass 30
(`linkingCoupling_iff_phaseHeightCompatibility`,
`square_of_linkingCoupling`,
`not_linkingCoupling_of_no_square`).  A linking
invariant with the desired coupling is therefore not a
new elementary object: either it is plane data the
package does not determine, or it is `Φ`, whose coupling
is the incoherent subcase of route (2).  Route (2), C4,
and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.LinkingInvariant
open Set Filter Topology Real SidePasting Transport Mirror Nested
  AlignedIncidence
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
  NonCollapseEnd ChartBundle PhaseHeightChart PhasePivotBound
  WingWinding SheetSeparation FatRightWing NestingCrossing
  PocketContactOrder SpiralCorridor PinchBay
open scoped unitInterval ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- Modify the sector lift off the curve by a constant.
The `Sectors` axioms constrain `ψ` only at pairs whose
first point lies on the curve (`cont`, `lift`, `agree`),
so this is another valid bundle with the same chart and
the same signed test. -/
def sectorsPsiOffCurve (k : Sectors A.γ) (c : ℝ) :
    Sectors A.γ where
  k := k.k
  ρ := k.ρ
  ψ := fun X Z => @ite ℝ (X ∈ range A.γ)
    (Classical.propDecidable _) (k.ψ X Z) (k.ψ X Z + c)
  cr := k.cr
  outside := k.outside
  boundary := k.boundary
  alpha := k.alpha
  positive := k.positive
  cont := by
    have h : Set.EqOn (Function.uncurry
        (fun X Z => @ite ℝ (X ∈ range A.γ)
          (Classical.propDecidable _) (k.ψ X Z)
          (k.ψ X Z + c)))
        (Function.uncurry k.ψ)
        {u | u.1 ∈ range A.γ ∧ 0 ≤ k.ρ u.2 ∧ u.1 ≠ u.2} := by
      rintro ⟨X, Z⟩ hX
      simp only [Function.uncurry_apply_pair]
      exact if_pos hX.1
    exact k.cont.congr (fun u hu => h hu)
  lift := by
    intro X hX Z hZ hne
    show Circle.exp (2 * π * @ite ℝ (X ∈ range A.γ)
      (Classical.propDecidable _) (k.ψ X Z)
      (k.ψ X Z + c)) = _
    rw [if_pos hX]
    exact k.lift X hX Z hZ hne
  agree := by
    intro X hX Y hY hne
    show @ite ℝ (X ∈ range A.γ)
      (Classical.propDecidable _) (k.ψ X Y)
      (k.ψ X Y + c) = _
    rw [if_pos hX]
    exact k.agree X hX Y hY hne

/-- The modified bundle has the same parent locus: the
locus sees only `ρ`. -/
theorem parentLocus_sectorsPsiOffCurve (c : ℝ) :
    parentLocus (sectorsPsiOffCurve k c) = parentLocus k :=
  rfl

/-- The modified bundle carries the same `UnitPair`
package: calibration sees only the chart, parents only
`ρ`.  Hence `ψ` off the curve is not package data. -/
theorem unitPair_sectorsPsiOffCurve
    (u : UnitPair A k b s d T) (c : ℝ) :
    UnitPair A (sectorsPsiOffCurve k c) b s d T :=
  ⟨⟨u.calibrated.cont, u.calibrated.param⟩, u.parents,
    u.left, u.right, u.origin, u.one, u.br, u.cs⟩

/-- The maximal component is unchanged by the off-curve
modification. -/
theorem maximalComponent_sectorsPsiOffCurve (c : ℝ) :
    maximalComponent A (sectorsPsiOffCurve k c) b d
      = maximalComponent A k b d :=
  rfl

/-- Prediction points of locus triples lie off the curve
(positive height), so the modified lift shifts there by
the arbitrary constant: an argument lift `ψ (q t) Z`
along the prediction path can be prescribed freely
without changing any package data. -/
theorem psi_predPoint_sectorsPsiOffCurve
    {t : Triple} (ht : t ∈ parentLocus k) (c : ℝ)
    (Z : ℂ) :
    (sectorsPsiOffCurve k c).ψ (predPoint A t) Z
      = k.ψ (predPoint A t) Z + c := by
  have hnot : predPoint A t ∉ range A.γ := by
    rintro ⟨u, hu⟩
    exact pred_ne_curve_point_of_mem_parentLocus ht u
      hu.symm
  show @ite ℝ (predPoint A t ∈ range A.γ)
      (Classical.propDecidable _) (k.ψ (predPoint A t) Z)
      (k.ψ (predPoint A t) Z + c) = _
  rw [if_neg hnot]

/-- The natural closing loop meets the contact it would
link: the segment `P--P*R` contains a curve point of the
maximal bay on its open part, while the prediction image
of a joining family avoids every bay.  Winding of
`q(T) ∪ segment` around a segment contact is therefore
undefined; perturbing the closing arc to either side
changes any such winding by the contact contribution,
which is a choice, not an invariant. -/
theorem closing_loop_meets_contact
    (u : UnitPair A k b s d T) :
    (∃ z, z ∈ segPoint A '' Icc 0 1 ∧ z ∈ maximalBay k ∧
      z ∈ range A.γ) ∧
    Disjoint (predPoint A '' T) (maximalBay k) := by
  obtain ⟨τ, hτ, hbay, hcurve⟩ :=
    segment_route_meets_maximalBay (A := A) (k := k)
  refine ⟨⟨segPoint A τ, ⟨τ, ⟨hτ.1.le, hτ.2.le⟩, rfl⟩,
    hbay, hcurve⟩, ?_⟩
  obtain ⟨-, -, -, -, havoid⟩ := predImage_corridor u
    u.parents.1
    (parents_iff_subset_parentLocus.mp u.parents).2
    u.left u.right
  exact havoid _ isBay_maximalBay

/-- The component invariant that does exist is supplied
by joining itself: both predictions lie in one connected
component of the interior.  It records corridor
existence and nothing about pivot sign, height infimum,
or halves. -/
theorem same_interior_component_of_joining
    (u : UnitPair A k b s d T) :
    P * A.R ∈ connectedComponentIn (interiorSet k) P := by
  obtain ⟨hpre, hP, hPR, hpos, -⟩ := predImage_corridor u
    u.parents.1
    (parents_iff_subset_parentLocus.mp u.parents).2
    u.left u.right
  exact hpre.subset_connectedComponentIn hP hpos hPR

/-- The phase difference image on the maximal component
is preconnected and contains both wall values: `Φ` is a
genuine invariant of the maximal component, defined on
all triples and depending only on the `Reading`. -/
theorem phaseDiff_image_maximalComponent
    (u : UnitPair A k b s d T) :
    IsPreconnected (phaseDiff A ''
      maximalComponent A k b d) ∧
    phaseDiff A (b, A.c, d) ∈ phaseDiff A ''
      maximalComponent A k b d ∧
    phaseDiff A (A.r, s, d) ∈ phaseDiff A ''
      maximalComponent A k b d := by
  have hpre : IsPreconnected (maximalComponent A k b d) :=
    isPreconnected_connectedComponentIn
  have hu := maximalComponent_unitPair u
  exact ⟨hpre.image _ (continuous_phaseDiff A).continuousOn,
    ⟨(b, A.c, d), hu.left, rfl⟩,
    ⟨(A.r, s, d), hu.right, rfl⟩⟩

/-- Invariance under joining-family choice: every joining
subfamily of the maximal component has the same wall
phase values and its phase image is contained in the
maximal one.  The wall variation `β - α` is therefore a
package invariant; where a crossing is attained can
depend on the subfamily, the wall values cannot. -/
theorem phaseDiff_image_subset_maximalComponent
    (u : UnitPair A k b s d T)
    {T' : Set Triple} (hT' : Parents k T')
    (hleft : (b, A.c, d) ∈ T') :
    phaseDiff A '' T' ⊆ phaseDiff A ''
      maximalComponent A k b d :=
  image_subset _ (maximalComponent_maximal u hT' hleft)

/-- Blindness package: the prediction image of the
maximal component is an interior corridor containing both
predictions and disjoint from every bay, in particular
from the exterior piece of the segment.  Every invariant
factoring through this plane image therefore takes the
same form in the coherent and protected-incoherent
branches; joining alone supplies it. -/
theorem predImage_maximalComponent_blindness
    (u : UnitPair A k b s d T) :
    IsPreconnected (predPoint A ''
      maximalComponent A k b d) ∧
    P ∈ predPoint A '' maximalComponent A k b d ∧
    P * A.R ∈ predPoint A '' maximalComponent A k b d ∧
    (∀ z ∈ predPoint A '' maximalComponent A k b d,
      0 < k.ρ z) ∧
    (∀ J : Set ℂ, IsBay k J →
      Disjoint (predPoint A '' maximalComponent A k b d) J) ∧
    Disjoint (predPoint A '' maximalComponent A k b d)
      {z | ∃ τ ∈ Icc 0 1, z = segPoint A τ ∧ k.ρ z ≤ 0} := by
  have hu := maximalComponent_unitPair u
  obtain ⟨hpre, hP, hPR, hpos, havoid⟩ :=
    predImage_corridor hu hu.parents.1
      (parents_iff_subset_parentLocus.mp hu.parents).2
      hu.left hu.right
  refine ⟨hpre, hP, hPR, hpos, havoid, havoid _ ?_⟩
  rintro z ⟨τ, -, rfl, hρ⟩
  exact hρ

/-- Intersection parity against any bay is identically
zero: the prediction image is disjoint from every bay,
for every joining family.  Parity against the segment is
undefined as a set invariant, the image containing both
segment endpoints and possibly overlapping the segment in
a continuum. -/
theorem predImage_disjoint_bay
    (u : UnitPair A k b s d T) {J : Set ℂ}
    (hbay : IsBay k J) :
    Disjoint (predPoint A '' T) J := by
  obtain ⟨-, -, -, -, havoid⟩ := predImage_corridor u
    u.parents.1
    (parents_iff_subset_parentLocus.mp u.parents).2
    u.left u.right
  exact havoid J hbay

/-- `Φ` is pivot-blind: it depends only on the two
coordinates, not on the pivot.  No invariant built from
`Φ` alone can localize variation to a pivot half; that
localization is exactly the lift data incoherence is
about. -/
theorem phaseDiff_eq_of_fst_snd_eq {t s' : Triple}
    (h1 : t.1 = s'.1) (h2 : t.2.1 = s'.2.1) :
    phaseDiff A t = phaseDiff A s' := by
  unfold phaseDiff
  rw [h1, h2]

/-- Named pinch-loop winding hypothesis, labelled as
such: a nonzero winding difference `w` of the pinch loop
around the predictions would separate them.  No winding
API exists in Mathlib or the repo to define `w` from the
curve, and for a simple arc the difference is zero; the
hypothesis is stated only to close the route formally. -/
def PinchLoopWinding (A : Reading) (w : ℤ) : Prop :=
  w ≠ 0 → ∀ u' v' τ₁ τ₂ : ℝ,
    SeparatesPredictions A (pinchLoop A u' v' τ₁ τ₂)

/-- Conditional consequence: under joining and a bay
between-segment, the pinch-loop winding difference
vanishes.  The hypothesis cannot supply a nonzero value;
it parallels `WingLoopWinding` forcing exterior coupling
zero in pass 33. -/
theorem pinchLoop_winding_eq_zero_of_joining
    (u : UnitPair A k b s d T) {w : ℤ}
    (hw : PinchLoopWinding A w)
    {u' v' τ₁ τ₂ : ℝ}
    (hseg : ∀ τ ∈ Icc τ₁ τ₂, k.ρ (segPoint A τ) ≤ 0) :
    w = 0 := by
  by_contra hw0
  exact not_separates_pinchLoop_of_joining u hseg
    (hw hw0 u' v' τ₁ τ₂)

/-- Abstract corridor linking is not determined by
corridor data: the upper and lower semicircles are both
preconnected corridors from `-1` to `1` avoiding the
contact bay `{0}`, yet they link the contact from
opposite sides (`I` on one, `-I` on the other, neither
on the other).  Endpoint, preconnectedness, and bay
avoidance -- all the plane data `q(T)` supplies -- do
not determine a linking number; a lift choice, which in
the package is exactly the phase data `Φ`, must be added,
and its coupling to height is square-strength. -/
theorem abstract_corridor_linking_independent :
    ∃ Q₁ Q₂ : Set ℂ,
      IsPreconnected Q₁ ∧ IsPreconnected Q₂ ∧
      (-1 : ℂ) ∈ Q₁ ∧ (1 : ℂ) ∈ Q₁ ∧
      (-1 : ℂ) ∈ Q₂ ∧ (1 : ℂ) ∈ Q₂ ∧
      (0 : ℂ) ∉ Q₁ ∧ (0 : ℂ) ∉ Q₂ ∧
      Complex.I ∈ Q₁ ∧ Complex.I ∉ Q₂ ∧
      (-Complex.I) ∈ Q₂ ∧ (-Complex.I) ∉ Q₁ := by
  have him : ∀ θ : ℝ,
      (Complex.exp (θ * Complex.I)).im = Real.sin θ := by
    intro θ
    rw [Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hnorm : ∀ θ : ℝ,
      ‖Complex.exp (θ * Complex.I)‖ = 1 :=
    fun θ => Complex.norm_exp_ofReal_mul_I θ
  have hcont : Continuous fun θ : ℝ =>
      Complex.exp (θ * Complex.I) := by fun_prop
  refine ⟨(fun θ : ℝ => Complex.exp (θ * Complex.I)) ''
      Icc 0 Real.pi,
    (fun θ : ℝ => Complex.exp (θ * Complex.I)) ''
      Icc (-Real.pi) 0,
    isPreconnected_Icc.image _ hcont.continuousOn,
    isPreconnected_Icc.image _ hcont.continuousOn,
    ⟨Real.pi, ⟨Real.pi_pos.le, le_refl _⟩, by
      show Complex.exp ((Real.pi : ℝ) * Complex.I) = -1
      rw [Complex.exp_pi_mul_I]⟩,
    ⟨0, ⟨le_refl 0, Real.pi_pos.le⟩, by simp⟩,
    ⟨-Real.pi, ⟨le_refl _, by
      linarith [Real.pi_pos]⟩, by
      have h : Complex.exp ((-Real.pi : ℝ) * Complex.I)
          = -1 := by
        have h2 : ((-Real.pi : ℝ) : ℂ) * Complex.I
            = -(Real.pi * Complex.I) := by push_cast; ring
        rw [h2, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      exact h⟩,
    ⟨0, ⟨by linarith [Real.pi_pos], le_refl 0⟩, by simp⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨θ, -, hθ⟩
    have hθ' : Complex.exp (θ * Complex.I) = 0 := hθ
    have h := hnorm θ
    rw [hθ'] at h
    simp at h
  · rintro ⟨θ, -, hθ⟩
    have hθ' : Complex.exp (θ * Complex.I) = 0 := hθ
    have h := hnorm θ
    rw [hθ'] at h
    simp at h
  · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩, ?_⟩
    show Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
  · rintro ⟨θ, ⟨hθπ, hθ0⟩, hθ⟩
    have hsin : Real.sin θ ≤ 0 := by
      have h := Real.sin_nonneg_of_nonneg_of_le_pi
        (show (0:ℝ) ≤ -θ by linarith)
        (show -θ ≤ Real.pi by linarith)
      rw [Real.sin_neg] at h
      linarith
    have him1 : (Complex.exp (θ * Complex.I)).im = 1 := by
      have hθ' : Complex.exp (θ * Complex.I) = Complex.I := hθ
      rw [hθ']; simp
    rw [him θ] at him1
    linarith
  · refine ⟨-Real.pi / 2, ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩, ?_⟩
    have h2 : ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I
        = -(Real.pi / 2 * Complex.I) := by push_cast; ring
    show Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I) = -Complex.I
    rw [h2, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    field_simp
  · rintro ⟨θ, ⟨hθ0, hθπ⟩, hθ⟩
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
    have him1 : (Complex.exp (θ * Complex.I)).im = -1 := by
      have hθ' : Complex.exp (θ * Complex.I) = -Complex.I := hθ
      rw [hθ']; simp
    rw [him θ] at him1
    linarith

/-- The named linking coupling: a half-turn phase
crossing on the maximal component -- the linking
variation of the one invariant the package contains --
implies a non-collapse end.  This is exactly
`PhaseHeightCompatibility` (pass 30), restated to make
the identification explicit. -/
def LinkingCoupling (A : Reading) (k : Sectors A.γ)
    (b d : ℝ) : Prop :=
  (∃ t ∈ maximalComponent A k b d,
    |phaseDiff A t - phaseDiff A (b, A.c, d)| = 1 / 2)
    → HasNonCollapseEnd A k b d

theorem linkingCoupling_iff_phaseHeightCompatibility :
    LinkingCoupling A k b d
      ↔ PhaseHeightCompatibility A k b d :=
  Iff.rfl

/-- Conditional close: linking coupling plus the forced
crossing gives a square, via the non-collapse end. -/
theorem square_of_linkingCoupling
    (u : UnitPair A k b s d T)
    (hm : A.φ s - A.φ b = 0)
    (hL : |phaseDiff A (b, A.c, d)| ≤ 1 / 4)
    (hcompat : LinkingCoupling A k b d) :
    Exchange.HasCenteredSquare (range A.γ) :=
  square_of_phaseHeightCompatibility u hm hL hcompat

/-- Strength: under square exclusion with the same
normalizations, linking coupling is false -- the
crossing exists while a non-collapse end cannot.  The
coupling is therefore exactly as strong as excluding
the protected incoherent branch, not an elementary
linking lemma. -/
theorem not_linkingCoupling_of_no_square
    (u : UnitPair A k b s d T)
    (hm : A.φ s - A.φ b = 0)
    (hL : |phaseDiff A (b, A.c, d)| ≤ 1 / 4)
    (hnosq : ¬ Exchange.HasCenteredSquare (range A.γ)) :
    ¬ LinkingCoupling A k b d :=
  not_phaseHeightCompatibility_of_no_square u hm hL hnosq

end SquarePeg.LinkingInvariant
