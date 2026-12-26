import SquarePeg.PolygonChart
import SquarePeg.TripleSeparation

/-!
# Lift/pivot coupling for the prediction path

Forty-second pass (December 25).  Pass 39 killed plane
linking invariants of the prediction image and pass 40
showed triple-space separation of the pivot halves is a
restatement of `¬ HalfSubfamily`.  The remaining suggestion
was to couple the specific lift -- triples `(x, y, p)` in
the maximal component, with prediction
`q t = γ x + γ y - γ p` -- to pivot sign, in triple space:
must a half-turn phase crossing triple
(`exists_phase_crossing_of_gap`, under vanishing wing turn
and small left phase difference) lie in a definite pivot
half, on the wall, or at small height or leg?  Pass
criteria, stated in advance.  Close: the crossing triple's
pivot sign, leg floor, or height infimum is forced by the
lift data (parent equation, order, segment contacts, wing
excursions), giving a half-subfamily or square via the
earlier conditionals, modulo named hypotheses.  Kill: the
crossing is realizable in either open pivot half at floored
height and leg in a model satisfying the formalism, or the
coupling is equivalent to `PhaseHeightCompatibility`.
Conditional: the exact extra hypothesis named and shown
sufficient, with its strength identified.

Verdict: conditional, with pivot-sign, height-floor, and
leg-floor coupling killed as formalisms.  The abstract
folded arc of pass 19, carrying the bump phase of pass 31
(values `0, 1, 0, 0` at the marks `b, r, c, s`, periodic,
gap turn `1`, wing turn `0`, left phase difference `0`),
has phase difference `0` at the left wall parent, more
than `1/2` at the extra wall triple, and `-1` at the right
wall parent.  Hence the half-turn crossing is attained in
*both* open pivot halves -- pivot positive on the first
excursion, pivot negative on the second -- at height and
leg floors `1`, in a compact preconnected sign-incoherent
ordered family (`abstract_crossing_both_pivot_signs`).
No argument from triple-space topology, order, floors,
periodicity, gap turn, and wing turn forces the crossing
into one half, onto the wall, or to small height or leg.
Genuinely, a crossing triple in the maximal component has
positive height (`phase_crossing_height_pos`), as every
locus triple does, and its pivot satisfies the exact
trichotomy positive / wall / negative
(`phase_crossing_pivot_trichotomy`) -- and nothing in the
package selects a branch: `Φ` is a function of the two
coordinates alone (`phaseDiff_eq_of_pivot_eq`), so the
crossing condition itself is pivot-blind, and the parent
equation constrains `γ p` given `γ x`, not the parameter
`p` against the phase at `x` and `y`.  A coupling strong
enough to pay -- crossing implies a non-collapse end --
is exactly `PhaseHeightCompatibility`, square-strength in
the incoherent subcase by pass 30.  Route (2), C4, and
ROOT remain open.
-/

noncomputable section
namespace SquarePeg.LiftPivotCoupling
open Set Filter Topology Real SidePasting Transport Mirror Nested
  AlignedIncidence
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
  NonCollapseEnd ChartBundle PhaseHeightChart PhasePivotBound
  WingWinding SheetSeparation FatRightWing NestingCrossing
  PocketContactOrder SpiralCorridor PinchBay LinkingInvariant
  TripleSeparation
open scoped unitInterval ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- The phase difference is pivot-blind in the strongest
sense: changing only the pivot coordinate of a triple does
not change `Φ`, for any pivot whatsoever.  The crossing
condition therefore cannot, by itself, see pivot sign; any
coupling must come from which triples the locus contains,
not from the crossing equation. -/
theorem phaseDiff_eq_of_pivot_eq (t : Triple) (p : ℝ) :
    phaseDiff A (t.1, t.2.1, p) = phaseDiff A t :=
  rfl

/-- A phase crossing triple in the maximal component has
positive height, as every parent-locus triple does.  No
smallness is supplied: height at the crossing is an
interiority sign, not a floor or an infimum. -/
theorem phase_crossing_height_pos
    {t : Triple} (ht : t ∈ maximalComponent A k b d) :
    0 < height k t :=
  (connectedComponentIn_subset (parentLocus k)
    (b, A.c, d) ht).2.2

/-- Exact pivot trichotomy at a crossing triple: positive
half, wall, or negative half.  The package data isolated
so far does not select a branch; the abstract model below
realizes both open branches at floored height and leg. -/
theorem phase_crossing_pivot_trichotomy (t : Triple) :
    d < t.2.2 ∨ t.2.2 = d ∨ t.2.2 < d := by
  rcases lt_trichotomy d t.2.2 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h)

/-- The one genuine coupling, in the opposite direction:
under the crossing normalizations a crossing triple has
`|Φ| ≥ 1/4`, while `Φ` vanishes at collapse points
(`phaseDiff_collapse_eq_zero`), so a crossing triple is
never a collapse point, and its leg is positive.  Crossing
triples stay away from collapse ends pointwise; they do
not produce an end. -/
theorem phase_crossing_not_collapse
    (u : UnitPair A k b s d T)
    (hL : |phaseDiff A (b, A.c, d)| ≤ 1 / 4)
    {t : Triple} (ht : t ∈ maximalComponent A k b d)
    (hcross : |phaseDiff A t - phaseDiff A (b, A.c, d)|
      = 1 / 2) :
    ¬ IsCollapsePoint A.γ t ∧ 0 < legLength A.γ t := by
  have hΦ : 1 / 4 ≤ |phaseDiff A t| := by
    have h : |phaseDiff A t - phaseDiff A (b, A.c, d)|
        ≤ |phaseDiff A t| + |phaseDiff A (b, A.c, d)| := by
      calc |phaseDiff A t - phaseDiff A (b, A.c, d)|
          = |phaseDiff A t + (-phaseDiff A (b, A.c, d))| := by
            rw [sub_eq_add_neg]
        _ ≤ |phaseDiff A t| + |-phaseDiff A (b, A.c, d)| :=
            abs_add _ _
        _ = |phaseDiff A t| + |phaseDiff A (b, A.c, d)| := by
            rw [abs_neg]
    rw [hcross] at h
    linarith [hL]
  constructor
  · intro hcol
    rw [phaseDiff_collapse_eq_zero u hcol] at hΦ
    simp at hΦ
    linarith
  · exact leg_pos_of_mem_equationLocus_height_ne_zero
      (parentLocus_subset_equationLocus
        (connectedComponentIn_subset (parentLocus k)
          (b, A.c, d) ht))
      (ne_of_gt (phase_crossing_height_pos ht))

/-- The bump phase of pass 31, as a named function:
values `0, 1, 0, 0` at the marks `b = 7/20`, `r = 9/20`,
`c = 11/20`, `s = 13/20`, periodic of period `1`. -/
def bumpPhase (t : ℝ) : ℝ :=
  (Real.cos (2 * Real.pi * (t - 9 / 20)) - Real.cos (Real.pi / 5))
    * (Real.cos (2 * Real.pi * (t - 9 / 20))
        - Real.cos (2 * Real.pi / 5))
    / ((1 - Real.cos (Real.pi / 5))
        * (1 - Real.cos (2 * Real.pi / 5)))

theorem bumpPhase_continuous : Continuous bumpPhase := by
  unfold bumpPhase
  fun_prop

theorem bumpPhase_periodic (t : ℝ) :
    bumpPhase (t + 1) = bumpPhase t := by
  unfold bumpPhase
  rw [show (2 : ℝ) * Real.pi * (t + 1 - 9 / 20)
      = 2 * Real.pi * (t - 9 / 20) + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

private theorem cos_pi_div_five_lt_one :
    Real.cos (Real.pi / 5) < 1 := by
  rw [← Real.cos_zero]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
  · have := Real.pi_pos; linarith
  · have := Real.pi_pos; linarith

private theorem cos_two_pi_div_five_lt_one :
    Real.cos (2 * Real.pi / 5) < 1 := by
  rw [← Real.cos_zero]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
  · have := Real.pi_pos; linarith
  · have := Real.pi_pos; linarith

theorem bumpPhase_marks :
    bumpPhase (7 / 20) = 0 ∧ bumpPhase (9 / 20) = 1 ∧
      bumpPhase (11 / 20) = 0 ∧ bumpPhase (13 / 20) = 0 := by
  have hw_b : Real.cos (2 * Real.pi * ((7 / 20 : ℝ) - 9 / 20))
      = Real.cos (Real.pi / 5) := by
    rw [show (2 : ℝ) * Real.pi * (7 / 20 - 9 / 20)
        = -(Real.pi / 5) by ring, Real.cos_neg]
  have hw_r : Real.cos (2 * Real.pi * ((9 / 20 : ℝ) - 9 / 20))
      = 1 := by
    rw [show (2 : ℝ) * Real.pi * (9 / 20 - 9 / 20) = 0 by ring,
      Real.cos_zero]
  have hw_c : Real.cos (2 * Real.pi * ((11 / 20 : ℝ) - 9 / 20))
      = Real.cos (Real.pi / 5) := by
    rw [show (2 : ℝ) * Real.pi * (11 / 20 - 9 / 20)
        = Real.pi / 5 by ring]
  have hw_s : Real.cos (2 * Real.pi * ((13 / 20 : ℝ) - 9 / 20))
      = Real.cos (2 * Real.pi / 5) := by
    rw [show (2 : ℝ) * Real.pi * (13 / 20 - 9 / 20)
        = 2 * Real.pi / 5 by ring]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold bumpPhase
  · rw [hw_b, sub_self, zero_mul, zero_div]
  · rw [hw_r, div_self]
    apply mul_ne_zero <;> rw [sub_ne_zero]
    · exact ne_of_gt (by linarith [cos_pi_div_five_lt_one])
    · exact ne_of_gt (by linarith [cos_two_pi_div_five_lt_one])
  · rw [hw_c, sub_self, zero_mul, zero_div]
  · rw [hw_s, sub_self, mul_zero, zero_div]

/-- Abstract phase difference of a triple, for a phase
function `φ` in place of a `Reading`. -/
def abstractPhaseDiff (φ : ℝ → ℝ) (t : Triple) : ℝ :=
  φ t.2.1 - φ t.1

/-- Phase difference of the bump phase along the folded
arc at the three wall triples: `0` at the left wall
parent, more than `1/2` at the extra triple, `-1` at the
right wall parent. -/
theorem bumpPhase_foldArc_values :
    abstractPhaseDiff bumpPhase (foldArc 0) = 0 ∧
      1 / 2 < abstractPhaseDiff bumpPhase (foldArc 1) ∧
      abstractPhaseDiff bumpPhase (foldArc 2) = -1 := by
  obtain ⟨h0, h1, h2⟩ := foldArc_values
  obtain ⟨hb, hr, hc, hs⟩ := bumpPhase_marks
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    unfold abstractPhaseDiff
    simp only []
    rw [hc, hb, sub_self]
  · rw [h1]
    unfold abstractPhaseDiff
    simp only []
    -- `bumpPhase (1/4) = 0`: the cosine there is
    -- `cos (2π/5)`, killing the second factor.
    have hquarter : bumpPhase (1 / 4) = 0 := by
      unfold bumpPhase
      rw [show Real.cos (2 * Real.pi * ((1 / 4 : ℝ) - 9 / 20))
          = Real.cos (2 * Real.pi / 5) by
        rw [show (2 : ℝ) * Real.pi * (1 / 4 - 9 / 20)
            = -(2 * Real.pi / 5) by ring, Real.cos_neg],
        sub_self, mul_zero, zero_div]
    rw [hquarter, sub_zero]
    -- `bumpPhase (3/4) > 1/2`: the cosine there is
    -- `cos (3π/5) = -cos (2π/5)`.
    have hw : Real.cos (2 * Real.pi * ((3 / 4 : ℝ) - 9 / 20))
        = -Real.cos (2 * Real.pi / 5) := by
      rw [show (2 : ℝ) * Real.pi * (3 / 4 - 9 / 20)
          = Real.pi - 2 * Real.pi / 5 by ring,
        Real.cos_pi_sub]
    unfold bumpPhase
    rw [hw]
    set a : ℝ := Real.cos (Real.pi / 5) with ha
    set c : ℝ := Real.cos (2 * Real.pi / 5) with hc'
    have hsqrt : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
      constructor
      · rw [Real.lt_sqrt (by norm_num)]; norm_num
      · rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have ha_eq : a = (1 + Real.sqrt 5) / 4 := by
      rw [ha, Real.cos_pi_div_five]
    have hc_eq : c = (Real.sqrt 5 - 1) / 4 := by
      have h2 : Real.cos (2 * Real.pi / 5)
          = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
        rw [show (2 : ℝ) * Real.pi / 5 = 2 * (Real.pi / 5) by ring,
          Real.cos_two_mul]
      rw [hc', h2, Real.cos_pi_div_five]
      have h5 : Real.sqrt 5 ^ 2 = 5 :=
        Real.sq_sqrt (by norm_num)
      nlinarith [h5]
    have ha_bounds : 3 / 4 < a ∧ a < 1 := by
      rw [ha_eq]; constructor <;> linarith [hsqrt.1, hsqrt.2]
    have hc_bounds : 1 / 4 < c ∧ c < 1 / 2 := by
      rw [hc_eq]; constructor <;> linarith [hsqrt.1, hsqrt.2]
    have hden : 0 < (1 - a) * (1 - c) := by
      apply mul_pos <;> linarith [ha_bounds.2, hc_bounds.2]
    rw [lt_div_iff₀ hden]
    nlinarith [ha_bounds.1, ha_bounds.2, hc_bounds.1,
      hc_bounds.2]
  · rw [h2]
    unfold abstractPhaseDiff
    simp only []
    rw [hs, hr]
    norm_num

/-- The kill: in the abstract folded-arc model, with the
bump phase satisfying every formalism constraint isolated
so far -- compact, preconnected, sign-incoherent, ordered,
height and leg floors `1`, continuous periodic phase, gap
turn `1`, wing turn `0`, left phase difference `0` -- the
half-turn phase crossing is attained in *both* open pivot
halves.  Pivot sign at the crossing, and smallness of
height or leg there, are not forced by the formalism; a
genuine coupling must use the `γ`-linkage, and the paying
form of that coupling is `PhaseHeightCompatibility`,
square-strength in the incoherent subcase. -/
theorem abstract_crossing_both_pivot_signs :
    ∃ T : Set Triple, ∃ φ : ℝ → ℝ,
      IsCompact T ∧ IsPreconnected T ∧
      ¬ SignCoherent T 0 ∧
      Continuous φ ∧ (∀ t, φ (t + 1) = φ t) ∧
      φ (9 / 20) - φ (11 / 20) = 1 ∧
      φ (13 / 20) - φ (7 / 20) = 0 ∧
      abstractPhaseDiff φ (7 / 20, 11 / 20, 0) = 0 ∧
      (∀ t ∈ T, t.2.2 < t.1 ∧ t.1 < t.2.1 ∧
        t.2.1 < t.2.2 + 1) ∧
      (∃ h ℓ : Triple → ℝ, Continuous h ∧ Continuous ℓ ∧
        ∀ t ∈ T, 1 ≤ h t ∧ 1 ≤ ℓ t) ∧
      (∃ t ∈ T, 0 < t.2.2 ∧
        |abstractPhaseDiff φ t
          - abstractPhaseDiff φ (7 / 20, 11 / 20, 0)| = 1 / 2) ∧
      (∃ t ∈ T, t.2.2 < 0 ∧
        |abstractPhaseDiff φ t
          - abstractPhaseDiff φ (7 / 20, 11 / 20, 0)| = 1 / 2) := by
  obtain ⟨hb, hr, hc, hs⟩ := bumpPhase_marks
  obtain ⟨hΦ0, hΦ1, hΦ2⟩ := bumpPhase_foldArc_values
  have hcont : Continuous
      (fun t => abstractPhaseDiff bumpPhase (foldArc t)) := by
    unfold abstractPhaseDiff
    exact (bumpPhase_continuous.comp
      ((continuous_fst.comp continuous_snd).comp
        foldArc_continuous)).sub
      (bumpPhase_continuous.comp
        (continuous_fst.comp foldArc_continuous))
  -- Crossing in the first excursion, pivot positive.
  have hcross_pos : ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      abstractPhaseDiff bumpPhase (foldArc t) = 1 / 2 := by
    have hmem : (1 / 2 : ℝ) ∈ Set.Icc
        (abstractPhaseDiff bumpPhase (foldArc 0))
        (abstractPhaseDiff bumpPhase (foldArc 1)) := by
      rw [hΦ0]; constructor <;> linarith [hΦ1]
    obtain ⟨t, ht, hteq⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
        hcont.continuousOn hmem
    refine ⟨t, ⟨?_, ?_⟩, hteq⟩
    · rcases ht.1.lt_or_eq with h | h
      · exact h
      · have : abstractPhaseDiff bumpPhase (foldArc t) = 0 := by
          rw [← h]; exact hΦ0
        linarith
    · rcases ht.2.lt_or_eq with h | h
      · exact h
      · rw [h] at hteq; linarith [hΦ1]
  -- Crossing in the second excursion, pivot negative.
  have hcross_neg : ∃ t ∈ Set.Ioo (1 : ℝ) 2,
      abstractPhaseDiff bumpPhase (foldArc t) = 1 / 2 := by
    have hmem : (1 / 2 : ℝ) ∈ Set.Icc
        (abstractPhaseDiff bumpPhase (foldArc 2))
        (abstractPhaseDiff bumpPhase (foldArc 1)) := by
      rw [hΦ2]; constructor <;> linarith [hΦ1]
    obtain ⟨t, ht, hteq⟩ :=
      intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2)
        hcont.continuousOn hmem
    refine ⟨t, ⟨?_, ?_⟩, hteq⟩
    · rcases ht.1.lt_or_eq with h | h
      · exact h
      · rw [← h] at hteq; linarith [hΦ1]
    · rcases ht.2.lt_or_eq with h | h
      · exact h
      · have : abstractPhaseDiff bumpPhase (foldArc t) = -1 := by
          rw [h]; exact hΦ2
        linarith
  refine ⟨foldFamily, bumpPhase, ?_, foldFamily_preconnected,
    foldFamily_not_signCoherent, bumpPhase_continuous,
    bumpPhase_periodic, by rw [hr, hc]; norm_num,
    by rw [hs, hb]; norm_num, ?_, (fun t ht => foldFamily_order ht),
    ⟨fun _ => 1, fun _ => 1, continuous_const,
      continuous_const, fun _ _ => ⟨le_refl 1, le_refl 1⟩⟩,
    ?_, ?_⟩
  · -- Compactness of the folded arc.
    exact isCompact_Icc.image foldArc_continuous
  · unfold abstractPhaseDiff
    simp only []
    rw [hc, hb, sub_self]
  · obtain ⟨t, ht, hteq⟩ := hcross_pos
    refine ⟨foldArc t, ⟨t, ⟨ht.1.le, by linarith [ht.2]⟩, rfl⟩,
      ?_, ?_⟩
    · -- Pivot `sin (π t) / 4 > 0` on `(0, 1)`.
      show 0 < (foldArc t).2.2
      unfold foldArc signProfile
      simp only []
      apply div_pos _ (by norm_num)
      apply Real.sin_pos_of_mem_Ioo
      constructor
      · exact mul_pos Real.pi_pos ht.1
      · have := Real.pi_pos
        nlinarith [ht.2, Real.pi_pos]
    · rw [hteq]
      unfold abstractPhaseDiff
      simp only []
      rw [hc, hb, sub_self, sub_zero]
      norm_num
  · obtain ⟨t, ht, hteq⟩ := hcross_neg
    refine ⟨foldArc t, ⟨t, ⟨by linarith [ht.1], ht.2.le⟩, rfl⟩,
      ?_, ?_⟩
    · -- Pivot `sin (π t) / 4 < 0` on `(1, 2)`.
      show (foldArc t).2.2 < 0
      unfold foldArc signProfile
      simp only []
      apply div_neg_of_neg_of_pos _ (by norm_num)
      have hsin : Real.sin (Real.pi * t)
          = -Real.sin (Real.pi * (t - 1)) := by
        rw [show Real.pi * t = Real.pi * (t - 1) + Real.pi by ring,
          Real.sin_add_pi]
      rw [hsin, neg_lt_zero]
      apply Real.sin_pos_of_mem_Ioo
      constructor
      · have := Real.pi_pos
        nlinarith [ht.1, Real.pi_pos]
      · have := Real.pi_pos
        nlinarith [ht.2, Real.pi_pos]
    · rw [hteq]
      unfold abstractPhaseDiff
      simp only []
      rw [hc, hb, sub_self, sub_zero]
      norm_num

end SquarePeg.LiftPivotCoupling
end
