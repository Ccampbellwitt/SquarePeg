import SquarePeg.NestingCrossing

/-!
# Common-winding pocket / contact-order lemma

Thirty-sixth pass (December 25).  Pass 35 killed the
gap-arc crossing lemma as stated in the package and
proved the segment form of nesting: a separating wing
loop meets the prediction segment `P--P*R` at an
exterior point distinct from the gap contact, so
separation forces two distinct segment exits.  This
pass asked for the pocket form: with exterior coupling
zero the wing loop has a common winding `w` around both
predictions; can both predictions lie in the loop's
pocket (`w ≠ 0`) under `T`-joining, or is the contact
order along the segment forced cyclic and incompatible
with incoherence?

The pocket statement, as a separation statement, is
false for elementary reasons, and the contact order is
not forced by the formalism.  Common winding is not
separation: separation of `P` from `P*R` is the winding
*difference* (the coupling), and a loop surrounding both
predictions -- the abstract pocket, a large sphere --
does not separate them from each other
(`not_separates_sphere`).  Joining already excludes
separation of the exterior loop outright
(`not_separates_right_of_joining`): the prediction image
of the package family lies in the interior and avoids
the exterior loop entirely
(`predImage_avoid_wingLoopRight`).  What a pocket
exclusion would need is that the pocket region itself
misses the interior -- for a genuine Jordan curve the
bounded face of a boundary arc plus an exterior arc
lies in the exterior -- and that is exactly the Jordan
input the `Sectors` axioms do not state: interior
preconnectedness (pass 34) is one half of it, and the
pocket position is the other half.  Neither is produced
by the package, and common winding `w ≠ 0` cannot even
be stated without a winding API: the coupling, which
is the difference, is the only winding quantity the
package sees, and joining forces it to vanish on the
exterior side conditional on `WingLoopWinding`
(pass 33).

Contact order is likewise unforced as a formalism.
The gap and far contacts have distinct segment
parameters (`contact_params_ne`), so one order or the
other holds (`contact_order_dichotomy`), but neither
order is selected by the phase data: the contacts are
half-integer phase levels, and phase does not locate
the contact along the segment (pass 30).  The segment
sign pattern has an exact dichotomy
(`segment_rho_dichotomy`): either `ρ ≥ 0` along the
whole segment, or there are two distinct segment zeros
bracketing a negative point -- two exits, as in the
admissible designs, where the sign pattern is
interior / exterior / interior with the far contact
before the gap contact
(`research/2026-12-25-pocket-contact-order.py`, float:
split-lobe moved and best hill-climb candidate both
have exactly two contacts, far `τ ≈ 0.29` before gap
`τ ≈ 0.32`, winding signs `[1, 0, 1]`, and common
wing-loop winding `w = 0` on both loops; the dumbbell
assembly has `J_L` winding `1` around `P` and `0`
around `P*R`, a nonzero coupling, and fails nesting).
Abstractly, either contact order with the
interior/exterior/interior sign pattern is compatible
with sign-incoherence (`abstract_contact_order_incoherent`):
contact order plus sign pattern plus incoherence is
consistent in both orders, so no contact-order lemma
at the formalism level can exclude the protected
branch.  The conditional content that survives is
pass 35's, sharpened: the far contact is always a
second segment exit distinct from the gap contact, and
separation on the exterior side forces a third, on the
loop, distinct from both when the far contact is off
the loop
(`exists_three_segment_nonpos_of_separates_right`).
Rotation exchanges the loops (`rotate_wingLoopRight`:
`i • J_R = J_L`), so pocket position of `J_R` at the
predictions is pocket position of `J_L` at the rotated
predictions, whose signed tests are the unknown sector
signs.  Pocket and contact order are independent of
interior preconnectedness and of separation exclusion:
the split-lobe design has all three favourable
properties and still does not join, because joining is
liftability of the interior prediction path to parent
triples with pivot control, which no plane-topology
hypothesis sees.  Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.PocketContactOrder
open Set Filter Topology Real SidePasting Transport Mirror Nested
  AlignedIncidence
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
  NonCollapseEnd ChartBundle PhaseHeightChart PhasePivotBound
  WingWinding SheetSeparation FatRightWing NestingCrossing
open scoped unitInterval ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- The prediction segment parametrized by `τ ∈ [0,1]`:
`segPoint A 0 = P`, `segPoint A 1 = P * A.R`. -/
def segPoint (A : Reading) (τ : ℝ) : ℂ :=
  P + (τ : ℂ) * (P * A.R - P)

theorem continuous_segPoint : Continuous (segPoint A) := by
  unfold segPoint
  continuity

theorem segPoint_zero : segPoint A 0 = P := by
  simp [segPoint]

theorem segPoint_one : segPoint A 1 = P * A.R := by
  simp [segPoint]

theorem segPoint_mem_segment {τ : ℝ} (hτ : τ ∈ Icc 0 1) :
    segPoint A τ ∈ segment ℝ P (P * A.R) := by
  refine ⟨1 - τ, τ, by linarith [hτ.2], hτ.1, by ring, ?_⟩
  simp only [segPoint, Complex.real_smul]
  push_cast
  ring

/-- The gap and far contacts have distinct segment
parameters: if `γ u = segPoint A τg` with `u ∈ (r, c)`
and `γ v = segPoint A τf` with `v ∈ (c, r+1)`, then
`τg ≠ τf`.  Equal parameters would give `γ u = γ v`
with `0 < v - u < 1`, contradicting period injectivity.
So the contact order along the segment is strict --
but see `abstract_contact_order_incoherent`: neither
order is forced by the formalism. -/
theorem contact_params_ne {u v τg τf : ℝ}
    (hu : u ∈ Ioo A.r A.c) (hv : v ∈ Ioo A.c (A.r + 1))
    (hg : A.γ u = segPoint A τg)
    (hf : A.γ v = segPoint A τf) :
    τg ≠ τf := by
  intro hτ
  have hγ : A.γ u = A.γ v := by rw [hg, hf, hτ]
  exact A.inj u v (by linarith [hu.2, hv.1])
    (by linarith [hu.1, hv.2]) hγ

/-- Contact-order dichotomy: the gap contact (parameter
in `(r, c)`) and the far contact (parameter in
`(c, r+1)`) supplied by `Reading.gap` lie at distinct
segment parameters, so exactly one order holds.  In
the admissible designs the far contact comes first
(float, `research/2026-12-25-pocket-contact-order.py`);
the package does not force that order. -/
theorem contact_order_dichotomy :
    ∃ u ∈ Ioo A.r A.c, ∃ v ∈ Ioo A.c (A.r + 1),
      ∃ τg ∈ Ioo 0 1, ∃ τf ∈ Ioo 0 1,
        A.γ u = segPoint A τg ∧ A.γ v = segPoint A τf ∧
        (τf < τg ∨ τg < τf) := by
  obtain ⟨⟨u, hu, τg, hτg, hg⟩, ⟨v, hv, τf, hτf, hf⟩⟩ :=
    segment_contacts_of_reading A
  refine ⟨u, hu, v, hv, τg, hτg, τf, hτf, ?_, ?_, ?_⟩
  · rw [hg]; simp [segPoint]
  · rw [hf]; simp [segPoint]
  · have hne : τg ≠ τf :=
      contact_params_ne hu hv (by rw [hg]; simp [segPoint])
        (by rw [hf]; simp [segPoint])
    rcases lt_trichotomy τg τf with h | h | h
    · exact Or.inr h
    · exact absurd h hne
    · exact Or.inl h

/-- Segment sign dichotomy: either the signed test is
nonnegative along the whole prediction segment, or
there are two distinct segment zeros bracketing a
negative point -- two exits from the interior, as in
the admissible designs (sign pattern
interior/exterior/interior).  The endpoints are
interior (`UnitPair.interior`), so a negative point
forces a zero on each side by IVT. -/
theorem segment_rho_dichotomy (u : UnitPair A k b s d T) :
    (∀ τ ∈ Icc 0 1, 0 ≤ k.ρ (segPoint A τ)) ∨
    ∃ τ₁ τ τ₂ : ℝ, 0 < τ₁ ∧ τ₁ < τ ∧ τ < τ₂ ∧ τ₂ < 1 ∧
      k.ρ (segPoint A τ₁) = 0 ∧ k.ρ (segPoint A τ) < 0 ∧
      k.ρ (segPoint A τ₂) = 0 := by
  by_cases hnonneg : ∀ τ ∈ Icc 0 1, 0 ≤ k.ρ (segPoint A τ)
  · exact Or.inl hnonneg
  · right
    push_neg at hnonneg
    obtain ⟨τ, hτ, hneg⟩ := hnonneg
    have hτ0 : 0 < τ := by
      rcases hτ.1.eq_or_lt with h | h
      · rw [← h, segPoint_zero] at hneg
        exact absurd hneg (not_lt.mpr u.interior.1.le)
      · exact h
    have hτ1 : τ < 1 := by
      rcases hτ.2.eq_or_lt with h | h
      · rw [h, segPoint_one] at hneg
        exact absurd hneg (not_lt.mpr u.interior.2.le)
      · exact h
    have hcont : Continuous (fun τ => k.ρ (segPoint A τ)) :=
      k.cr.comp continuous_segPoint
    have h0 : k.ρ (segPoint A 0) = k.ρ P := by
      rw [segPoint_zero]
    have h1 : k.ρ (segPoint A 1) = k.ρ (P * A.R) := by
      rw [segPoint_one]
    have hmem₁ : (0 : ℝ) ∈ Icc (k.ρ (segPoint A τ))
        (k.ρ (segPoint A 0)) :=
      ⟨hneg.le, by rw [h0]; exact u.interior.1.le⟩
    have hmem₂ : (0 : ℝ) ∈ Icc (k.ρ (segPoint A τ))
        (k.ρ (segPoint A 1)) :=
      ⟨hneg.le, by rw [h1]; exact u.interior.2.le⟩
    obtain ⟨τ₁, hτ₁, hzero₁⟩ :=
      intermediate_value_Icc' hτ0.le hcont.continuousOn hmem₁
    obtain ⟨τ₂, hτ₂, hzero₂⟩ :=
      intermediate_value_Icc hτ1.le hcont.continuousOn hmem₂
    change k.ρ (segPoint A τ₁) = 0 at hzero₁
    change k.ρ (segPoint A τ₂) = 0 at hzero₂
    refine ⟨τ₁, τ, τ₂, ?_, ?_, ?_, ?_, hzero₁, hneg, hzero₂⟩
    · rcases hτ₁.1.eq_or_lt with h | h
      · rw [← h, segPoint_zero] at hzero₁
        exact absurd hzero₁ (ne_of_gt u.interior.1)
      · exact h
    · rcases hτ₁.2.eq_or_lt with h | h
      · rw [h] at hzero₁
        exact absurd hzero₁ (ne_of_lt hneg)
      · exact h
    · rcases hτ₂.1.eq_or_lt with h | h
      · rw [← h] at hzero₂
        exact absurd hzero₂ (ne_of_lt hneg)
      · exact h
    · rcases hτ₂.2.eq_or_lt with h | h
      · rw [h, segPoint_one] at hzero₂
        exact absurd hzero₂ (ne_of_gt u.interior.2)
      · exact h

/-- The prediction image of the package family avoids
the exterior right wing loop entirely: predictions of
parent triples are interior, the left wing arc is
curve (height zero), and the rotated right wing arc
is exterior or an endpoint.  Joining therefore already
excludes separation, with no winding hypothesis. -/
theorem predImage_avoid_wingLoopRight
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0) :
    Disjoint (predPoint A '' T) (wingLoopRight A b s) := by
  rw [Set.disjoint_left]
  rintro q ⟨t, htT, rfl⟩ hqJ
  have hpos : 0 < k.ρ (predPoint A t) :=
    (u.parents.2 t htT).2.2
  rcases hqJ with ⟨x, -, hx⟩ | ⟨w, ⟨z, hz, rfl⟩, hw⟩
  · have hq : predPoint A t ∈ range A.γ := ⟨x, hx⟩
    have hzero : k.ρ (predPoint A t) = 0 :=
      (k.boundary _).mpr hq
    linarith
  · have hq : predPoint A t = -Complex.I * A.γ z := hw.symm
    by_cases hzc : z = A.c
    · have h1 : predPoint A t = 1 := by
        rw [hq, hzc, A.data.atC]; simp
      have hzero : k.ρ (predPoint A t) = 0 :=
        (k.boundary _).mpr ⟨b, by rw [h1, u.one]⟩
      linarith
    by_cases hzs : z = s
    · have h1 : predPoint A t = A.R := by
        rw [hq, hzs, u.last_mark]
        linear_combination -A.R * Complex.I_mul_I
      have hzero : k.ρ (predPoint A t) = 0 :=
        (k.boundary _).mpr ⟨A.r, by rw [h1, A.data.atR]⟩
      linarith
    · have hneg := hsign z
        ⟨hz.1.lt_of_ne' hzc, hz.2.lt_of_ne hzs⟩
      rw [← hq] at hneg
      linarith

/-- Mirror: the prediction image avoids the exterior
left wing loop. -/
theorem predImage_avoid_wingLoopLeft
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0) :
    Disjoint (predPoint A '' T) (wingLoopLeft A b s) := by
  rw [Set.disjoint_left]
  rintro q ⟨t, htT, rfl⟩ hqJ
  have hpos : 0 < k.ρ (predPoint A t) :=
    (u.parents.2 t htT).2.2
  rcases hqJ with ⟨x, -, hx⟩ | ⟨w, ⟨z, hz, rfl⟩, hw⟩
  · have hq : predPoint A t ∈ range A.γ := ⟨x, hx⟩
    have hzero : k.ρ (predPoint A t) = 0 :=
      (k.boundary _).mpr hq
    linarith
  · have hq : predPoint A t = Complex.I * A.γ z := hw.symm
    by_cases hzb : z = b
    · have h1 : predPoint A t = Complex.I := by
        rw [hq, hzb, u.one, mul_one]
      have hzero : k.ρ (predPoint A t) = 0 :=
        (k.boundary _).mpr ⟨A.c, by rw [h1, A.data.atC]⟩
      linarith
    by_cases hzr : z = A.r
    · have h1 : predPoint A t = Complex.I * A.R := by
        rw [hq, hzr, A.data.atR]
      have hzero : k.ρ (predPoint A t) = 0 :=
        (k.boundary _).mpr ⟨s, by rw [h1, u.last_mark]⟩
      linarith
    · have hneg := hsign z
        ⟨hz.1.lt_of_ne' hzb, hz.2.lt_of_ne hzr⟩
      rw [← hq] at hneg
      linarith

/-- Joining excludes separation of the exterior right
loop, unconditionally: the prediction image is a
preconnected set containing both predictions and
disjoint from the loop.  Common winding of the loop
around the predictions, whatever its value, is
therefore not a separation statement; separation is
the winding difference, and it already vanishes in
the only sense the package can state. -/
theorem not_separates_right_of_joining
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0) :
    ¬ SeparatesPredictions A (wingLoopRight A b s) := by
  intro hsep
  obtain ⟨q, hqim, hqJ⟩ := hsep (predPoint A '' T)
    (u.parents.1.image _ continuous_predPoint.continuousOn)
    ⟨(b, A.c, d), u.left, predPoint_left u⟩
    ⟨(A.r, s, d), u.right, predPoint_right u⟩
  exact Set.disjoint_left.mp
    (predImage_avoid_wingLoopRight u hsign) hqim hqJ

/-- Mirror: joining excludes separation of the exterior
left loop. -/
theorem not_separates_left_of_joining
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0) :
    ¬ SeparatesPredictions A (wingLoopLeft A b s) := by
  intro hsep
  obtain ⟨q, hqim, hqJ⟩ := hsep (predPoint A '' T)
    (u.parents.1.image _ continuous_predPoint.continuousOn)
    ⟨(b, A.c, d), u.left, predPoint_left u⟩
    ⟨(A.r, s, d), u.right, predPoint_right u⟩
  exact Set.disjoint_left.mp
    (predImage_avoid_wingLoopLeft u hsign) hqim hqJ

/-- The abstract pocket does not separate: a sphere
surrounding both predictions -- common winding `1`
around each, in the usual sense -- does not separate
them from each other, since the prediction segment
itself is a preconnected set containing both and
disjoint from the sphere.  Pocket position of both
predictions is therefore compatible with joining at
the level of separation; excluding the pocket needs
the Jordan fact that the wing loop's bounded face
misses the interior, which the `Sectors` axioms do
not state. -/
theorem not_separates_sphere :
    ¬ SeparatesPredictions A
      (Metric.sphere ((P + P * A.R) / 2) ‖P * A.R - P‖) := by
  intro hsep
  have hne : P * A.R - P ≠ 0 := by
    intro h
    have hPR : P * A.R = P := by
      have := sub_eq_zero.mp h
      exact this
    have hP : P ≠ 0 := by
      simp [P, Complex.ext_iff]
    have : A.R = 1 := by
      have h2 : P * A.R = P * 1 := by rw [hPR, mul_one]
      exact mul_left_cancel₀ hP h2
    exact A.ne this
  have hpos : 0 < ‖P * A.R - P‖ := norm_pos_iff.mpr hne
  obtain ⟨q, hqseg, hqJ⟩ := hsep (segment ℝ P (P * A.R))
    (convex_segment P (P * A.R)).isPreconnected
    (left_mem_segment ℝ P (P * A.R))
    (right_mem_segment ℝ P (P * A.R))
  obtain ⟨a, bb, ha, hb, hab, hq⟩ := hqseg
  have hdist : dist q ((P + P * A.R) / 2) ≤
      ‖P * A.R - P‖ / 2 := by
    rw [← hq]
    have heq : a • P + bb • (P * A.R) - (P + P * A.R) / 2 =
        (bb - 1 / 2) • (P * A.R - P) := by
      simp only [Complex.real_smul]
      push_cast
      have hab' : (a : ℂ) = 1 - bb := by
        have : a = 1 - bb := by linarith
        rw [this]; push_cast; ring
      rw [hab']
      ring
    rw [dist_eq_norm, heq, norm_smul]
    have hbb : |bb - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    calc ‖(bb - 1 / 2 : ℝ)‖ * ‖P * A.R - P‖
        = |bb - 1 / 2| * ‖P * A.R - P‖ := by
          rw [Real.norm_eq_abs]
      _ ≤ (1 / 2) * ‖P * A.R - P‖ :=
          mul_le_mul_of_nonneg_right hbb (norm_nonneg _)
      _ = ‖P * A.R - P‖ / 2 := by ring
  rw [Metric.mem_sphere] at hqJ
  linarith

/-- Contact order plus sign pattern does not force
coherence, in either order: the folded arc is compact,
preconnected, ordered, and sign-incoherent, and it
carries segment sign data `f` continuous with positive
endpoint values, negative between two zeros, with the
gap zero before the far zero -- and also with the far
zero before the gap zero.  So no contact-order lemma
at the formalism level, with either cyclic order,
excludes the protected incoherent branch; the order
observed in designs (far before gap) is design data,
not a package consequence. -/
theorem abstract_contact_order_incoherent :
    ∃ T : Set Triple, IsCompact T ∧ IsPreconnected T ∧
      ¬ SignCoherent T 0 ∧
      (∀ t ∈ T, t.2.2 < t.1 ∧ t.1 < t.2.1 ∧
        t.2.1 < t.2.2 + 1) ∧
      (∃ f : ℝ → ℝ, Continuous f ∧ 0 < f 0 ∧ 0 < f 1 ∧
        ∃ τg τf : ℝ, τg < τf ∧ f τg = 0 ∧ f τf = 0 ∧
          f ((τg + τf) / 2) < 0) ∧
      (∃ f : ℝ → ℝ, Continuous f ∧ 0 < f 0 ∧ 0 < f 1 ∧
        ∃ τg τf : ℝ, τf < τg ∧ f τg = 0 ∧ f τf = 0 ∧
          f ((τg + τf) / 2) < 0) := by
  refine ⟨foldFamily, ?_, foldFamily_preconnected,
    foldFamily_not_signCoherent, ?_, ?_, ?_⟩
  · exact isCompact_Icc.image foldArc_continuous
  · intro t ht
    exact foldFamily_order ht
  · refine ⟨fun τ => (τ - 1 / 3) * (τ - 2 / 3), by continuity,
      by norm_num, by norm_num, 1 / 3, 2 / 3, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · refine ⟨fun τ => (τ - 1 / 3) * (τ - 2 / 3), by continuity,
      by norm_num, by norm_num, 2 / 3, 1 / 3, by norm_num,
      by norm_num, by norm_num, by norm_num⟩

/-- Rotation exchanges the wing loops: `i • J_R = J_L`
as sets.  Pocket position of `J_R` at the predictions
is therefore pocket position of `J_L` at the rotated
predictions `iP, i(P*R)`, whose signed tests are exactly
the unknown sector signs of pass 32. -/
theorem rotate_wingLoopRight :
    (fun z => Complex.I * z) '' wingLoopRight A b s =
      wingLoopLeft A b s := by
  unfold wingLoopRight wingLoopLeft
  rw [image_union, image_image, image_image]
  have h1 : (fun x => Complex.I * (-Complex.I * x)) = id := by
    funext z
    simp only [id_eq]
    linear_combination -z * Complex.I_mul_I
  rw [h1, image_id, union_comm]

/-- Separation forces a third segment exit: if the
exterior right loop separates and the far contact is
off the loop, the segment has three distinct points
of signed test `≤ 0` -- the gap contact, the far
contact, and the loop exit of pass 35, distinct from
both contacts.  The far contact is always a second
exit distinct from the gap contact; separation is
only ever a third. -/
theorem exists_three_segment_nonpos_of_separates_right
    (u : UnitPair A k b s d T) (n : Transport.NoExtra A b s)
    (hsep : SeparatesPredictions A (wingLoopRight A b s))
    (hsign : ∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0)
    {x v : ℝ} (hx : x ∈ Ioo A.r A.c) (hv : v ∈ Ioo A.c (A.r + 1))
    (hgx : Inside P (P * A.R) (A.γ x))
    (hfv : Inside P (P * A.R) (A.γ v))
    (hfar : A.γ v ∉ wingLoopRight A b s) :
    ∃ q₁ q₂ q₃ : ℂ, q₁ ∈ segment ℝ P (P * A.R) ∧
      q₂ ∈ segment ℝ P (P * A.R) ∧
      q₃ ∈ segment ℝ P (P * A.R) ∧
      q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧
      k.ρ q₁ ≤ 0 ∧ k.ρ q₂ ≤ 0 ∧ k.ρ q₃ ≤ 0 := by
  obtain ⟨q, hqseg, hqJ, hqne, hqle⟩ :=
    exists_segment_nonpos_of_separates_right u n hsep hsign hx
  have hmem : ∀ {w : ℝ}, Inside P (P * A.R) (A.γ w) →
      A.γ w ∈ segment ℝ P (P * A.R) := by
    intro w hw
    obtain ⟨τ, hτ, hτeq⟩ := hw
    rw [hτeq]
    refine ⟨1 - τ, τ, by linarith [hτ.2], hτ.1.le, by ring, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    ring
  refine ⟨A.γ x, A.γ v, q, hmem hgx, hmem hfv, hqseg,
    A.inj x v (by linarith [hx.2, hv.1])
      (by linarith [hx.1, hv.2]),
    fun h => hqne h.symm,
    fun h => hfar (h ▸ hqJ),
    ((k.boundary _).mpr ⟨x, rfl⟩).le,
    ((k.boundary _).mpr ⟨v, rfl⟩).le, hqle⟩

end SquarePeg.PocketContactOrder
end
