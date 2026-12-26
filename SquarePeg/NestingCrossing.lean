import SquarePeg.FatRightWing

/-!
# Fat impossible via nesting / gap-arc crossing lemma

Thirty-fifth pass (December 25).  Pass 34 found fat
equality `β⁽ⁱ⁾ = α` already present in the split-lobe
design with `T`-joining failing, and the dumbbell
double-fat assembly failing nesting.  This pass asked
for the nesting lemma: the gap arc `γ[r,c]`, which
crosses the open segment `P--P*R` (pass 27), forced to
cross the right wing `γ[c,s]` or the rotated left wing
`iγ[b,r]` in any double-fat assembly with `T`-joining,
or fat + joining + incoherence impossible via nesting
and rotated-prediction signs.

The crossing statement as stated is false inside the
package, and for elementary reasons.  The gap arc meets
the right wing only at the shared endpoint `γ c`
(injectivity on a period, `gap_arc_meet_right_wing`),
and it meets neither rotated wing in its interior
(`gap_arc_avoid_rotated_left`,
`gap_arc_avoid_rotated_right`): a crossing
`γ u = i γ x` with `x ∈ (b, r)` is exactly what the left
`Clear` half of `NoExtra` forbids, and
`γ u = -i γ y` with `y ∈ (c, s)` is what the right half
forbids.  So no package curve exhibits the crossing;
the dumbbell assembly's crossings (classified by arc
pair in `research/2026-12-25-nesting-crossing.py`, float)
are precisely the forbidden ones -- two gap-arc /
right-wing crossings, one gap-arc crossing of each
rotated wing, plus left/right-wing and right-wing /
far-arc crossings -- while the admissible split-lobe
design has none.  Nesting failure in designs is the
shadow of these exclusions, not a crossing a package
curve can be forced into.  What a double-fat assembly
would need is a proof that the winding increments force
a crossing; that implication is exactly the missing
Jordan/winding input, and it is not supplied by the
phase machinery: the increments are argument lifts, and
argument gain alone does not locate arc intersections
(pass 30: `φ` is a `ψ`-difference with no height or
position content beyond interiority signs).

What is proved instead is the segment form of nesting.
The prediction segment `P--P*R` is itself a preconnected
set containing both predictions, so a separating wing
loop meets it (`segment_meets_wingLoopRight`,
`segment_meets_wingLoopLeft`), and the meeting point is
never the gap contact: the gap contact lies on neither
wing loop (`gap_contact_not_mem_wingLoopRight`,
`gap_contact_not_mem_wingLoopLeft`), by the same
injectivity and `NoExtra` exclusions.  Hence separation
forces a second, distinct contact of the segment with
the loop, on the wing arc or the rotated wing arc.
On the exterior-sign side that contact has
`ρ ≤ 0` (`exists_segment_nonpos_of_separates_right`,
mirror left): the segment itself exits the interior.
Segment interiority cannot substitute for interior
preconnectedness: the gap contact itself is a curve
point on the open segment, so `SegmentInterior` is
vacuous in the package
(`not_segmentInterior_of_gap_contact`).  The correct
statement is the separation form: separation on the
exterior side forces a second segment exit distinct
from the gap contact
(`exists_two_segment_nonpos_of_separates_exterior`).
Excluding that second exit is exactly excluding
separation -- interior connectedness or joining --
neither of which the package supplies.  Sector summary:
the `m = -1` fat sector is realized except for
`T`-joining (split-lobe, locus bottleneck), the `m = 0`
tight sector is killed conditional on `WingLoopWinding`
(pass 33), and the `m = +1` double-gain sector remains
open; even nesting impossibility there would not close
the protected branch without also handling the `m = -1`
joining failure.  Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.NestingCrossing
open Set Filter Topology Real SidePasting Transport Mirror Nested
  AlignedIncidence
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
  NonCollapseEnd ChartBundle PhaseHeightChart PhasePivotBound
  WingWinding SheetSeparation FatRightWing
open scoped unitInterval ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- The gap arc meets the right wing only at the shared
endpoint: `γ u = γ y` with `u ∈ [r, c]`, `y ∈ [c, s]`
forces `u = y = c`, by injectivity on a period.  A
gap-arc / right-wing crossing is impossible in the
package; the dumbbell assembly's two such crossings are
exactly what simplicity excludes. -/
theorem gap_arc_meet_right_wing (u : UnitPair A k b s d T)
    {x y : ℝ} (hx : x ∈ Icc A.r A.c) (hy : y ∈ Icc A.c s)
    (h : A.γ x = A.γ y) :
    x = A.c ∧ y = A.c := by
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd h (A.inj x y hlt (by linarith [hx.1, hy.2, hsd, hdb, u.br]))
  · constructor <;> linarith [hx.2, hy.1]
  · exact absurd h.symm
      (A.inj y x hgt (by linarith [hx.2, hy.1, hrc]))

/-- The gap arc avoids the rotated left wing interior:
`γ x ≠ i γ y` for `y ∈ (b, r)`, for every `x`.  This is
the left `Clear` half of `NoExtra` restated; a crossing
of the gap arc with `i γ[b,r]` away from the shared
endpoint `i` is impossible in the package. -/
theorem gap_arc_avoid_rotated_left
    (n : Transport.NoExtra A b s)
    {x y : ℝ} (hy : y ∈ Ioo b A.r) :
    A.γ x ≠ Complex.I * A.γ y :=
  fun h => n.1 y hy ⟨x, h⟩

/-- Mirror: the gap arc avoids the rotated right wing
interior, `γ x ≠ -i γ y` for `y ∈ (c, s)`, by the right
`Clear` half of `NoExtra`. -/
theorem gap_arc_avoid_rotated_right
    (n : Transport.NoExtra A b s)
    {x y : ℝ} (hy : y ∈ Ioo A.c s) :
    A.γ x ≠ -Complex.I * A.γ y :=
  fun h => n.2 y hy ⟨x, h⟩

/-- The gap contact lies on neither wing loop: a point
`γ u`, `u ∈ (r, c)`, is not in
`J_R = γ[b,r] ∪ (-i γ[c,s])`.  Meeting `γ[b,r]` is
excluded by injectivity, meeting `-i γ[c,s]` by the
right `Clear` half away from the endpoints, and the
endpoints `1, R` by injectivity against the marks. -/
theorem gap_contact_not_mem_wingLoopRight
    (u : UnitPair A k b s d T) (n : Transport.NoExtra A b s)
    {x : ℝ} (hx : x ∈ Ioo A.r A.c) :
    A.γ x ∉ wingLoopRight A b s := by
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  rintro (⟨y, hy, h⟩ | ⟨w, ⟨z, hz, rfl⟩, h⟩)
  · -- γ x = γ y with y ∈ [b, r], x ∈ (r, c): injectivity
    exact A.inj y x (by linarith [hy.2, hx.1])
      (by linarith [hy.1, hx.2, u.cs, hsd, hdb]) h
  · -- γ x = -i γ z with z ∈ [c, s]
    have hq : A.γ x = -Complex.I * A.γ z := h.symm
    by_cases hzc : z = A.c
    · rw [hzc, A.data.atC] at hq
      have h1 : A.γ x = 1 := by
        rw [hq]; simp
      exact A.inj b x (by linarith [hdb, hx.1, u.br])
        (by linarith [hx.2, u.cs, hsd, hdb]) (by rw [u.one, h1])
    by_cases hzs : z = s
    · rw [hzs, u.last_mark] at hq
      have h1 : A.γ x = A.R := by
        rw [hq]
        linear_combination -A.R * Complex.I_mul_I
      exact A.inj A.r x hx.1
        (by have hshort := A.data.short; linarith [hx.2])
        (by rw [A.data.atR, h1])
    · exact gap_arc_avoid_rotated_right n
        ⟨hz.1.lt_of_ne' hzc, hz.2.lt_of_ne hzs⟩ hq

/-- Mirror: the gap contact is not in
`J_L = γ[c,s] ∪ i γ[b,r]`. -/
theorem gap_contact_not_mem_wingLoopLeft
    (u : UnitPair A k b s d T) (n : Transport.NoExtra A b s)
    {x : ℝ} (hx : x ∈ Ioo A.r A.c) :
    A.γ x ∉ wingLoopLeft A b s := by
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  rintro (⟨y, hy, h⟩ | ⟨w, ⟨z, hz, rfl⟩, h⟩)
  · -- γ x = γ y with y ∈ [c, s], x ∈ (r, c): injectivity
    exact A.inj x y (by linarith [hx.2, hy.1])
      (by linarith [hx.1, hy.2, hsd, hdb, u.br]) h.symm
  · -- γ x = i γ z with z ∈ [b, r]
    have hq : A.γ x = Complex.I * A.γ z := h.symm
    by_cases hzb : z = b
    · rw [hzb, u.one, mul_one] at hq
      exact A.inj x A.c hx.2
        (by have hshort := A.data.short; linarith [hx.1, hrc])
        (by rw [hq, A.data.atC])
    by_cases hzr : z = A.r
    · rw [hzr, A.data.atR] at hq
      exact A.inj x s (by linarith [hx.2, u.cs])
        (by linarith [hx.1, hsd, hdb, u.br])
        (by rw [hq, u.last_mark])
    · exact gap_arc_avoid_rotated_left n
        ⟨hz.1.lt_of_ne' hzb, hz.2.lt_of_ne hzr⟩ hq

/-- The gap arc meets the right wing loop only at `R`:
`γ x ∈ J_R` with `x ∈ [r, c]` forces `x = r`.  Interior
points are excluded by `gap_contact_not_mem_wingLoopRight`
and the endpoint `c` by injectivity against the marks
(`γ c = i` is neither `1` nor `R` on the loop strands,
and the rotated strand cases are the same exclusions).
Hence a forced gap-arc crossing of the loop is
equivalent to impossibility of the configuration; there
is no intermediate crossing conclusion in the package. -/
theorem gap_arc_meet_wingLoopRight
    (u : UnitPair A k b s d T) (n : Transport.NoExtra A b s)
    {x : ℝ} (hx : x ∈ Icc A.r A.c)
    (h : A.γ x ∈ wingLoopRight A b s) :
    x = A.r := by
  rcases hx.1.eq_or_lt with hr | hr
  · exact hr.symm
  rcases hx.2.eq_or_lt with hc | hc
  · -- x = c: γ c = i ∉ J_R by the same strand exclusions
    exfalso
    obtain ⟨hdb, hrc, hsd⟩ := u.axes
    rcases h with ⟨y, hy, hyx⟩ | ⟨w, ⟨z, hz, rfl⟩, hw⟩
    · exact A.inj y A.c (by linarith [hy.2, hrc])
        (by linarith [hy.1, u.cs, hsd, hdb])
        (by rw [hyx, hc])
    · have hq : A.γ x = -Complex.I * A.γ z := hw.symm
      by_cases hzc : z = A.c
      · rw [hzc, A.data.atC] at hq
        have h1 : A.γ x = 1 := by rw [hq]; simp
        exact A.inj b x (by linarith [hdb, hr, u.br])
          (by linarith [hx.2, u.cs, hsd, hdb])
          (by rw [u.one, h1])
      by_cases hzs : z = s
      · rw [hzs, u.last_mark] at hq
        have h1 : A.γ x = A.R := by
          rw [hq]
          linear_combination -A.R * Complex.I_mul_I
        exact A.inj A.r x hr
          (by have hshort := A.data.short; linarith [hx.2])
          (by rw [A.data.atR, h1])
      · exact gap_arc_avoid_rotated_right n
          ⟨hz.1.lt_of_ne' hzc, hz.2.lt_of_ne hzs⟩ hq
  · exact absurd h
      (gap_contact_not_mem_wingLoopRight u n ⟨hr, hc⟩)

/-- Mirror: the gap arc meets the left wing loop only
at `i`, i.e. `γ x ∈ J_L` with `x ∈ [r, c]` forces
`x = c`. -/
theorem gap_arc_meet_wingLoopLeft
    (u : UnitPair A k b s d T) (n : Transport.NoExtra A b s)
    {x : ℝ} (hx : x ∈ Icc A.r A.c)
    (h : A.γ x ∈ wingLoopLeft A b s) :
    x = A.c := by
  rcases hx.2.eq_or_lt with hc | hc
  · exact hc
  rcases hx.1.eq_or_lt with hr | hr
  · exfalso
    obtain ⟨hdb, hrc, hsd⟩ := u.axes
    rcases h with ⟨y, hy, hyx⟩ | ⟨w, ⟨z, hz, rfl⟩, hw⟩
    · exact A.inj A.r y (by linarith [hrc, hy.1])
        (by linarith [hy.2, hsd, hdb, u.br])
        (by rw [hr]; exact hyx.symm)
    · have hq : A.γ x = Complex.I * A.γ z := hw.symm
      by_cases hzb : z = b
      · rw [hzb, u.one, mul_one] at hq
        exact A.inj x A.c hc
          (by have hshort := A.data.short; linarith [hr, hrc])
          (by rw [hq, A.data.atC])
      by_cases hzr : z = A.r
      · rw [hzr, A.data.atR] at hq
        exact A.inj x s (by linarith [hc, u.cs])
          (by linarith [hr, hsd, hdb, u.br])
          (by rw [hq, u.last_mark])
      · exact gap_arc_avoid_rotated_left n
          ⟨hz.1.lt_of_ne' hzb, hz.2.lt_of_ne hzr⟩ hq
  · exact absurd h
      (gap_contact_not_mem_wingLoopLeft u n ⟨hr, hc⟩)

/-- The prediction segment is preconnected and contains
both predictions, so a separating right wing loop meets
it.  This is sheet separation applied to the segment
itself rather than to a joining family. -/
theorem segment_meets_wingLoopRight
    (hsep : SeparatesPredictions A (wingLoopRight A b s)) :
    (segment ℝ P (P * A.R) ∩ wingLoopRight A b s).Nonempty :=
  hsep _ (convex_segment P (P * A.R)).isPreconnected
    (left_mem_segment ℝ P (P * A.R))
    (right_mem_segment ℝ P (P * A.R))

/-- Mirror: a separating left wing loop meets the
prediction segment. -/
theorem segment_meets_wingLoopLeft
    (hsep : SeparatesPredictions A (wingLoopLeft A b s)) :
    (segment ℝ P (P * A.R) ∩ wingLoopLeft A b s).Nonempty :=
  hsep _ (convex_segment P (P * A.R)).isPreconnected
    (left_mem_segment ℝ P (P * A.R))
    (right_mem_segment ℝ P (P * A.R))

/-- Separation on the exterior right side forces the
prediction segment to exit the interior at a point
distinct from every gap contact: the segment meets
`J_R`, the meeting point is not a gap contact, and its
signed test is `≤ 0` -- zero on the wing arc and at the
rotated endpoints `1, R`, negative on the rotated wing
interior by the exterior sign. -/
theorem exists_segment_nonpos_of_separates_right
    (u : UnitPair A k b s d T) (n : Transport.NoExtra A b s)
    (hsep : SeparatesPredictions A (wingLoopRight A b s))
    (hsign : ∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0)
    {x : ℝ} (hx : x ∈ Ioo A.r A.c) :
    ∃ q ∈ segment ℝ P (P * A.R),
      q ∈ wingLoopRight A b s ∧ q ≠ A.γ x ∧ k.ρ q ≤ 0 := by
  obtain ⟨q, hqseg, hqJ⟩ := segment_meets_wingLoopRight hsep
  refine ⟨q, hqseg, hqJ,
    fun h => gap_contact_not_mem_wingLoopRight u n hx (h ▸ hqJ), ?_⟩
  rcases hqJ with ⟨y, -, hy⟩ | ⟨w, ⟨z, hz, rfl⟩, hw⟩
  · exact le_of_eq ((k.boundary q).mpr ⟨y, hy⟩)
  · have hq : q = -Complex.I * A.γ z := hw.symm
    rw [hq]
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

/-- Mirror: separation on the exterior left side forces
the segment to exit the interior away from the gap
contact. -/
theorem exists_segment_nonpos_of_separates_left
    (u : UnitPair A k b s d T) (n : Transport.NoExtra A b s)
    (hsep : SeparatesPredictions A (wingLoopLeft A b s))
    (hsign : ∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0)
    {x : ℝ} (hx : x ∈ Ioo A.r A.c) :
    ∃ q ∈ segment ℝ P (P * A.R),
      q ∈ wingLoopLeft A b s ∧ q ≠ A.γ x ∧ k.ρ q ≤ 0 := by
  obtain ⟨q, hqseg, hqJ⟩ := segment_meets_wingLoopLeft hsep
  refine ⟨q, hqseg, hqJ,
    fun h => gap_contact_not_mem_wingLoopLeft u n hx (h ▸ hqJ), ?_⟩
  rcases hqJ with ⟨y, -, hy⟩ | ⟨w, ⟨z, hz, rfl⟩, hw⟩
  · exact le_of_eq ((k.boundary q).mpr ⟨y, hy⟩)
  · have hq : q = Complex.I * A.γ z := hw.symm
    rw [hq]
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

/-- The open prediction segment is interior.  Named
hypothesis: one segment, not the whole interior, so
strictly weaker than interior preconnectedness as a
statement -- but see
`not_segmentInterior_of_gap_contact`: the gap contact
is a curve point on the open segment, so the hypothesis
is in fact vacuous in the package.  Recorded to make
that vacuity, and its exact consequence, explicit. -/
def SegmentInterior (A : Reading) (k : Sectors A.γ) : Prop :=
  ∀ q ∈ segment ℝ P (P * A.R), q ≠ P → q ≠ P * A.R →
    0 < k.ρ q

/-- `SegmentInterior` is vacuous in the package: the gap
contact `γ u`, `u ∈ (r, c)`, lies on the open segment
`P--P*R` and has signed test zero.  So segment
interiority cannot be the missing input; the segment
always exits the interior at least at the gap contact,
and separation forces a second exit point distinct from
it (`exists_segment_nonpos_of_separates_right`). -/
theorem not_segmentInterior_of_gap_contact
    (_u : UnitPair A k b s d T) :
    ¬ SegmentInterior A k := by
  obtain ⟨x, hx, t, ht, htx⟩ := (segment_contacts_of_reading A).1
  intro hseg
  have hmem : A.γ x ∈ segment ℝ P (P * A.R) := by
    rw [htx]
    refine ⟨1 - t, t, by linarith [ht.2], ht.1.le, by ring, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    ring
  have hneP : A.γ x ≠ P := (A.data.valid x).1
  have hnePR : A.γ x ≠ P * A.R := (A.data.valid x).2.1
  have hpos := hseg _ hmem hneP hnePR
  have hzero : k.ρ (A.γ x) = 0 := (k.boundary _).mpr ⟨x, rfl⟩
  linarith

/-- Packaging with opposite wing signs: whichever side
is exterior, if that side's loop separates then the
prediction segment has two distinct exit points with
signed test `≤ 0` -- the gap contact itself and a
second point on the separating loop.  Nesting in the
package is therefore not a gap-arc crossing (there are
none) but a second segment exit forced by separation;
excluding it is exactly excluding separation, i.e.
interior connectedness or joining, neither of which the
package supplies. -/
theorem exists_two_segment_nonpos_of_separates_exterior
    (u : UnitPair A k b s d T) (n : Transport.NoExtra A b s)
    (hsepR : SeparatesPredictions A (wingLoopRight A b s))
    (hsepL : SeparatesPredictions A (wingLoopLeft A b s)) :
    ∃ q₁ q₂ : ℂ, q₁ ∈ segment ℝ P (P * A.R) ∧
      q₂ ∈ segment ℝ P (P * A.R) ∧ q₁ ≠ q₂ ∧
      k.ρ q₁ ≤ 0 ∧ k.ρ q₂ ≤ 0 := by
  obtain ⟨x, hx, t, ht, htx⟩ := (segment_contacts_of_reading A).1
  have hmem : A.γ x ∈ segment ℝ P (P * A.R) := by
    rw [htx]
    refine ⟨1 - t, t, by linarith [ht.2], ht.1.le, by ring, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    ring
  have hzero : k.ρ (A.γ x) = 0 := (k.boundary _).mpr ⟨x, rfl⟩
  rcases u.opposite n with ⟨hleft, -⟩ | ⟨-, hright⟩
  · obtain ⟨q, hqseg, -, hqne, hqle⟩ :=
      exists_segment_nonpos_of_separates_left u n hsepL
        (fun t ht => by
          have h := hleft t ht
          simpa using h) hx
    exact ⟨A.γ x, q, hmem, hqseg,
      fun h => hqne h.symm, hzero.le, hqle⟩
  · obtain ⟨q, hqseg, -, hqne, hqle⟩ :=
      exists_segment_nonpos_of_separates_right u n hsepR
        (fun t ht => by
          have h := hright t ht
          simpa using h) hx
    exact ⟨A.γ x, q, hmem, hqseg,
      fun h => hqne h.symm, hzero.le, hqle⟩

end SquarePeg.NestingCrossing
end
