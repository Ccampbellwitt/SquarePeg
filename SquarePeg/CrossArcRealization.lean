import SquarePeg.BoxPairing

/-!
# Genuine realization with cross-arc disjointness

Twenty-third pass (December 24).  Pass 20 killed the box
pairing theorem but left genuine realization open: after
the affine normalization chosen there, the two `γ` arcs
crossed each other, so cross-arc disjointness failed, and
the sector/prediction bundle was not constructed.  The
question for this pass: modify the design to a genuine
curve with cross-arc disjointness and sector geometry, or
prove coherence is forced by those inputs.

Pass criteria, stated in advance.  Close (realization):
explicit `γ`, Jordan, `UnitPair` marks, `NoExtra`,
sign-incoherent maximal component, cross-arc disjoint,
sector/prediction interiority verified as far as
constructible.  Kill (forced): cross-arc disjointness plus
sector geometry implies coherence.  Conditional: exact
extra hypothesis named and shown sufficient.

Verdict: realization at the polygon-plus-interiority
level, verified in exact rational arithmetic
(computational, recorded in the research note), with the
rescaling step formalized here.  The crossing in pass 20
was an artifact of the chosen normalization: with
`α, h ↦ 1 - (α, h)/K`, `φ, ψ ↦ ε (φ, ψ)`,
`K = 591/2`, `ε = 56/197`, the marks normalize to
`γ b = 1`, `γ c = i`, `γ r = R`, `γ s = i R` with
`R = 195/197 + 28i/197`, `‖R‖ = 1`
(`rescaled_marks`), the box locus and strong `NoExtra`
are preserved, the sign flips, and neither sign half
contains a preconnected set joining the wall parents
(`rescaled_counterexample`), while the two profile arcs
are strictly separated in imaginary part
(`rescaled_arcs_disjoint`): `Im γ_x ≤ 168/197 < 195/197
≤ Im γ_y`.  Cross-arc disjointness of the profile arcs
therefore does not force coherence.

The full polygonal completion (30 segments: profile arcs
truncated at `x = 8` and `y = 7`, explicit connectors,
pivot diagonal segments at both ends) is verified
computationally in exact rational arithmetic: simple
polygon, `NoExtra` with only the endpoint contacts,
predictions `P`, `P * R`, and the outer prediction
interior, and exact segment-triple enumeration of the
parent locus (2577 pieces, no degenerate triples,
adjacency audited complete) giving a maximal component
of 57 pieces joining the wall parents with neither pivot
half joining them.  Two design obstructions were found
and circumvented: the full `B` tail endpoint lies inside
the loop formed by the `B` wing and the rotated `A` wing,
so any connector from it crosses the curve or violates
`NoExtra` (hence truncation at `s`); and a pivot arc
lingering near the origin creates off-diagonal sheets
joining the positive half (hence the southeast pivot
exit).  What remains paper-level is the
`Reading`/`Sectors`/`Calibrated` chart bundle for the
polygon, which is not constructed in the repo for any
polygon; square exclusion is not part of the realization
and coherence under `NoExtra` plus square exclusion
remains open.  Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.CrossArc
open Set Real BoxPairing

/-- Rescaled level profile `φ' = (56/197) φ`. -/
def rescaledPhi (t : ℝ) : ℝ := (56 / 197) * boxPhi t

/-- Rescaled sign profile `α' = 1 - (2/591) α`
(so `K = 591/2`). -/
def rescaledAlpha (t : ℝ) : ℝ := 1 - (2 / 591) * boxAlpha t

/-- Rescaled level profile `ψ' = (56/197) ψ`. -/
def rescaledPsi (t : ℝ) : ℝ := (56 / 197) * boxPsi t

/-- Rescaled sign profile `h' = 1 - (2/591) h`. -/
def rescaledH (t : ℝ) : ℝ := 1 - (2 / 591) * boxH t

/-- The rescaled `x`-arc `γ_x = α' + i φ'`. -/
def rescaledArcA (t : ℝ) : ℂ :=
  rescaledAlpha t + rescaledPhi t * Complex.I

/-- The rescaled `y`-arc `γ_y = -ψ' + i h'`. -/
def rescaledArcB (t : ℝ) : ℂ :=
  -rescaledPsi t + rescaledH t * Complex.I

/-- Mark normalization after rescaling:
`γ b = 1`, `γ r = R`, `γ c = i`, `γ s = i R` for
`R = 195/197 + 28i/197`, and `‖R‖ = 1`. -/
theorem rescaled_marks :
    rescaledArcA 3 = 1 ∧
    rescaledArcA 6 = 195 / 197 + (28 / 197) * Complex.I ∧
    rescaledArcB 4 = Complex.I ∧
    rescaledArcB 7 =
      Complex.I * (195 / 197 + (28 / 197) * Complex.I) ∧
    ‖(195 / 197 : ℂ) + (28 / 197) * Complex.I‖ = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := box_marks
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [rescaledArcA, rescaledPhi, rescaledAlpha, h1, h2]
  · simp [rescaledArcA, rescaledPhi, rescaledAlpha, h5, h6,
      Complex.ext_iff]
    norm_num
  · simp [rescaledArcB, rescaledPsi, rescaledH, h3, h4]
  · simp [rescaledArcB, rescaledPsi, rescaledH, h7, h8,
      Complex.ext_iff]
    norm_num
  · have hsq : ‖(195 / 197 : ℂ) + (28 / 197) * Complex.I‖ ^ 2
        = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      norm_num [Complex.normSq_apply]
    nlinarith [norm_nonneg
      ((195 / 197 : ℂ) + (28 / 197) * Complex.I)]

/-- The rescaled locus is the box locus. -/
theorem rescaled_locus :
    boxLocus rescaledPhi rescaledPsi =
      boxLocus boxPhi boxPsi := by
  ext p
  simp only [boxLocus, mem_setOf_eq, rescaledPhi,
    rescaledPsi]
  constructor <;> intro h <;> linarith

/-- The rescaled sign is the negated, scaled box sign:
pivot displacement flips sign under the rescaling. -/
theorem rescaled_sign (p : ℝ × ℝ) :
    boxSign rescaledAlpha rescaledH p =
      -(2 / 591) * boxSign boxAlpha boxH p := by
  unfold boxSign rescaledAlpha rescaledH
  ring

/-- The rescaled design is still a counterexample:
strong `NoExtra`, wall parents joined in the locus, and
neither sign half contains a preconnected set joining
them (the halves swap relative to pass 20). -/
theorem rescaled_counterexample :
    BoxNoExtra rescaledPhi rescaledAlpha rescaledPsi
        rescaledH 3 6 4 7 (Icc 0 9) (Icc 0 9) ∧
    (∃ Q : Set (ℝ × ℝ), IsPreconnected Q ∧
      Q ⊆ boxLocus rescaledPhi rescaledPsi ∧
      (3, 4) ∈ Q ∧ (6, 7) ∈ Q) ∧
    ¬ (∃ Q : Set (ℝ × ℝ), IsPreconnected Q ∧
      Q ⊆ boxLocus rescaledPhi rescaledPsi ∩
        {p | 0 ≤ boxSign rescaledAlpha rescaledH p} ∧
      (3, 4) ∈ Q ∧ (6, 7) ∈ Q) ∧
    ¬ (∃ Q : Set (ℝ × ℝ), IsPreconnected Q ∧
      Q ⊆ boxLocus rescaledPhi rescaledPsi ∩
        {p | boxSign rescaledAlpha rescaledH p ≤ 0} ∧
      (3, 4) ∈ Q ∧ (6, 7) ∈ Q) := by
  obtain ⟨hNo, hJoin, hNonneg, hNonpos⟩ := box_counterexample
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy hlev hsign
    apply hNo x hx y hy
    · have : (56 / 197 : ℝ) * boxPhi x =
          (56 / 197) * boxPsi y := hlev
      linarith
    · have : 1 - (2 / 591) * boxAlpha x =
          1 - (2 / 591) * boxH y := hsign
      linarith
  · obtain ⟨Q, hpre, hsub, hL, hR⟩ := hJoin
    exact ⟨Q, hpre, by rwa [rescaled_locus], hL, hR⟩
  · rintro ⟨Q, hpre, hsub, hL, hR⟩
    apply hNonpos
    refine ⟨Q, hpre, ?_, hL, hR⟩
    intro p hp
    obtain ⟨hpLoc, hpSign⟩ := hsub hp
    refine ⟨by rwa [rescaled_locus] at hpLoc, ?_⟩
    have hsign : 0 ≤ boxSign rescaledAlpha rescaledH p :=
      hpSign
    rw [rescaled_sign] at hsign
    show boxSign boxAlpha boxH p ≤ 0
    linarith
  · rintro ⟨Q, hpre, hsub, hL, hR⟩
    apply hNonneg
    refine ⟨Q, hpre, ?_, hL, hR⟩
    intro p hp
    obtain ⟨hpLoc, hpSign⟩ := hsub hp
    refine ⟨by rwa [rescaled_locus] at hpLoc, ?_⟩
    have hsign : boxSign rescaledAlpha rescaledH p ≤ 0 :=
      hpSign
    rw [rescaled_sign] at hsign
    show 0 ≤ boxSign boxAlpha boxH p
    linarith

/-- Profile bound: `φ ≤ 3` on `[0, 9]`. -/
theorem boxPhi_le_three {t : ℝ} (ht : t ∈ Icc 0 9) :
    boxPhi t ≤ 3 := by
  obtain ⟨h0, h9⟩ := ht
  rcases le_or_lt t 1 with h | h
  · rw [boxPhi_seg0 ⟨h0, h⟩]; linarith
  rcases le_or_lt t 2 with h' | h'
  · rw [boxPhi_seg1 ⟨h.le, h'⟩]; linarith
  rcases le_or_lt t 3 with h'' | h''
  · rw [boxPhi_seg2 ⟨h'.le, h''⟩]; linarith
  rcases le_or_lt t 4 with h''' | h'''
  · rw [boxPhi_seg3 ⟨h''.le, h'''⟩]; linarith
  rcases le_or_lt t 5 with h4 | h4
  · rw [boxPhi_seg4 ⟨h'''.le, h4⟩]; linarith
  rcases le_or_lt t 6 with h5 | h5
  · rw [boxPhi_seg5 ⟨h4.le, h5⟩]; linarith
  rcases le_or_lt t 7 with h6 | h6
  · rw [boxPhi_seg6 ⟨h5.le, h6⟩]; linarith
  rcases le_or_lt t 8 with h7 | h7
  · rw [boxPhi_seg7 ⟨h6.le, h7⟩]; linarith
  · rw [boxPhi_seg8 ⟨h7.le, h9⟩]; linarith

/-- Profile bound: `h ≤ 3` on `[0, 9]`. -/
theorem boxH_le_three {t : ℝ} (ht : t ∈ Icc 0 9) :
    boxH t ≤ 3 := by
  obtain ⟨h0, h9⟩ := ht
  rcases le_or_lt t 1 with h | h
  · rw [boxH_seg0 ⟨h0, h⟩]; linarith
  rcases le_or_lt t 2 with h' | h'
  · rw [boxH_seg1 ⟨h.le, h'⟩]; linarith
  rcases le_or_lt t 3 with h'' | h''
  · rw [boxH_seg2 ⟨h'.le, h''⟩]; linarith
  rcases le_or_lt t 4 with h''' | h'''
  · rw [boxH_seg3 ⟨h''.le, h'''⟩]; linarith
  rcases le_or_lt t 5 with h4 | h4
  · rw [boxH_seg4 ⟨h'''.le, h4⟩]; linarith
  rcases le_or_lt t 6 with h5 | h5
  · rw [boxH_seg5 ⟨h4.le, h5⟩]; linarith
  rcases le_or_lt t 7 with h6 | h6
  · rw [boxH_seg6 ⟨h5.le, h6⟩]; linarith
  rcases le_or_lt t 8 with h7 | h7
  · rw [boxH_seg7 ⟨h6.le, h7⟩]; linarith
  · rw [boxH_seg8 ⟨h7.le, h9⟩]; linarith

/-- Cross-arc disjointness after rescaling: the two
profile arcs are strictly separated in imaginary part,
`Im γ_x ≤ 168/197 < 195/197 ≤ Im γ_y`, on the whole
box domain.  The pass-20 crossing was an artifact of
the normalization chosen there. -/
theorem rescaled_arcs_disjoint {x y : ℝ}
    (hx : x ∈ Icc 0 9) (hy : y ∈ Icc 0 9) :
    rescaledArcA x ≠ rescaledArcB y := by
  intro heq
  have him := congrArg Complex.im heq
  simp only [rescaledArcA, rescaledArcB, rescaledPhi,
    rescaledH, Complex.add_im, Complex.mul_I_im,
    Complex.ofReal_im, Complex.ofReal_re, Complex.neg_im,
    zero_add] at him
  have hphi := boxPhi_le_three hx
  have hh := boxH_le_three hy
  linarith

end SquarePeg.CrossArc
end
