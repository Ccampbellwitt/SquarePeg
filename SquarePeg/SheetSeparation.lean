import SquarePeg.WingWinding

/-!
# Double-spiral design / T-joining sheet separation

Thirty-third pass (December 25).  Pass 32 proved the wing
loops embedded and the integer couplings
`α - β⁽ⁱ⁾`, `β - α⁽⁺ⁱ⁾` (modulo rotated-prediction
avoidance), and killed every sector bound from coupling
alone: the tentacle sector `(k, 0)` and the double spiral
`u = v = k` are consistent with exact coupling.  The
remaining question was whether `T`-joining itself breaks
across spiral sheets, or a double-spiral design realizes
gap + `NoExtra` + interior predictions + `T`-joining +
incoherence at floored height/leg.

This pass formalizes the sheet-separation mechanism.  The
prediction map `q(t) = γ x + γ y - γ p` sends any
preconnected joining family to a preconnected set
containing `q(L) = P` and `q(Rr) = P * R`.  If the right
wing loop `J_R = γ[b,r] ∪ (-i γ[c,s])` separates `P` from
`P * R`, that image meets `J_R`; meeting `γ[b,r]` gives
height `0`, and meeting `-i γ[c,s]` gives height of the
right wing sign `σ_R` (zero at the endpoints `1, R`).
Opposite wing signs are proved (`UnitPair.opposite`), so
on the exterior-sign side every meeting point has height
`≤ 0`: no joining family inside the parent locus exists
when the exterior loop separates.  The mirror statement
holds for `J_L = γ[c,s] ∪ i γ[b,r]`.

Separation itself is winding: the coupling
`α - β⁽ⁱ⁾` is the winding difference
`wind_{J_R}(P) - wind_{J_R}(P * R)`, and no winding API
exists in Mathlib or the repo, so
`coupling ≠ 0 → separates` is isolated as the named
hypothesis `WingLoopWinding`, exactly as `JordanLoopBound`
was in pass 32.  Conditional on it, `T`-joining forces the
exterior coupling to vanish exactly
(`exterior_coupling_eq_zero`): the fat evasion
`β⁽ⁱ⁾ = α` (resp. `α⁽⁺ⁱ⁾ = β`) is necessary, and a tight
double spiral, whose couplings are both `1` with principal
rotated increments, cannot carry a `UnitPair` package
(`not_unitPair_of_couplings_ne_zero`).  Avoidance of the
rotated predictions, the pass-32 caveat for the integer
coupling, is automatic on the exterior wing
(`avoid_right_of_exterior`, `avoid_left_of_exterior`):
`γ z = iP` would give `ρ P = ρ (-i γ z) < 0`,
contradicting interior predictions.

Computationally (exact-arithmetic script, rerun in this
pass), starting from the split-lobe design (gap holds,
`T` not joined, reversed contact violating `NoExtra`),
moving the wing vertex removes the contact, and a grid of
`c--s` bulge insertions was searched for `T`-joining:
every admissible candidate kept the wall parents in
different locus components.  No realization was obtained;
the fat design remains the only route, and where it must
fail, if it fails, is simplicity/`NoExtra` for the rotated
fat arc.  Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.SheetSeparation
open Set Filter Topology Real SidePasting Transport Mirror Nested
  AlignedIncidence
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
  NonCollapseEnd ChartBundle PhaseHeightChart PhasePivotBound
  WingWinding
open scoped unitInterval ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- The prediction point (fourth corner) of a triple. -/
def predPoint (A : Reading) (t : Triple) : ℂ :=
  A.γ t.1 + A.γ t.2.1 - A.γ t.2.2

/-- Height is the signed test of the prediction point. -/
theorem height_eq_rho_predPoint (t : Triple) :
    height k t = k.ρ (predPoint A t) := rfl

theorem continuous_predPoint : Continuous (predPoint A) := by
  unfold predPoint
  exact ((A.cg.comp continuous_fst).add
    (A.cg.comp (continuous_fst.comp continuous_snd))).sub
    (A.cg.comp (continuous_snd.comp continuous_snd))

/-- The prediction at the left wall parent is `P`. -/
theorem predPoint_left (u : UnitPair A k b s d T) :
    predPoint A (b, A.c, d) = P := by
  unfold predPoint P
  rw [u.one, A.data.atC, u.origin]
  ring

/-- The prediction at the right wall parent is `P * R`. -/
theorem predPoint_right (u : UnitPair A k b s d T) :
    predPoint A (A.r, s, d) = P * A.R := by
  unfold predPoint P
  rw [A.data.atR, u.last_mark, u.origin]
  ring

/-- The right wing loop `γ[b,r] ∪ (-i γ[c,s])`, embedded
by pass 32 (`wing_loop_meet`). -/
def wingLoopRight (A : Reading) (b s : ℝ) : Set ℂ :=
  A.γ '' Icc b A.r ∪ (fun z => -Complex.I * z) '' (A.γ '' Icc A.c s)

/-- The left wing loop `γ[c,s] ∪ i γ[b,r]`. -/
def wingLoopLeft (A : Reading) (b s : ℝ) : Set ℂ :=
  A.γ '' Icc A.c s ∪ (fun z => Complex.I * z) '' (A.γ '' Icc b A.r)

/-- `J` separates the two wall predictions: every
preconnected set containing both meets `J`.  This is the
sheet-separation property a nonzero winding difference
would supply. -/
def SeparatesPredictions (A : Reading) (J : Set ℂ) : Prop :=
  ∀ Q : Set ℂ, IsPreconnected Q → P ∈ Q → P * A.R ∈ Q →
    (Q ∩ J).Nonempty

/-- The winding input, isolated as a named hypothesis:
nonzero coupling on a wing loop implies the loop separates
the predictions.  The coupling is the winding difference
of the embedded loop around `P` and `P * R`; no winding
API exists in Mathlib or the repo. -/
def WingLoopWinding (A : Reading) (b s : ℝ) : Prop :=
  ((A.φ A.r - A.φ b) - rotIncRight A s ≠ 0 →
    SeparatesPredictions A (wingLoopRight A b s)) ∧
  ((A.φ s - A.φ A.c) - rotIncLeft A b ≠ 0 →
    SeparatesPredictions A (wingLoopLeft A b s))

/-- Sheet separation, right form: if the right wing loop
separates the predictions and the right wing sign is
exterior, every preconnected family joining the wall
parents contains a triple of height `≤ 0`.  The
prediction image must meet the loop; meeting `γ[b,r]` is
height `0`, meeting `-i γ[c,s]` is exterior sign or an
endpoint `1, R` of height `0`. -/
theorem exists_height_nonpos_of_separates_right
    (u : UnitPair A k b s d T)
    (hsep : SeparatesPredictions A (wingLoopRight A b s))
    (hsign : ∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0)
    {T' : Set Triple} (hpre : IsPreconnected T')
    (hL : (b, A.c, d) ∈ T') (hR : (A.r, s, d) ∈ T') :
    ∃ t ∈ T', height k t ≤ 0 := by
  obtain ⟨q, ⟨t, htT, rfl⟩, hqJ⟩ := hsep (predPoint A '' T')
    (hpre.image _ continuous_predPoint.continuousOn)
    ⟨(b, A.c, d), hL, predPoint_left u⟩
    ⟨(A.r, s, d), hR, predPoint_right u⟩
  refine ⟨t, htT, ?_⟩
  rw [height_eq_rho_predPoint]
  rcases hqJ with ⟨x, -, hx⟩ | ⟨w, ⟨z, hz, rfl⟩, hw⟩
  · -- prediction on the left wing arc: height zero
    have : predPoint A t ∈ range A.γ := ⟨x, hx⟩
    exact le_of_eq ((k.boundary _).mpr this)
  · -- prediction on the rotated right wing arc
    have hq : predPoint A t = -Complex.I * A.γ z := hw.symm
    rw [hq]
    by_cases hzc : z = A.c
    · have h1 : -Complex.I * A.γ z = 1 := by
        rw [hzc, A.data.atC]
        simp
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

/-- Sheet separation, left form: mirror statement for the
left wing loop and exterior left wing sign. -/
theorem exists_height_nonpos_of_separates_left
    (u : UnitPair A k b s d T)
    (hsep : SeparatesPredictions A (wingLoopLeft A b s))
    (hsign : ∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0)
    {T' : Set Triple} (hpre : IsPreconnected T')
    (hL : (b, A.c, d) ∈ T') (hR : (A.r, s, d) ∈ T') :
    ∃ t ∈ T', height k t ≤ 0 := by
  obtain ⟨q, ⟨t, htT, rfl⟩, hqJ⟩ := hsep (predPoint A '' T')
    (hpre.image _ continuous_predPoint.continuousOn)
    ⟨(b, A.c, d), hL, predPoint_left u⟩
    ⟨(A.r, s, d), hR, predPoint_right u⟩
  refine ⟨t, htT, ?_⟩
  rw [height_eq_rho_predPoint]
  rcases hqJ with ⟨x, -, hx⟩ | ⟨w, ⟨z, hz, rfl⟩, hw⟩
  · have : predPoint A t ∈ range A.γ := ⟨x, hx⟩
    exact le_of_eq ((k.boundary _).mpr this)
  · have hq : predPoint A t = Complex.I * A.γ z := hw.symm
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

/-- No joining family inside the parent locus when the
right loop separates and the right sign is exterior:
height is strictly positive on the locus. -/
theorem not_joining_parent_of_separates_right
    (u : UnitPair A k b s d T)
    (hsep : SeparatesPredictions A (wingLoopRight A b s))
    (hsign : ∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0)
    {T' : Set Triple} (hpre : IsPreconnected T')
    (hsub : T' ⊆ parentLocus k)
    (hL : (b, A.c, d) ∈ T') (hR : (A.r, s, d) ∈ T') :
    False := by
  obtain ⟨t, htT, hle⟩ :=
    exists_height_nonpos_of_separates_right u hsep hsign hpre hL hR
  have hpos : 0 < height k t := (hsub htT).2.2
  linarith

/-- Mirror: no joining parent family when the left loop
separates and the left sign is exterior. -/
theorem not_joining_parent_of_separates_left
    (u : UnitPair A k b s d T)
    (hsep : SeparatesPredictions A (wingLoopLeft A b s))
    (hsign : ∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0)
    {T' : Set Triple} (hpre : IsPreconnected T')
    (hsub : T' ⊆ parentLocus k)
    (hL : (b, A.c, d) ∈ T') (hR : (A.r, s, d) ∈ T') :
    False := by
  obtain ⟨t, htT, hle⟩ :=
    exists_height_nonpos_of_separates_left u hsep hsign hpre hL hR
  have hpos : 0 < height k t := (hsub htT).2.2
  linarith

/-- `T`-joining forces the right coupling to vanish when
the right sign is exterior, conditional on the winding
hypothesis: the package's own family `T` is a joining
parent family, so the right loop cannot separate, so the
coupling cannot be nonzero.  The fat evasion
`β⁽ⁱ⁾ = α` is necessary. -/
theorem coupling_right_eq_zero_of_exterior
    (u : UnitPair A k b s d T)
    (hw : WingLoopWinding A b s)
    (hsign : ∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0) :
    (A.φ A.r - A.φ b) - rotIncRight A s = 0 := by
  by_contra hne
  exact not_joining_parent_of_separates_right u (hw.1 hne) hsign
    u.parents.1
    (parents_iff_subset_parentLocus.mp u.parents).2
    u.left u.right

/-- Mirror: `T`-joining forces the left coupling to vanish
when the left sign is exterior. -/
theorem coupling_left_eq_zero_of_exterior
    (u : UnitPair A k b s d T)
    (hw : WingLoopWinding A b s)
    (hsign : ∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0) :
    (A.φ s - A.φ A.c) - rotIncLeft A b = 0 := by
  by_contra hne
  exact not_joining_parent_of_separates_left u (hw.2 hne) hsign
    u.parents.1
    (parents_iff_subset_parentLocus.mp u.parents).2
    u.left u.right

/-- The exterior coupling vanishes, with the sign case
supplied by opposite wing signs: exactly one wing is
exterior, and `T`-joining forces that side's coupling to
zero.  Tentacle matching on the exterior side is a
consequence of joining, not of Jordan separation alone. -/
theorem exterior_coupling_eq_zero
    (u : UnitPair A k b s d T)
    (n : Transport.NoExtra A b s)
    (hw : WingLoopWinding A b s) :
    ((∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0) ∧
      (A.φ A.r - A.φ b) - rotIncRight A s = 0) ∨
    ((∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0) ∧
      (A.φ s - A.φ A.c) - rotIncLeft A b = 0) := by
  rcases u.opposite n with ⟨hleft, -⟩ | ⟨-, hright⟩
  · exact Or.inr ⟨fun t ht => by
      have := hleft t ht
      simpa using this, coupling_left_eq_zero_of_exterior u hw
      (fun t ht => by simpa using hleft t ht)⟩
  · exact Or.inl ⟨fun t ht => by
      have := hright t ht
      simpa using this, coupling_right_eq_zero_of_exterior u hw
      (fun t ht => by simpa using hright t ht)⟩

/-- A tight double spiral cannot carry the package: if both
couplings are nonzero (tight sector values are both `1`),
opposite signs put one loop on the exterior side, where
joining forces its coupling to vanish.  Conditional on
the winding hypothesis; the fat evasion, one coupling
exactly zero, is the only escape. -/
theorem not_unitPair_of_couplings_ne_zero
    (u : UnitPair A k b s d T)
    (n : Transport.NoExtra A b s)
    (hw : WingLoopWinding A b s)
    (hr : (A.φ A.r - A.φ b) - rotIncRight A s ≠ 0)
    (hl : (A.φ s - A.φ A.c) - rotIncLeft A b ≠ 0) :
    False := by
  rcases exterior_coupling_eq_zero u n hw with ⟨-, h⟩ | ⟨-, h⟩
  · exact hr h
  · exact hl h

/-- Avoidance is automatic on the exterior right wing:
the curve cannot pass through a rotated prediction
`iP` or `i(P*R)` there, since that would put the
interior prediction's signed test below zero.  This
supplies the pass-32 caveat for the integer coupling
exactly on the side where sheet separation applies. -/
theorem avoid_right_of_exterior
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0)
    {z : ℝ} (hz : z ∈ Ioo A.c s) :
    A.γ z ≠ Complex.I * P ∧ A.γ z ≠ Complex.I * (P * A.R) := by
  constructor
  · intro h
    have h1 : -Complex.I * A.γ z = P := by
      rw [h]
      linear_combination -P * Complex.I_mul_I
    have h2 := hsign z hz
    rw [h1] at h2
    exact absurd h2 (not_lt.mpr u.interior.1.le)
  · intro h
    have h1 : -Complex.I * A.γ z = P * A.R := by
      rw [h]
      linear_combination -(P * A.R) * Complex.I_mul_I
    have h2 := hsign z hz
    rw [h1] at h2
    exact absurd h2 (not_lt.mpr u.interior.2.le)

/-- Mirror avoidance on the exterior left wing. -/
theorem avoid_left_of_exterior
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0)
    {z : ℝ} (hz : z ∈ Ioo b A.r) :
    A.γ z ≠ -Complex.I * P ∧ A.γ z ≠ -Complex.I * (P * A.R) := by
  constructor
  · intro h
    have h1 : Complex.I * A.γ z = P := by
      rw [h]
      linear_combination -P * Complex.I_mul_I
    have h2 := hsign z hz
    rw [h1] at h2
    exact absurd h2 (not_lt.mpr u.interior.1.le)
  · intro h
    have h1 : Complex.I * A.γ z = P * A.R := by
      rw [h]
      linear_combination -(P * A.R) * Complex.I_mul_I
    have h2 := hsign z hz
    rw [h1] at h2
    exact absurd h2 (not_lt.mpr u.interior.2.le)

end SquarePeg.SheetSeparation
end
