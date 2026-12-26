import SquarePeg.SheetSeparation

/-!
# Fat right-wing polygon

Thirty-fourth pass (December 25).  Pass 33 formalized
sheet separation: a separating exterior wing loop blocks
every joining family at height `≤ 0`, so conditional on
the winding hypothesis `WingLoopWinding`, `T`-joining
forces the exterior coupling to vanish -- the fat evasion
`β⁽ⁱ⁾ = α` is necessary.  This pass asked for the
converse direction as an explicit design: a polygon with
`β⁽ⁱ⁾ = α`, simple, `NoExtra`-clean, interior
predictions, gap crossings, `T`-joining, and halves
unjoined, realizing protected incoherence modulo the
chart bundle; or a proof that the fat design is
impossible.

The first finding is that fat equality itself is not the
hard part: the split-lobe design of passes 29/33 already
satisfies `α = β⁽ⁱ⁾ = -1/4` (and `β = α⁽⁺ⁱ⁾ = 1/4`),
with gap crossings, interior predictions, and -- after
moving the wing vertex -- endpoint-only contacts, yet
`T`-joining fails there.  Coupling zero is necessary,
not sufficient, and the missing content is exactly the
joining route, whose prediction image must travel from
`P` to `P * R` inside the interior.  That observation
has a clean formal form, proved here: if the interior
`{z | 0 < k.ρ z}` is preconnected, it is itself a
preconnected set containing both predictions and disjoint
from the exterior wing loop, so the loop does not
separate (`not_separates_right_of_interior_preconnected`
and its mirror).  Conditional on `WingLoopWinding`, the
exterior coupling therefore vanishes
(`exterior_coupling_eq_zero_of_interior_preconnected`)
without using `T`-joining at all: fat equality on the
exterior side is a consequence of interior
connectedness plus winding, and the genuinely missing
Jordan input is isolated as preconnectedness of the
interior, which the `Sectors` axioms do not state.
Contrapositively, a separating exterior loop forces the
interior to be disconnected
(`not_interior_preconnected_of_separates_right`): sheet
separation and interior connectedness are the two sides
of the same Jordan coin, and neither is available in
the package.

Computationally (float search script, rerun in this
pass), a bottleneck-guided search over admissible
candidates (simple, `NoExtra` contacts endpoint-only,
predictions interior, one segment crossing per arc)
found no `T`-joining candidate: 800 random perturbations
of the split-lobe design gave 129 admissible with best
bottleneck `0.0107`, and hill-climbing rounds (167, 161,
229, 173 admissible) drove the bottleneck down through
`0.0005` to `0.00013` without attaining joining -- the
direct locus route's prediction segment grazes a
far-arc strand, and the bottleneck approaches `0` in
this design family without reaching it.  The dumbbell
arc with double-fat increments `α = β⁽ⁱ⁾ = 3/4`,
`β = 5/4` exists in isolation but full-polygon assembly
failed nesting: simplicity crossings, interior rotated
contacts, and `P * R` leaving the interior.  No
realization was obtained, and no impossibility proof
either: a threaded spiral corridor remains the possible
escape, and the nesting lemma -- the gap arc forced to
cross the right wing or the rotated left wing -- is the
exact missing step.  Route (2), C4, and ROOT remain
open.
-/

noncomputable section
namespace SquarePeg.FatRightWing
open Set Filter Topology Real SidePasting Transport Mirror Nested
  AlignedIncidence
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
  NonCollapseEnd ChartBundle PhaseHeightChart PhasePivotBound
  WingWinding SheetSeparation
open scoped unitInterval ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- The interior of the sector test: where height is
positive.  The prediction image of any joining parent
family lies here; Jordan geometry would make it
preconnected, but the `Sectors` axioms do not state
that. -/
def interiorSet (k : Sectors A.γ) : Set ℂ :=
  {z | 0 < k.ρ z}

/-- Interior preconnectedness blocks right sheet
separation: the interior contains both predictions
(`UnitPair.interior`), is disjoint from the left wing
arc (height zero on the curve), and is disjoint from
the rotated right wing arc in the exterior-sign case
(height negative there, zero at the endpoints `1, R`).
So it witnesses non-separation directly, with no
joining family involved. -/
theorem not_separates_right_of_interior_preconnected
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0)
    (hint : IsPreconnected (interiorSet k)) :
    ¬ SeparatesPredictions A (wingLoopRight A b s) := by
  intro hsep
  obtain ⟨q, hqint, hqJ⟩ := hsep (interiorSet k) hint
    u.interior.1 u.interior.2
  rcases hqJ with ⟨x, -, hx⟩ | ⟨w, ⟨z, hz, rfl⟩, hw⟩
  · -- q on the left wing arc: height zero, not interior
    have hq : q ∈ range A.γ := ⟨x, hx⟩
    have : k.ρ q = 0 := (k.boundary q).mpr hq
    exact absurd this (ne_of_gt hqint)
  · -- q on the rotated right wing arc
    have hq : q = -Complex.I * A.γ z := hw.symm
    by_cases hzc : z = A.c
    · have h1 : q = 1 := by
        rw [hq, hzc, A.data.atC]
        simp
      have : k.ρ q = 0 :=
        (k.boundary q).mpr ⟨b, by rw [h1, u.one]⟩
      exact absurd this (ne_of_gt hqint)
    by_cases hzs : z = s
    · have h1 : q = A.R := by
        rw [hq, hzs, u.last_mark]
        linear_combination -A.R * Complex.I_mul_I
      have : k.ρ q = 0 :=
        (k.boundary q).mpr ⟨A.r, by rw [h1, A.data.atR]⟩
      exact absurd this (ne_of_gt hqint)
    · have hneg := hsign z
        ⟨hz.1.lt_of_ne' hzc, hz.2.lt_of_ne hzs⟩
      rw [← hq] at hneg
      exact absurd hqint (not_lt.mpr hneg.le)

/-- Mirror: interior preconnectedness blocks left sheet
separation in the exterior-left-sign case. -/
theorem not_separates_left_of_interior_preconnected
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0)
    (hint : IsPreconnected (interiorSet k)) :
    ¬ SeparatesPredictions A (wingLoopLeft A b s) := by
  intro hsep
  obtain ⟨q, hqint, hqJ⟩ := hsep (interiorSet k) hint
    u.interior.1 u.interior.2
  rcases hqJ with ⟨x, -, hx⟩ | ⟨w, ⟨z, hz, rfl⟩, hw⟩
  · have hq : q ∈ range A.γ := ⟨x, hx⟩
    have : k.ρ q = 0 := (k.boundary q).mpr hq
    exact absurd this (ne_of_gt hqint)
  · have hq : q = Complex.I * A.γ z := hw.symm
    by_cases hzb : z = b
    · have h1 : q = Complex.I := by
        rw [hq, hzb, u.one, mul_one]
      have : k.ρ q = 0 :=
        (k.boundary q).mpr ⟨A.c, by rw [h1, A.data.atC]⟩
      exact absurd this (ne_of_gt hqint)
    by_cases hzr : z = A.r
    · have h1 : q = Complex.I * A.R := by
        rw [hq, hzr, A.data.atR]
      have : k.ρ q = 0 :=
        (k.boundary q).mpr ⟨s, by rw [h1, u.last_mark]⟩
      exact absurd this (ne_of_gt hqint)
    · have hneg := hsign z
        ⟨hz.1.lt_of_ne' hzb, hz.2.lt_of_ne hzr⟩
      rw [← hq] at hneg
      exact absurd hqint (not_lt.mpr hneg.le)

/-- Fat equality on the exterior side from interior
connectedness: conditional on the winding hypothesis,
preconnectedness of the interior forces the exterior
coupling to vanish, with the sign case from opposite
wing signs.  Unlike pass 33's
`exterior_coupling_eq_zero`, `T`-joining is not used --
only that both predictions are interior.  The fat
evasion `β⁽ⁱ⁾ = α` is therefore a Jordan-connectedness
consequence, not a joining consequence; what joining
adds beyond it is exactly what the split-lobe design
shows to be missing. -/
theorem exterior_coupling_eq_zero_of_interior_preconnected
    (u : UnitPair A k b s d T)
    (n : Transport.NoExtra A b s)
    (hw : WingLoopWinding A b s)
    (hint : IsPreconnected (interiorSet k)) :
    ((∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0) ∧
      (A.φ A.r - A.φ b) - rotIncRight A s = 0) ∨
    ((∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0) ∧
      (A.φ s - A.φ A.c) - rotIncLeft A b = 0) := by
  rcases u.opposite n with ⟨hleft, -⟩ | ⟨-, hright⟩
  · refine Or.inr ⟨fun t ht => by simpa using hleft t ht, ?_⟩
    by_contra hne
    exact not_separates_left_of_interior_preconnected u
      (fun t ht => by simpa using hleft t ht) hint (hw.2 hne)
  · refine Or.inl ⟨fun t ht => by simpa using hright t ht, ?_⟩
    by_contra hne
    exact not_separates_right_of_interior_preconnected u
      (fun t ht => by simpa using hright t ht) hint (hw.1 hne)

/-- Contrapositive packaging: a separating right wing
loop in the exterior-sign case forces the interior to
be disconnected.  Sheet separation and interior
connectedness are the two sides of the same Jordan
coin; the package contains neither. -/
theorem not_interior_preconnected_of_separates_right
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0)
    (hsep : SeparatesPredictions A (wingLoopRight A b s)) :
    ¬ IsPreconnected (interiorSet k) :=
  fun hint =>
    not_separates_right_of_interior_preconnected u hsign hint hsep

/-- Mirror contrapositive for the left wing loop. -/
theorem not_interior_preconnected_of_separates_left
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0)
    (hsep : SeparatesPredictions A (wingLoopLeft A b s)) :
    ¬ IsPreconnected (interiorSet k) :=
  fun hint =>
    not_separates_left_of_interior_preconnected u hsign hint hsep

end SquarePeg.FatRightWing
end
