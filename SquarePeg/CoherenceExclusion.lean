import SquarePeg.SignCrossingBridge
import SquarePeg.ChartBundle

/-!
# Coherence from `NoExtra` plus square exclusion?

Twenty-sixth pass (December 24).  Pass 23 realized sign
incoherence under `NoExtra` at polygon level (modulo the
chart bundle, whose `Reading.gap` field pass 25 showed
false for that polygon), and pass 24 proved the quarantine:
under square exclusion the equation component at the wall
parent equals the maximal parent component, and height
infimum zero at positive leg produces a square.  This pass
attacks the remaining statement directly: sign-incoherent
maximal component plus `NoExtra` plus the package should
manufacture an inscribed square, equivalently square
exclusion should force sign coherence.

Pass criteria, stated in advance.  Close: incoherence plus
`NoExtra` plus package produces a square.  Kill:
incoherence plus `NoExtra` plus square exclusion is
consistent as far as realizable, or coherence is shown
equivalent to square existence in the component, so there
is no reduction.  Conditional: the exact extra hypothesis
named and shown sufficient.

Verdict: conditional, with the formalism-level route killed
and the exact remaining configuration packaged.  Three
points.  First, square exclusion does give a genuine
protection statement the earlier passes had only at a fixed
wall slice: on the part of the parent locus with leg at
least `δ > 0`, height has a positive floor depending on
`δ` (`height_floor_on_leg_floor_of_no_square`), at varying
pivot.  So under square exclusion every height-to-zero
sequence in the maximal component collapses in leg; the
non-collapse end of pass 24 is the *only* way incoherence
could manufacture a square through height, and nothing in
the incoherence data (outer-fold extra triple, opposite
pivot excursions) forces such an end.  Second, the full
configuration that a counterexample would have to realize
is packaged in
`coherent_or_square_or_protected_incoherent`: coherent, or
a square, or incoherent with outer-fold extra triple, both
pivot signs, height floors on every leg-floored part, and
collapse-only ends.  Third, that third branch is consistent
at the level of every constraint on the family `T` that the
package formalism expresses: the folded arc of pass 19 is
compact, preconnected, ordered, sign-incoherent, has its
extra wall triple in the straddling outer region `NoExtra`
permits, and carries continuous height and leg functions
with floors `1` (`abstract_protected_incoherent`).  So no
argument from `T`-topology, order, region restriction,
compactness, and height/leg floors can close the pass; the
missing input is the linkage between pivot excursions and
height through genuine `γ` sector geometry, or a repaired
realization showing even that linkage does not force
coherence without square exclusion used at full Toeplitz
strength.  Note the logical position: incoherent implies
square is implied by Toeplitz but does not imply it
(coherent components coexist with squares, pass 16), so it
is a genuine reduction step, not a circular restatement;
it is simply not forced by any formalism isolated so far.
Modulo the coherent branch downstream
(`common_of_halfSubfamily` and the quartet machinery), it
is exactly the incoherent subcase of the conjecture.  Two
sharpenings from independent analysis.  First, the right
target is `HalfSubfamily`, not coherence of the whole
maximal component: a dangling branch can disconnect a half
while the wall parents still join in it, so
`¬ SignCoherent` is weaker than the meaningful
incoherence, parents separated in both halves
(`not_signCoherent_of_not_halfSubfamily`); the trichotomy
below is therefore also stated with `HalfSubfamily`.
Second, the one identified input with discriminating
power is `Reading.gap`: the pass-23 polygon fails exactly
there (pass 25), so either `gap + NoExtra` forces a
half-subfamily by a winding argument coupling phase to
pivot separation -- square exclusion possibly unnecessary
for this step -- or a repaired polygon crossing `P--P*R`
on the `r--c` arc gives a genuine incoherent package and
exclusion must enter essentially, by descent or a global
argument.  Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.CoherenceExclusion
open Set Filter Topology SidePasting Transport Mirror Nested
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ}
variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- Protection at varying pivot: under square exclusion,
height has a positive floor on the leg-floored part of the
parent locus.  This is the pass-15 height-floor/leg-floor
equivalence promoted from a fixed wall slice to the whole
locus, via the pass-24 integer-shift compactness.  Every
height-to-zero sequence therefore collapses in leg: a
non-collapse end is exactly what square exclusion forbids,
and exactly what incoherence would have to force. -/
theorem height_floor_on_leg_floor_of_no_square
    (hcal : Calibrated a)
    (hnosq : ¬ Exchange.HasCenteredSquare (range γ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ t ∈ parentLocus a,
      δ ≤ legLength γ t → ε ≤ height a t := by
  by_contra hcon
  push_neg at hcon
  -- Choose triples with leg at least `δ` and height
  -- below `1 / (n + 1)`.
  have hex : ∀ n : ℕ, ∃ t ∈ parentLocus a,
      δ ≤ legLength γ t ∧ height a t < 1 / (n + 1 : ℝ) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨t, ht, hleg, hheight⟩ := hcon _ hpos
    exact ⟨t, ht, hleg, hheight⟩
  choose t ht hleg hheight using hex
  apply hnosq
  refine square_of_height_tendsto_zero_leg_floor hcal hδ ht
    ?_ hleg
  -- Height is positive on the locus and squeezed to zero.
  have hpos : ∀ n, 0 < height a (t n) :=
    fun n => (ht n).2.2
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1))
      atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim
    (fun n => (hpos n).le) (fun n => (hheight n).le)

/-- The exact trichotomy this pass isolates.  For the
maximal component of a `UnitPair` family under `NoExtra`:
either it is sign-coherent (the common-half input), or a
square exists, or it is sign-incoherent in the fully
protected configuration -- outer-fold extra wall triple,
both pivot signs, height floors on every leg-floored part,
and collapse-only ends.  Closing the pass means excluding
the third branch from genuine `γ` geometry; the abstract
model below shows the package formalism cannot. -/
theorem coherent_or_square_or_protected_incoherent
    (u : UnitPair A k b s d T) (n : NoExtra A b s) :
    SignCoherent (maximalComponent A k b d) d ∨
    Exchange.HasCenteredSquare (range A.γ) ∨
    (¬ SignCoherent (maximalComponent A k b d) d ∧
      (∃ x y : ℝ, (x, y, d) ∈ maximalComponent A k b d ∧
        (x, y, d) ≠ (b, A.c, d) ∧ (x, y, d) ≠ (A.r, s, d) ∧
        ((x < b ∧ y < A.c) ∨ (x < b ∧ s < y) ∨
          (A.r < x ∧ y < A.c) ∨ (A.r < x ∧ s < y))) ∧
      (∃ t ∈ maximalComponent A k b d, d < pivot t) ∧
      (∃ t ∈ maximalComponent A k b d, pivot t < d) ∧
      (∀ δ : ℝ, 0 < δ → ∃ ε > 0,
        ∀ t ∈ maximalComponent A k b d,
          δ ≤ legLength A.γ t → ε ≤ height k t) ∧
      ∀ q ∈ closure (maximalComponent A k b d),
        q ∉ maximalComponent A k b d →
        IsCollapsePoint A.γ q ∧ height k q = 0) := by
  by_cases hcoh : SignCoherent (maximalComponent A k b d) d
  · exact Or.inl hcoh
  by_cases hsq : Exchange.HasCenteredSquare (range A.γ)
  · exact Or.inr (Or.inl hsq)
  refine Or.inr (Or.inr ⟨hcoh, ?_, ?_, ?_, ?_, ?_⟩)
  · exact maximalComponent_incoherent_outer_fold u n hcoh
  · have u' := maximalComponent_unitPair u
    exact (exists_pivot_signs_of_not_signCoherent
      u'.parents.1 hcoh).1
  · have u' := maximalComponent_unitPair u
    exact (exists_pivot_signs_of_not_signCoherent
      u'.parents.1 hcoh).2
  · intro δ hδ
    obtain ⟨ε, hε, hfloor⟩ :=
      height_floor_on_leg_floor_of_no_square u.calibrated
        hsq hδ
    exact ⟨ε, hε, fun t ht =>
      hfloor t (connectedComponentIn_subset _ _ ht)⟩
  · intro q hq hqC
    exact end_collapse_of_no_square u.calibrated hsq
      (u.parents.2 _ u.left) hq hqC

/-- The conditional close, with the exact extra hypothesis
named: if incoherence is accompanied by a non-collapse
end -- a sequence in the maximal component with height
tending to zero at leg floor `δ > 0` -- then a square
exists.  Pass 24 already gives this on the whole locus;
the content here is that this hypothesis is precisely the
third branch's negation at the level of ends, by
`height_floor_on_leg_floor_of_no_square`.  Nothing in the
incoherence data forces it. -/
theorem square_of_incoherent_of_noncollapse_end
    (u : UnitPair A k b s d T)
    (_hinc : ¬ SignCoherent (maximalComponent A k b d) d)
    {t : ℕ → Triple} {δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ n, t n ∈ maximalComponent A k b d)
    (hheight : Tendsto (fun n => height k (t n))
      atTop (𝓝 0))
    (hleg : ∀ n, δ ≤ legLength A.γ (t n)) :
    Exchange.HasCenteredSquare (range A.γ) :=
  square_of_height_tendsto_zero_leg_floor u.calibrated hδ
    (fun n => connectedComponentIn_subset _ _ (ht n))
    hheight hleg

/-- Meaningful incoherence implies formal incoherence:
if no half-subfamily exists, the maximal component is not
sign-coherent.  Contrapositive of
`halfSubfamily_of_signCoherent`.  The converse fails in
general: a dangling branch can disconnect a half while
the wall parents still join inside it, so
`¬ HalfSubfamily` -- parents separated in both halves --
is the right obstruction, and it still yields the
outer-fold triple and both pivot signs above. -/
theorem not_signCoherent_of_not_halfSubfamily
    (u : UnitPair A k b s d T)
    (h : ¬ HalfSubfamily A k b s d
      (maximalComponent A k b d)) :
    ¬ SignCoherent (maximalComponent A k b d) d :=
  fun hcoh => h (halfSubfamily_of_signCoherent
    (maximalComponent_unitPair u) hcoh)

/-- The trichotomy with the right target: half-subfamily
existence (exactly what `Nested.common` consumes), or a
square, or the protected incoherent configuration with
parents separated in both halves. -/
theorem halfSubfamily_or_square_or_protected_incoherent
    (u : UnitPair A k b s d T) (n : NoExtra A b s) :
    HalfSubfamily A k b s d (maximalComponent A k b d) ∨
    Exchange.HasCenteredSquare (range A.γ) ∨
    (¬ HalfSubfamily A k b s d
        (maximalComponent A k b d) ∧
      ¬ SignCoherent (maximalComponent A k b d) d ∧
      (∃ x y : ℝ, (x, y, d) ∈ maximalComponent A k b d ∧
        (x, y, d) ≠ (b, A.c, d) ∧ (x, y, d) ≠ (A.r, s, d) ∧
        ((x < b ∧ y < A.c) ∨ (x < b ∧ s < y) ∨
          (A.r < x ∧ y < A.c) ∨ (A.r < x ∧ s < y))) ∧
      (∃ t ∈ maximalComponent A k b d, d < pivot t) ∧
      (∃ t ∈ maximalComponent A k b d, pivot t < d) ∧
      (∀ δ : ℝ, 0 < δ → ∃ ε > 0,
        ∀ t ∈ maximalComponent A k b d,
          δ ≤ legLength A.γ t → ε ≤ height k t) ∧
      ∀ q ∈ closure (maximalComponent A k b d),
        q ∉ maximalComponent A k b d →
        IsCollapsePoint A.γ q ∧ height k q = 0) := by
  by_cases hhalf : HalfSubfamily A k b s d
      (maximalComponent A k b d)
  · exact Or.inl hhalf
  rcases coherent_or_square_or_protected_incoherent u n with
    hcoh | hsq | ⟨hinc, houter, hpos, hneg, hfloor, hends⟩
  · exact absurd (halfSubfamily_of_signCoherent
      (maximalComponent_unitPair u) hcoh) hhalf
  · exact Or.inr (Or.inl hsq)
  · exact Or.inr (Or.inr ⟨hhalf, hinc, houter, hpos, hneg,
      hfloor, hends⟩)

/-- Abstract consistency of the protected incoherent
branch: the folded arc of pass 19 is compact,
preconnected, ordered throughout, sign-incoherent, has its
extra wall triple `(1/4, 3/4, 0)` in the straddling outer
region `x < b`, `s < y` that `NoExtra` permits, and carries
continuous height and leg functions bounded below by `1`.
Hence `T`-topology, parent order, the `NoExtra` region
restriction, compactness (no ends), and height/leg floors
together do not force coherence or a height-zero point.
The arc is abstract; genuine realization with square
exclusion would disprove Toeplitz itself, so the remaining
content is exactly the `γ`-linkage between pivot
excursions and height. -/
theorem abstract_protected_incoherent :
    ∃ T : Set Triple,
      IsCompact T ∧ IsPreconnected T ∧
      ¬ SignCoherent T 0 ∧
      (∀ t ∈ T, t.2.2 < t.1 ∧ t.1 < t.2.1 ∧
        t.2.1 < t.2.2 + 1) ∧
      (1 / 4, 3 / 4, 0) ∈ T ∧
      (∀ t ∈ T, pivot t = 0 →
        t = (7 / 20, 11 / 20, 0) ∨ t = (1 / 4, 3 / 4, 0) ∨
          t = (9 / 20, 13 / 20, 0)) ∧
      ∃ h ℓ : Triple → ℝ, Continuous h ∧ Continuous ℓ ∧
        ∀ t ∈ T, 1 ≤ h t ∧ 1 ≤ ℓ t := by
  refine ⟨foldFamily, ?_, foldFamily_preconnected,
    foldFamily_not_signCoherent,
    fun t ht => foldFamily_order ht, ?_,
    fun t ht hp => foldFamily_wall ht hp,
    fun _ => 1, fun _ => 1, continuous_const,
    continuous_const, fun t _ => ⟨le_rfl, le_rfl⟩⟩
  · exact isCompact_Icc.image foldArc_continuous
  · exact ⟨1, ⟨by norm_num, by norm_num⟩, by
      simp only [foldArc, foldX_of_one_le le_rfl,
        foldY_of_one_le le_rfl, signProfile]
      norm_num⟩

end SquarePeg.CoherenceExclusion
end
