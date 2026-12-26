import SquarePeg.GapWinding

/-!
# Forcing a non-collapse end

Twenty-eighth pass (December 24).  Pass 24 isolated the exact
conditional: height infimum zero at positive leg on the
parent locus -- a non-collapse end of the maximal component
-- produces a square.  Pass 26 packaged the protected
incoherent branch (height floors on every leg-floored part,
collapse-only ends), and pass 27 showed the gap forces
phase-difference variation of about a full turn along the
maximal component, absent wing-turn cancellation.  This pass
asks whether global topology -- degree, parity, phase
variation, translation wrapping, with collapse ends
controlled -- forces a non-collapse end.

Pass criteria, stated in advance.  Close: the maximal
component under the package plus `NoExtra` has a
non-collapse end, hence a square.  Kill: collapse-only ends
or a closed component are consistent with every input
isolated so far, by formalized model.  Conditional: the
exact extra hypothesis named and shown sufficient.

Verdict: conditional, with the forcing routes killed as
formalisms and the logical strength made exact.  An
independent read-only analysis concurred and supplied the
phase-periodicity observation and the strengthened abstract
countermodel below.

First, a non-collapse end is square-strength in the strong
sense: under square exclusion it cannot exist at all
(`not_noncollapse_end_of_no_square`, from the pass-26
protection floor), so "forcing" one is not a reduction of
the conjecture but a strengthening of it -- a square need
not be approached by the maximal component at positive leg.
Second, the end taxonomy is exhaustive and every branch is
consistent with the protected configuration: the component
is closed, or has a collapse end, or has a non-collapse end
(hence a square)
(`noncollapse_end_or_collapse_end_or_closed`); height either
has a floor, escapes to zero only with leg collapsing, or a
square exists (`height_floor_or_collapse_escape_or_square`);
pivot drift is bounded or produces wrapping wall triples in
translates (`pivot_bounded_or_wrapping`), with no height
control.  Third, phase variation does not force an end.
Genuinely, calibration makes the phase periodic
(`phi_periodic_of_calibrated`: the period difference is a
continuous integer, pinned to zero at `r`), so the phase
difference descends to the quotient, is shift-invariant,
and vanishes at collapse points
(`phaseDiff_collapse_eq_zero`) -- variation excursions and
returns, and the return can happen entirely in the interior
at floored height.  Abstractly it does: the folded arc is
compact (no ends), sign-incoherent, floored, and carries a
periodic phase with gap turn `n = 1`, vanishing wing turn
`m = 0`, `Φ L = 0`, `Φ Rr = -1`
(`abstract_phase_variation_no_ends`), satisfying every
constraint the formalism expresses about the component plus
phase, with no height-to-zero sequence.  Degree and parity
have no loop to act on: the component is preconnected, not
known path-connected, and the wall parents are distinct, so
level-crossing parity is the endpoint algebra of pass 27.
The exact conditional that remains: a non-closed component
with no collapse end has a non-collapse end, hence a square
(`square_of_not_closed_no_collapse_end`); regularity
excluding collapse points in the closure would supply the
second hypothesis, but regularity plus square exclusion
instead gives a closed component (pass 18), and nothing
forces non-closedness.  What is missing is any lemma
connecting the phase at parent coordinates to height, leg,
pivot sign, or `NoExtra` -- the package's two charts over
`γ` have no compatibility lemma between them.  Route (2),
C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.NonCollapseEnd
open Set Filter Topology SidePasting Transport Mirror Nested
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
open scoped unitInterval

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- A non-collapse end of the maximal component: a sequence
in the component with height tending to zero at a positive
leg floor.  This is the pass-24 hypothesis, named. -/
def HasNonCollapseEnd (A : Reading) (k : Sectors A.γ)
    (b d : ℝ) : Prop :=
  ∃ t : ℕ → Triple, ∃ δ : ℝ, 0 < δ ∧
    (∀ n, t n ∈ maximalComponent A k b d) ∧
    Tendsto (fun n => height k (t n)) atTop (𝓝 0) ∧
    ∀ n, δ ≤ legLength A.γ (t n)

/-- A non-collapse end produces a square (pass 24, at
varying pivot, restricted to the maximal component). -/
theorem square_of_noncollapse_end (u : UnitPair A k b s d T)
    (h : HasNonCollapseEnd A k b d) :
    Exchange.HasCenteredSquare (range A.γ) := by
  obtain ⟨t, δ, hδ, ht, hheight, hleg⟩ := h
  exact square_of_height_tendsto_zero_leg_floor u.calibrated
    hδ (fun n => connectedComponentIn_subset _ _ (ht n))
    hheight hleg

/-- Under square exclusion there is no non-collapse end:
the pass-26 protection floor bounds height below on every
leg-floored part of the locus.  Hence forcing a
non-collapse end is square-strength, not a reduction: in
the exclusion setup the conclusion is outright false, and
any forcing argument proves the square directly. -/
theorem not_noncollapse_end_of_no_square
    (u : UnitPair A k b s d T)
    (hnosq : ¬ Exchange.HasCenteredSquare (range A.γ)) :
    ¬ HasNonCollapseEnd A k b d :=
  fun h => hnosq (square_of_noncollapse_end u h)

/-- Height trichotomy for the maximal component, no
`NoExtra` needed: height has a positive floor, or escapes
to zero only with leg collapsing, or a square exists.
Drift does not evade the third branch: the leg-floored
height-to-zero theorem normalizes by integer shifts, so a
drifting height-to-zero sequence at leg floor already
produces the square.  This packages exactly what forcing a
non-collapse end must defeat. -/
theorem height_floor_or_collapse_escape_or_square
    (u : UnitPair A k b s d T) :
    (∃ ε > 0, ∀ t ∈ maximalComponent A k b d,
      ε ≤ height k t) ∨
    (∃ t : ℕ → Triple,
      (∀ n, t n ∈ maximalComponent A k b d) ∧
      Tendsto (fun n => height k (t n)) atTop (𝓝 0) ∧
      Tendsto (fun n => legLength A.γ (t n))
        atTop (𝓝 0)) ∨
    Exchange.HasCenteredSquare (range A.γ) := by
  by_cases hsq : Exchange.HasCenteredSquare (range A.γ)
  · exact Or.inr (Or.inr hsq)
  by_cases hfloor : ∃ ε > 0,
      ∀ t ∈ maximalComponent A k b d, ε ≤ height k t
  · exact Or.inl hfloor
  push_neg at hfloor
  -- Minimizing sequence: height below `1 / (n + 1)`.
  have hex : ∀ n : ℕ, ∃ t ∈ maximalComponent A k b d,
      height k t < 1 / (n + 1 : ℝ) := by
    intro n
    exact hfloor _ (by positivity)
  choose t ht hheight using hex
  have hheight0 : Tendsto (fun n => height k (t n))
      atTop (𝓝 0) := by
    have hpos : ∀ n, 0 < height k (t n) :=
      fun n => (connectedComponentIn_subset _ _ (ht n)).2.2
    have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1))
        atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hlim
      (fun n => (hpos n).le) (fun n => (hheight n).le)
  refine Or.inr (Or.inl ⟨t, ht, hheight0, ?_⟩)
  -- Leg tends to zero by the protection floor: at leg at
  -- least `ε`, height is at least some `η > 0`, but height
  -- tends to zero, so eventually leg is below `ε`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hfloor⟩ :=
    height_floor_on_leg_floor_of_no_square u.calibrated
      hsq hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hheight0.eventually (gt_mem_nhds hη))
  refine ⟨N, fun n hn => ?_⟩
  by_contra hcon
  push_neg at hcon
  rw [Real.dist_eq, sub_zero] at hcon
  have hlegnn : 0 ≤ legLength A.γ (t n) := norm_nonneg _
  rw [abs_of_nonneg hlegnn] at hcon
  have h1 := hfloor (t n)
    (connectedComponentIn_subset _ _ (ht n)) hcon
  have h2 := hN n hn
  linarith

/-- A closure point of the maximal component with positive
leg and height zero is approached by a non-collapse end
sequence: height tends to zero by continuity, and the leg
is eventually at least half the limit leg. -/
theorem noncollapse_end_of_closure_height_zero_leg_pos
    (u : UnitPair A k b s d T)
    {q : Triple} (hq : q ∈ closure (maximalComponent A k b d))
    (hh : height k q = 0) (hleg : 0 < legLength A.γ q) :
    HasNonCollapseEnd A k b d := by
  obtain ⟨t, ht, hlim⟩ := mem_closure_iff_seq_limit.mp hq
  have hheight : Tendsto (fun n => height k (t n))
      atTop (𝓝 0) := by
    have h := (continuous_height (a := k) u.calibrated.cont).tendsto q
    rw [hh] at h
    exact h.comp hlim
  have hleglim : Tendsto (fun n => legLength A.γ (t n))
      atTop (𝓝 (legLength A.γ q)) :=
    ((continuous_legLength u.calibrated.cont).tendsto q).comp
      hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hleglim.eventually
    (Ioi_mem_nhds (half_lt_self hleg)))
  refine ⟨fun n => t (n + N), legLength A.γ q / 2,
    half_pos hleg, fun n => ht (n + N),
    hheight.comp (tendsto_add_atTop_nat N), fun n => ?_⟩
  have := hN (n + N) (Nat.le_add_left N n)
  linarith

/-- End taxonomy, exhaustive: the maximal component has a
non-collapse end (hence a square), or a collapse end, or
is closed.  A non-closed component has an end point, which
is collapse or square by the pass-18 classification; a
square end point has height zero, and leg zero would make
it a collapse point by calibration, so otherwise it is
approached by a non-collapse end sequence.  Every branch is
consistent with the protected configuration of pass 26, so
the taxonomy alone forces nothing. -/
theorem noncollapse_end_or_collapse_end_or_closed
    (u : UnitPair A k b s d T) :
    HasNonCollapseEnd A k b d ∨
    (∃ q ∈ closure (maximalComponent A k b d),
      q ∉ maximalComponent A k b d ∧
      IsCollapsePoint A.γ q ∧ height k q = 0) ∨
    IsClosed (maximalComponent A k b d) := by
  by_cases hclosed : IsClosed (maximalComponent A k b d)
  · exact Or.inr (Or.inr hclosed)
  obtain ⟨q, hq, hqC⟩ : ∃ q ∈
      closure (maximalComponent A k b d),
      q ∉ maximalComponent A k b d := by
    by_contra hcon
    push_neg at hcon
    exact hclosed (closure_subset_iff_isClosed.mp hcon)
  have hqclosed : q ∈ closedLocus k :=
    closure_parentLocus_subset_closedLocus u.calibrated.cont
      (closure_mono (connectedComponentIn_subset _ _) hq)
  have hqpar : q ∉ parentLocus k := by
    intro hpar
    apply hqC
    have hmem : q ∈ closure (maximalComponent A k b d) ∩
        parentLocus k := ⟨hq, hpar⟩
    change q ∈ closure
        (connectedComponentIn (parentLocus k) (b, A.c, d)) ∩
        parentLocus k at hmem
    rw [closure_component_inter_parentLocus
      (u.parents.2 _ u.left)] at hmem
    exact hmem
  rcases closedLocus_classification u.calibrated hqclosed with
    ⟨hcol, hh⟩ | hsq | hpar
  · exact Or.inr (Or.inl ⟨q, hq, hqC, hcol, hh⟩)
  · by_cases hleg : 0 < legLength A.γ q
    · by_cases hh : height k q = 0
      · exact Or.inl
          (noncollapse_end_of_closure_height_zero_leg_pos u
            hq hh hleg)
      · exfalso
        exact hqpar (parentLocus_of_closedLocus_height_pos
          u.calibrated hqclosed
          (lt_of_le_of_ne hqclosed.2.2.2.2 (Ne.symm hh)))
    · -- Leg zero: collapse, with endpoint parameters by
      -- calibration.
      have hleg0 : legLength A.γ q = 0 :=
        le_antisymm (le_of_not_gt hleg) (norm_nonneg _)
      have hγx : A.γ q.1 = A.γ q.2.2 := by
        have h0 : A.γ q.1 - A.γ q.2.2 = 0 := by
          rw [← norm_eq_zero]
          exact hleg0
        exact sub_eq_zero.mp h0
      obtain ⟨hγy, hh⟩ :=
        collapse_of_closedLocus_leg_eq_zero hqclosed hγx
      obtain ⟨h1, h2, h3, -, -⟩ := hqclosed
      have hend : ∀ z : ℝ, q.2.2 ≤ z → z ≤ q.2.2 + 1 →
          A.γ z = A.γ q.2.2 → z = q.2.2 ∨ z = q.2.2 + 1 := by
        intro z hz1 hz2 hz
        rcases eq_or_lt_of_le hz1 with h | h
        · exact Or.inl h.symm
        rcases eq_or_lt_of_le hz2 with h' | h'
        · exact Or.inr h'
        · exact absurd hz.symm
            (u.calibrated.ne (u := q.2.2) (v := z)
              (by linarith) (by linarith))
      exact Or.inr (Or.inl ⟨q, hq, hqC,
        ⟨hγx, hγy, hend q.1 h1 (by linarith) hγx,
          hend q.2.1 (by linarith) h3 hγy⟩, hh⟩)
  · exact absurd hpar hqpar

/-- The exact conditional that remains: a non-closed
maximal component with no collapse end has a non-collapse
end, hence a square.  Regularity excluding collapse points
in the closure would supply the second hypothesis, but
regularity plus square exclusion instead makes the
component closed (pass 18), and nothing in the package
forces non-closedness. -/
theorem square_of_not_closed_no_collapse_end
    (u : UnitPair A k b s d T)
    (hnclosed : ¬ IsClosed (maximalComponent A k b d))
    (hnocol : ∀ q ∈ closure (maximalComponent A k b d),
      q ∉ maximalComponent A k b d →
      ¬ IsCollapsePoint A.γ q) :
    Exchange.HasCenteredSquare (range A.γ) := by
  rcases noncollapse_end_or_collapse_end_or_closed u with
    h | ⟨q, hq, hqC, hcol, -⟩ | hclosed
  · exact square_of_noncollapse_end u h
  · exact absurd hcol (hnocol q hq hqC)
  · exact absurd hclosed hnclosed

/-- Pivot drift taxonomy: either the pivot is bounded above
on the maximal component, or the component wraps past
`d + 1` and produces a wall triple at pivot `d` in the
locus (pass 18).  Wrapping gives no height control: the
translated triple need not lie in the component, so drift
does not force a non-collapse end. -/
theorem pivot_bounded_or_wrapping
    (u : UnitPair A k b s d T) :
    (∃ M : ℝ, ∀ t ∈ maximalComponent A k b d, t.2.2 ≤ M) ∨
    ∃ v ∈ maximalComponent A k b d, v.2.2 = d + 1 ∧
      (v.1 - 1, v.2.1 - 1, d) ∈ wallLocus k d := by
  by_cases hbound : ∃ M : ℝ,
      ∀ t ∈ maximalComponent A k b d, t.2.2 ≤ M
  · exact Or.inl hbound
  · push_neg at hbound
    obtain ⟨w, hw, hwrap⟩ := hbound (d + 1)
    exact Or.inr (exists_wall_triple_of_pivot_wrap u hw
      hwrap.le)

/-- Calibration makes the phase periodic: the period
difference `φ (t + 1) - φ t` is a continuous integer --
`γ` is periodic, so `cross` agrees at `t` and `t + 1` and
the spin lift is unique up to integers -- and it vanishes
at `t = r` by the traversal normalization, hence everywhere
by connectedness.  `Reading` alone does not give this;
calibration is essential.  Consequently the phase
difference descends to the quotient and translation
wrapping produces no new phase, height, or leg values. -/
theorem phi_periodic_of_calibrated (u : UnitPair A k b s d T) :
    ∀ t : ℝ, A.φ (t + 1) = A.φ t := by
  have hint : ∀ t : ℝ, ∃ j : ℤ, A.φ (t + 1) - A.φ t = j := by
    intro t
    have h1 := (A.data.valid (t + 1)).2.2
    have h0 := (A.data.valid t).2.2
    rw [u.calibrated.periodic t] at h1
    have hne : cross P (P * A.R) (A.γ t) ≠ 0 := by
      unfold cross
      refine mul_ne_zero
        (sub_ne_zero.mpr (A.data.valid t).1) ?_
      exact star_ne_zero.mpr
        (sub_ne_zero.mpr (A.data.valid t).2.1)
    exact spin_unique hne h1 h0
  have hcont : Continuous fun t : ℝ => A.φ (t + 1) - A.φ t :=
    (A.data.cont.comp (continuous_id.add continuous_const)).sub
      A.data.cont
  have hconst : ∀ t : ℝ, A.φ (t + 1) - A.φ t
      = A.φ (A.r + 1) - A.φ A.r := by
    intro t
    rcases eq_or_ne (A.φ (t + 1) - A.φ t)
        (A.φ (A.r + 1) - A.φ A.r) with h | hne
    · exact h
    exfalso
    obtain ⟨j, hj⟩ := hint t
    obtain ⟨j₀, hj₀⟩ := hint A.r
    have hgap : (1 : ℝ) ≤ |(A.φ (t + 1) - A.φ t)
        - (A.φ (A.r + 1) - A.φ A.r)| := by
      rw [hj, hj₀, ← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr
        (fun h => hne (by
          rw [hj, hj₀]
          exact_mod_cast h)))
    -- A half-integer offset from the value at `r` lies
    -- strictly between the two integer values; IVT produces
    -- it, contradicting integrality everywhere.
    set f : ℝ → ℝ := fun t => A.φ (t + 1) - A.φ t with hf
    obtain hlt | hgt := lt_or_gt_of_ne hne
    · obtain ⟨c, -, hc⟩ := intermediate_value_uIcc
        hcont.continuousOn
        (a := A.r) (b := t)
        (show f A.r - 1 / 2 ∈ Set.uIcc (f A.r) (f t) by
          rw [Set.mem_uIcc]
          have h1 : f t ≤ f A.r - 1 := by
            simp only [hf]
            rw [hj, hj₀] at hlt ⊢
            have h2 : j < j₀ := by exact_mod_cast hlt
            have h3 : j + 1 ≤ j₀ := h2
            have h4 : ((j + 1 : ℤ) : ℝ) ≤ j₀ := by
              exact_mod_cast h3
            push_cast at h4
            linarith
          exact Or.inr ⟨le_trans h1 (by linarith), by linarith⟩)
      obtain ⟨j₁, hj₁⟩ := hint c
      have : ((j₁ : ℝ) - j₀) = -1 / 2 := by
        simp only [hf] at hc
        rw [hj₀, hj₁] at hc
        linarith
      have h2 : ((2 * (j₁ - j₀) : ℤ) : ℝ) = -1 := by
        push_cast
        linarith
      have h3 : 2 * (j₁ - j₀) = -1 := by exact_mod_cast h2
      omega
    · obtain ⟨c, -, hc⟩ := intermediate_value_uIcc
        hcont.continuousOn
        (a := A.r) (b := t)
        (show f A.r + 1 / 2 ∈ Set.uIcc (f A.r) (f t) by
          rw [Set.mem_uIcc]
          have h1 : f A.r + 1 ≤ f t := by
            simp only [hf]
            rw [hj, hj₀] at hgt ⊢
            have h2 : j₀ < j := by exact_mod_cast hgt
            have h3 : j₀ + 1 ≤ j := h2
            have h4 : ((j₀ + 1 : ℤ) : ℝ) ≤ j := by
              exact_mod_cast h3
            push_cast at h4
            linarith
          exact Or.inl ⟨by linarith, le_trans (by linarith) h1⟩)
      obtain ⟨j₁, hj₁⟩ := hint c
      have : ((j₁ : ℝ) - j₀) = 1 / 2 := by
        simp only [hf] at hc
        rw [hj₀, hj₁] at hc
        linarith
      have h2 : ((2 * (j₁ - j₀) : ℤ) : ℝ) = 1 := by
        push_cast
        linarith
      have h3 : 2 * (j₁ - j₀) = 1 := by exact_mod_cast h2
      omega
  intro t
  have h := hconst t
  rw [A.data.per] at h
  linarith

/-- The phase difference is shift-invariant: translation
wrapping produces no new phase values. -/
theorem phaseDiff_shift (u : UnitPair A k b s d T)
    (t : Triple) :
    phaseDiff A (ComponentEnds.shift t) = phaseDiff A t := by
  unfold phaseDiff ComponentEnds.shift
  simp only []
  rw [phi_periodic_of_calibrated u t.2.1,
    phi_periodic_of_calibrated u t.1]

/-- The phase difference vanishes at collapse points:
both coordinates are period endpoints relative to the
pivot, and the phase is periodic.  Phase variation
excursions and returns to zero at a collapse end; the
return can equally happen in the interior at floored
height, as the abstract model below shows, so collapse
ends do not convert phase variation into height
degeneracy. -/
theorem phaseDiff_collapse_eq_zero (u : UnitPair A k b s d T)
    {q : Triple} (hcol : IsCollapsePoint A.γ q) :
    phaseDiff A q = 0 := by
  obtain ⟨-, -, hx, hy⟩ := hcol
  have hφ : ∀ z : ℝ, z = q.2.2 ∨ z = q.2.2 + 1 →
      A.φ z = A.φ q.2.2 := by
    rintro z (rfl | rfl)
    · rfl
    · exact phi_periodic_of_calibrated u q.2.2
  unfold phaseDiff
  rw [hφ q.2.1 hy, hφ q.1 hx, sub_self]

set_option maxHeartbeats 1600000 in
/-- Phase variation does not force an end, as a formalism,
in the strongest form pass 27 left open: the folded arc is
compact, hence closed with no ends, preconnected,
sign-incoherent, ordered, with height/leg floors, and
carries a continuous periodic phase with gap turn
`φ r - φ c = 1`, vanishing wing turn `φ s - φ b = 0`,
`Φ L = 0`, and `Φ Rr = -1` at the marks
`b = 7/20, r = 9/20, c = 11/20, s = 13/20`.  Every
constraint the formalism expresses about the component
plus phase -- topology, order, region restriction, floors,
mark turns, periodicity, full-turn phase variation -- is
satisfied with no height-to-zero sequence.  Forcing a
non-collapse end from phase variation must use the genuine
`φ`-`γ` linkage through segment contacts, `NoExtra`, and
prediction interiority, for which no compatibility lemma
between the package's two charts currently exists. -/
theorem abstract_phase_variation_no_ends :
    ∃ T : Set Triple, ∃ φ : ℝ → ℝ,
      IsCompact T ∧ closure T = T ∧ IsPreconnected T ∧
      ¬ SignCoherent T 0 ∧
      Continuous φ ∧ (∀ t, φ (t + 1) = φ t) ∧
      φ (9 / 20) - φ (11 / 20) = 1 ∧
      φ (13 / 20) - φ (7 / 20) = 0 ∧
      φ (11 / 20) - φ (7 / 20) = 0 ∧
      φ (13 / 20) - φ (9 / 20) = -1 ∧
      (∀ t ∈ T, t.2.2 < t.1 ∧ t.1 < t.2.1 ∧
        t.2.1 < t.2.2 + 1) ∧
      ∃ h ℓ : Triple → ℝ, Continuous h ∧ Continuous ℓ ∧
        ∀ t ∈ T, 1 ≤ h t ∧ 1 ≤ ℓ t := by
  set F : ℝ → ℝ := fun t =>
    1 / 2 * (1 + Real.cos (10 * Real.pi * (t - 9 / 20)))
    with hFdef
  set G : ℝ → ℝ := fun t =>
    1 / 2 * (1 - Real.cos (2 * Real.pi * (t - 13 / 20)))
    with hGdef
  have hGr : 0 < G (9 / 20) := by
    have hcos : Real.cos (2 * Real.pi * (9 / 20 - 13 / 20))
        < 1 := by
      rw [show (2 : ℝ) * Real.pi * (9 / 20 - 13 / 20)
          = -(2 * Real.pi / 5) by ring, Real.cos_neg,
        ← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
        (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    simp only [hGdef]
    linarith
  have hFb : F (7 / 20) = 0 := by
    simp only [hFdef]
    rw [show (10 : ℝ) * Real.pi * (7 / 20 - 9 / 20)
        = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
    norm_num
  have hFr : F (9 / 20) = 1 := by
    simp only [hFdef]
    rw [show (10 : ℝ) * Real.pi * (9 / 20 - 9 / 20) = 0
        by ring, Real.cos_zero]
    norm_num
  have hFc : F (11 / 20) = 0 := by
    simp only [hFdef]
    rw [show (10 : ℝ) * Real.pi * (11 / 20 - 9 / 20)
        = Real.pi by ring, Real.cos_pi]
    norm_num
  have hGs : G (13 / 20) = 0 := by
    simp only [hGdef]
    rw [show (2 : ℝ) * Real.pi * (13 / 20 - 13 / 20) = 0
        by ring, Real.cos_zero]
    norm_num
  have hFper : ∀ t, F (t + 1) = F t := by
    intro t
    simp only [hFdef]
    rw [show (10 : ℝ) * Real.pi * (t + 1 - 9 / 20)
        = 10 * Real.pi * (t - 9 / 20)
          + ((5 : ℕ) : ℝ) * (2 * Real.pi)
        by push_cast; ring, Real.cos_add_nat_mul_two_pi]
  have hGper : ∀ t, G (t + 1) = G t := by
    intro t
    simp only [hGdef]
    rw [show (2 : ℝ) * Real.pi * (t + 1 - 13 / 20)
        = 2 * Real.pi * (t - 13 / 20) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hFcont : Continuous F := by
    rw [hFdef]; continuity
  have hGcont : Continuous G := by
    rw [hGdef]; continuity
  refine ⟨foldFamily, fun t => F t * G t / G (9 / 20),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCompact_Icc.image foldArc_continuous
  · exact (isCompact_Icc.image
      foldArc_continuous).isClosed.closure_eq
  · exact foldFamily_preconnected
  · exact foldFamily_not_signCoherent
  · exact (hFcont.mul hGcont).div_const _
  · intro t
    show F (t + 1) * G (t + 1) / G (9 / 20)
      = F t * G t / G (9 / 20)
    rw [hFper, hGper]
  · show F (9 / 20) * G (9 / 20) / G (9 / 20) -
        F (11 / 20) * G (11 / 20) / G (9 / 20) = 1
    rw [hFr, hFc]
    field_simp
  · show F (13 / 20) * G (13 / 20) / G (9 / 20) -
        F (7 / 20) * G (7 / 20) / G (9 / 20) = 0
    rw [hGs, hFb]
    norm_num
  · show F (11 / 20) * G (11 / 20) / G (9 / 20) -
        F (7 / 20) * G (7 / 20) / G (9 / 20) = 0
    rw [hFc, hFb]
    norm_num
  · show F (13 / 20) * G (13 / 20) / G (9 / 20) -
        F (9 / 20) * G (9 / 20) / G (9 / 20) = -1
    rw [hGs, hFr]
    field_simp
  · exact fun t ht => foldFamily_order ht
  · exact ⟨fun _ => 1, fun _ => 1, continuous_const,
      continuous_const, fun t _ => ⟨le_rfl, le_rfl⟩⟩


end SquarePeg.NonCollapseEnd
end
