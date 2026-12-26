import SquarePeg.PhaseHeightChart

/-!
# Phase/pivot bound lemma

Thirty-first pass (December 25).  Pass 30 rewrote the wall
phase differences in wing increments `α = φ r - φ b`,
`β = φ s - φ c` and gap turn `n = φ r - φ c ≠ 0`:
`Φ L = α - n`, `Φ Rr = β - n`, so the forced variation is
`β - α`, a difference of wing windings around the two
predictions.  This pass asks for a bound on `β - α`, the
wing turn `m = φ s - φ b`, or the `Φ` variation, from
`NoExtra`, prediction interiority, and `T`-joining -- or a
derivation of the pass-27 normalizations `m = 0`,
`|Φ L| ≤ 1/4`, which are polygon numerics, not package
consequences.

Pass criteria, stated in advance.  Close: such a bound, or
`Φ` variation localized to one pivot half in a form that
pays (square or `HalfSubfamily` via the earlier
conditionals), or the normalizations derived from the
package.  Kill: a tentacle/spiral design realized with
`T`-joining, `NoExtra`, gap, and unbounded `β - α` at
floored height, verified exactly; or the bound shown
independent of the formalized data.  Conditional: the exact
extra hypothesis named and shown sufficient, with its
strength identified.

Verdict: conditional, with the bound killed as a formalism
and shown incompatible with the normalizations in the
genuine package.  The wing algebra is completed
(`wing_turn_eq`): `m = α + β - n` and the wall variation is
exactly `β - α`.  A bound hypothesis
`PhaseVariationBound` (`|Φ t - Φ L| < 1/2` on the maximal
component) is then *false* under the pass-27 normalizations
(`not_phasePivotBound_of_normalizations`), because pass 30's
crossing attains `1/2`; so a bound lemma cannot coexist
with the normalizations, and without them it does not pay:
it excludes exactly the crossing whose existence is the
only phase input, and says nothing about pivot halves --
the variation is attained at the right wall parent, which
lies in both halves (`right_mem_both_halves`).

Abstractly the bound and the normalization `|Φ L| ≤ 1/4`
are both false with everything else in place
(`abstract_unbounded_wing_variation`): the folded arc,
compact, preconnected, sign-incoherent, ordered, with
height/leg floors, carries a continuous periodic phase with
gap turn `1` and vanishing wing turn `m = 0`, while
`β - α` is arbitrarily negative and `Φ L` arbitrarily
positive.  The phase is a fixed bump at `r` plus a large
multiple of `cos (2π (t - 1/2))`, whose mark increments
are the tentacle direction: it moves `α` and `β` in
opposite directions, preserves the gap and wing turns, and
shifts `Φ L`.  Hence no argument from `T`-topology, order,
floors, periodicity, gap turn, and wing turn bounds
`β - α` or derives `|Φ L| ≤ 1/4`; a genuine bound must use
the `φ`-`γ` linkage -- wing-arc winding around the
predictions constrained by Jordan separation, `NoExtra`,
and `T`-joining -- which is exactly where the tentacle
design question (spiral wing preserving simplicity,
`NoExtra`, and locus joining) remains open.  Independent
analysis adds, at paper level, the Jordan-loop coupling:
`NoExtra` makes `γ[b,r] ∪ (-i γ[c,s])` an embedded Jordan
loop, so `α` minus the opposite wing's rotated-prediction
increment is a winding difference in `{-1, 0, 1}` -- a
tentacle in one wing forces a matching tentacle in the
other (double spiral), coupling rather than bounding the
windings; and the normalizations are an asymmetric winding
sector (`normalizations_asymmetric_sector`), violated by
the principal-wing split-lobe sector.  Route (2), C4, and
ROOT remain open.
-/

noncomputable section
namespace SquarePeg.PhasePivotBound
open Set Filter Topology Real SidePasting Transport Mirror Nested
  AlignedIncidence
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
  NonCollapseEnd ChartBundle PhaseHeightChart
open scoped unitInterval ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- Complete wing algebra: with wing increments
`α = φ r - φ b`, `β = φ s - φ c`, gap turn `n ≠ 0`, and
wing turn `m`, one has `m = α + β - n`, the wall phase
differences are `α - n` and `β - n`, and the wall variation
is exactly `β - α`.  In particular bounding the variation,
bounding `β - α`, and bounding `m - n - 2 Φ L` are the same
statement; none is a priori smaller than the others. -/
theorem wing_turn_eq (u : UnitPair A k b s d T) :
    ∃ m n : ℤ, n ≠ 0 ∧ A.φ s - A.φ b = m ∧
      A.φ A.r - A.φ A.c = n ∧
      (m : ℝ) = (A.φ A.r - A.φ b) + (A.φ s - A.φ A.c) - n ∧
      phaseDiff A (A.r, s, d) - phaseDiff A (b, A.c, d)
        = (A.φ s - A.φ A.c) - (A.φ A.r - A.φ b) := by
  obtain ⟨m, hm⟩ := phi_s_sub_phi_b_int u
  obtain ⟨n, hn0, hn⟩ := A.turn
  refine ⟨m, n, hn0, hm, hn, by linarith, ?_⟩
  unfold phaseDiff
  simp only []
  ring

/-- The named bound hypothesis: phase difference on the
maximal component stays within half a turn of its left wall
value.  This is the strongest form a phase/pivot bound
could take that still interacts with the pass-27/30
crossing; weaker bounds interact with nothing. -/
def PhaseVariationBound (A : Reading) (k : Sectors A.γ)
    (b d : ℝ) : Prop :=
  ∀ t ∈ maximalComponent A k b d,
    |phaseDiff A t - phaseDiff A (b, A.c, d)| < 1 / 2

/-- The bound is incompatible with the pass-27
normalizations in the genuine package: vanishing wing turn
and small left phase difference force a half-turn crossing
(pass 30), which the bound forbids.  So a bound lemma and
the normalizations cannot both be derived; at most one of
the two routes to phase control can exist, and the bound
alone, without normalizations, excludes only a crossing
whose existence nothing else forces. -/
theorem not_phasePivotBound_of_normalizations
    (u : UnitPair A k b s d T)
    (hm : A.φ s - A.φ b = 0)
    (hL : |phaseDiff A (b, A.c, d)| ≤ 1 / 4) :
    ¬ PhaseVariationBound A k b d := by
  obtain ⟨t, ht, hcross⟩ := exists_phase_crossing_of_gap u hm hL
  intro hbound
  have := hbound t ht
  rw [hcross] at this
  exact lt_irrefl _ this

/-- Conditional form: bound plus normalizations give the
square, but only by contradiction -- the hypotheses are
jointly inconsistent in the package, so this is not a
reduction.  Recorded to identify the strength exactly. -/
theorem square_of_bound_of_normalizations
    (u : UnitPair A k b s d T)
    (hm : A.φ s - A.φ b = 0)
    (hL : |phaseDiff A (b, A.c, d)| ≤ 1 / 4)
    (hbound : PhaseVariationBound A k b d) :
    Exchange.HasCenteredSquare (range A.γ) :=
  absurd hbound (not_phasePivotBound_of_normalizations u hm hL)

/-- The right wall parent, where the forced variation is
attained, lies in both pivot halves.  Hence localizing
`Φ` variation to one half cannot separate the wall
parents or pay toward `HalfSubfamily`: the endpoint of the
variation is common to both halves by definition. -/
theorem right_mem_both_halves :
    (A.r, s, d) ∈ half pivot d 1 ∧
      (A.r, s, d) ∈ half pivot d (-1) := by
  constructor <;> simp [half, pivot]

/-- Abstract unboundedness: for every bound `C`, the folded
arc -- compact, preconnected, sign-incoherent, ordered,
height/leg floors -- carries a continuous periodic phase
with gap turn `1` and vanishing wing turn at the marks
`b = 7/20, r = 9/20, c = 11/20, s = 13/20`, while the wing
variation `β - α` is below `C` and the left phase
difference `Φ L = φ c - φ b` is above `C`.  So neither a
bound on `β - α` nor the normalization `|Φ L| ≤ 1/4` follows
from `T`-topology, order, floors, periodicity, gap turn,
and wing turn together; the tentacle direction
`cos (2π (t - 1/2))` moves the two wing increments in
opposite directions while preserving both turns.  A genuine
bound must use the `φ`-`γ` linkage. -/
theorem abstract_unbounded_wing_variation (C : ℝ) :
    ∃ T : Set Triple, ∃ φ : ℝ → ℝ,
      IsCompact T ∧ IsPreconnected T ∧
      ¬ SignCoherent T 0 ∧
      Continuous φ ∧ (∀ t, φ (t + 1) = φ t) ∧
      φ (9 / 20) - φ (11 / 20) = 1 ∧
      φ (13 / 20) - φ (7 / 20) = 0 ∧
      (φ (13 / 20) - φ (11 / 20))
        - (φ (9 / 20) - φ (7 / 20)) < C ∧
      C < φ (11 / 20) - φ (7 / 20) ∧
      (∀ t ∈ T, t.2.2 < t.1 ∧ t.1 < t.2.1 ∧
        t.2.1 < t.2.2 + 1) ∧
      ∃ h ℓ : Triple → ℝ, Continuous h ∧ Continuous ℓ ∧
        ∀ t ∈ T, 1 ≤ h t ∧ 1 ≤ ℓ t := by
  obtain ⟨T, hcomp, hpre, hinc, horder, -, -, hfloor⟩ :=
    abstract_protected_incoherent
  -- Fixed bump at `r`: values `0, 1, 0, 0` at `b, r, c, s`.
  set w : ℝ → ℝ := fun t => Real.cos (2 * Real.pi * (t - 9 / 20))
    with hwdef
  set F : ℝ → ℝ := fun t =>
    (w t - Real.cos (Real.pi / 5))
      * (w t - Real.cos (2 * Real.pi / 5))
      / ((1 - Real.cos (Real.pi / 5))
        * (1 - Real.cos (2 * Real.pi / 5))) with hFdef
  -- Tentacle direction: mark values
  -- `cos (3π/10), cos (π/10), cos (π/10), cos (3π/10)`.
  set G : ℝ → ℝ := fun t => Real.cos (2 * Real.pi * (t - 1 / 2))
    with hGdef
  set δ : ℝ := Real.cos (Real.pi / 10) - Real.cos (3 * Real.pi / 10)
    with hδdef
  have hδ : 0 < δ := by
    rw [hδdef, sub_pos]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · positivity
    · have := Real.pi_pos
      linarith
    · have := Real.pi_pos
      linarith
  set a : ℝ := (|C| + 1) / δ with hadef
  have haδ : a * δ = |C| + 1 := by
    rw [hadef, div_mul_cancel₀]
    exact ne_of_gt hδ
  -- Mark values of `w`.
  have hw_b : w (7 / 20) = Real.cos (Real.pi / 5) := by
    rw [hwdef]
    simp only []
    rw [show (2 : ℝ) * Real.pi * (7 / 20 - 9 / 20)
        = -(Real.pi / 5) by ring, Real.cos_neg]
  have hw_r : w (9 / 20) = 1 := by
    rw [hwdef]
    simp only []
    rw [show (2 : ℝ) * Real.pi * (9 / 20 - 9 / 20) = 0 by ring,
      Real.cos_zero]
  have hw_c : w (11 / 20) = Real.cos (Real.pi / 5) := by
    rw [hwdef]
    simp only []
    rw [show (2 : ℝ) * Real.pi * (11 / 20 - 9 / 20)
        = Real.pi / 5 by ring]
  have hw_s : w (13 / 20) = Real.cos (2 * Real.pi / 5) := by
    rw [hwdef]
    simp only []
    rw [show (2 : ℝ) * Real.pi * (13 / 20 - 9 / 20)
        = 2 * Real.pi / 5 by ring]
  have hF_b : F (7 / 20) = 0 := by
    rw [hFdef]
    simp only []
    rw [hw_b, sub_self, zero_mul, zero_div]
  have hF_r : F (9 / 20) = 1 := by
    rw [hFdef]
    simp only []
    rw [hw_r, div_self]
    apply mul_ne_zero <;> rw [sub_ne_zero]
    · exact ne_of_gt (by
        have h : Real.cos (Real.pi / 5) < 1 := by
          rw [← Real.cos_zero]
          apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
          · have := Real.pi_pos; linarith
          · have := Real.pi_pos; linarith
        linarith)
    · exact ne_of_gt (by
        have h : Real.cos (2 * Real.pi / 5) < 1 := by
          rw [← Real.cos_zero]
          apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
          · have := Real.pi_pos; linarith
          · have := Real.pi_pos; linarith
        linarith)
  have hF_c : F (11 / 20) = 0 := by
    rw [hFdef]
    simp only []
    rw [hw_c, sub_self, zero_mul, zero_div]
  have hF_s : F (13 / 20) = 0 := by
    rw [hFdef]
    simp only []
    rw [hw_s, sub_self, mul_zero, zero_div]
  -- Mark values of `G`.
  have hG_b : G (7 / 20) = Real.cos (3 * Real.pi / 10) := by
    rw [hGdef]
    simp only []
    rw [show (2 : ℝ) * Real.pi * (7 / 20 - 1 / 2)
        = -(3 * Real.pi / 10) by ring, Real.cos_neg]
  have hG_r : G (9 / 20) = Real.cos (Real.pi / 10) := by
    rw [hGdef]
    simp only []
    rw [show (2 : ℝ) * Real.pi * (9 / 20 - 1 / 2)
        = -(Real.pi / 10) by ring, Real.cos_neg]
  have hG_c : G (11 / 20) = Real.cos (Real.pi / 10) := by
    rw [hGdef]
    simp only []
    rw [show (2 : ℝ) * Real.pi * (11 / 20 - 1 / 2)
        = Real.pi / 10 by ring]
  have hG_s : G (13 / 20) = Real.cos (3 * Real.pi / 10) := by
    rw [hGdef]
    simp only []
    rw [show (2 : ℝ) * Real.pi * (13 / 20 - 1 / 2)
        = 3 * Real.pi / 10 by ring]
  have hFper : ∀ t, F (t + 1) = F t := by
    intro t
    rw [hFdef]
    simp only []
    have hwper : w (t + 1) = w t := by
      rw [hwdef]
      simp only []
      rw [show (2 : ℝ) * Real.pi * (t + 1 - 9 / 20)
          = 2 * Real.pi * (t - 9 / 20) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    rw [hwper]
  have hGper : ∀ t, G (t + 1) = G t := by
    intro t
    rw [hGdef]
    simp only []
    rw [show (2 : ℝ) * Real.pi * (t + 1 - 1 / 2)
        = 2 * Real.pi * (t - 1 / 2) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hwcont : Continuous w :=
    Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.sub continuous_const))
  have hFcont : Continuous F :=
    ((hwcont.sub continuous_const).mul
      (hwcont.sub continuous_const)).div_const _
  have hGcont : Continuous G :=
    Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.sub continuous_const))
  refine ⟨T, fun t => F t + a * G t, hcomp, hpre, hinc,
    hFcont.add (continuous_const.mul hGcont), fun t => ?_,
    ?_, ?_, ?_, ?_, horder, hfloor⟩
  · show F (t + 1) + a * G (t + 1) = F t + a * G t
    rw [hFper, hGper]
  · show (F (9 / 20) + a * G (9 / 20))
        - (F (11 / 20) + a * G (11 / 20)) = 1
    rw [hF_r, hF_c, hG_r, hG_c]
    ring
  · show (F (13 / 20) + a * G (13 / 20))
        - (F (7 / 20) + a * G (7 / 20)) = 0
    rw [hF_s, hF_b, hG_s, hG_b]
    ring
  · show ((F (13 / 20) + a * G (13 / 20))
        - (F (11 / 20) + a * G (11 / 20)))
      - ((F (9 / 20) + a * G (9 / 20))
        - (F (7 / 20) + a * G (7 / 20))) < C
    rw [hF_s, hF_c, hF_r, hF_b, hG_s, hG_c, hG_r, hG_b]
    have hvar : (0 + a * Real.cos (3 * Real.pi / 10)
          - (0 + a * Real.cos (Real.pi / 10)))
        - (1 + a * Real.cos (Real.pi / 10)
          - (0 + a * Real.cos (3 * Real.pi / 10)))
        = -1 - 2 * (a * δ) := by
      rw [hδdef]
      ring
    rw [hvar, haδ]
    have h1 := le_abs_self C
    have h2 := neg_le_abs C
    linarith
  · show C < (F (11 / 20) + a * G (11 / 20))
        - (F (7 / 20) + a * G (7 / 20))
    rw [hF_c, hF_b, hG_c, hG_b]
    have hΦ : (0 + a * Real.cos (Real.pi / 10))
        - (0 + a * Real.cos (3 * Real.pi / 10)) = a * δ := by
      rw [hδdef]
      ring
    rw [hΦ, haδ]
    have := le_abs_self C
    linarith

/-- The normalizations select an asymmetric winding sector,
they are not normalizations: vanishing wing turn and small
left phase difference force the left wing increment to be
within `1/4` of the full gap turn `n` while the right wing
increment is within `1/4` of `0`.  In winding-sector terms
(`α = u - δ`, `β = v + δ`, `u, v` integers, forced by
`α + β = m + n` integral) with `n = 1` this is
`(u, v) = (1, 0)`, `δ ≤ 1/4`: the left wing carries exactly
one compensating tentacle turn and the right wing none.
The principal-wing sector `u = v = 0` (split-lobe numerics
`α = -1/4, β = 1/4, n = 1, m = -1, Φ_L = -5/4`) violates
both normalizations, and the unit-circle values
`m = 0, |Φ_L| ≤ 1/4` occur only in the exterior, gap-free
regime.  No left/right-symmetric package hypothesis is
known to force the asymmetric sector. -/
theorem normalizations_asymmetric_sector
    (u : UnitPair A k b s d T)
    (hm : A.φ s - A.φ b = 0)
    (hL : |phaseDiff A (b, A.c, d)| ≤ 1 / 4) :
    ∃ n : ℤ, n ≠ 0 ∧ A.φ A.r - A.φ A.c = n ∧
      |(A.φ A.r - A.φ b) - n| ≤ 1 / 4 ∧
      |A.φ s - A.φ A.c| ≤ 1 / 4 := by
  obtain ⟨m, n, hn0, hm_eq, hn, hmαβ, -⟩ := wing_turn_eq u
  have hm0 : m = 0 := by
    rw [hm] at hm_eq
    exact_mod_cast hm_eq.symm
  refine ⟨n, hn0, hn, ?_, ?_⟩
  · have hΦ : phaseDiff A (b, A.c, d)
        = (A.φ A.r - A.φ b) - n := by
      unfold phaseDiff
      simp only []
      linarith
    rw [← hΦ]
    exact hL
  · rw [hm0] at hmαβ
    simp only [Int.cast_zero] at hmαβ
    have hΦ : phaseDiff A (b, A.c, d)
        = (A.φ A.r - A.φ b) - n := by
      unfold phaseDiff
      simp only []
      linarith
    have hβ : A.φ s - A.φ A.c
        = -phaseDiff A (b, A.c, d) := by
      rw [hΦ]
      linarith
    rw [hβ, abs_neg]
    exact hL

/-- Localization quantified: the full wall variation
`|β - α|` is attained inside *each* pivot half, at the
right wall parent.  A bound on `Φ` oscillation in some half
therefore refutes the package in that winding sector rather
than proving `HalfSubfamily`; paying forms must use the
crossing triple's other coordinates (leg floor, height
infimum, pivot-sign link), i.e. a linking statement. -/
theorem variation_mem_both_halves
    (u : UnitPair A k b s d T) (e : ℝ) (he : e = 1 ∨ e = -1) :
    ∃ t ∈ maximalComponent A k b d ∩ half pivot d e,
      |phaseDiff A t - phaseDiff A (b, A.c, d)|
        = |(A.φ s - A.φ A.c) - (A.φ A.r - A.φ b)| := by
  obtain ⟨-, -, -, -, -, -, hvar⟩ := wing_turn_eq u
  refine ⟨(A.r, s, d), ⟨(maximalComponent_unitPair u).right, ?_⟩,
    by rw [hvar]⟩
  rcases he with rfl | rfl
  · exact right_mem_both_halves.1
  · exact right_mem_both_halves.2

end SquarePeg.PhasePivotBound
end
