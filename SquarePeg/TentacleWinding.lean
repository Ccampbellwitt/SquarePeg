import SquarePeg.CommonWinding

/-!
# Tentacle φ-excursion realization / exclusion

Fiftieth pass (December 25).  Collin chose "Tentacle
φ-excursion realization / exclusion".  The tentacle
mechanism of passes 30--32: a wing arc spiralling around
a prediction shifts the wing increment `α = φ r - φ b`
by an integer, and the sector `(k, 0)` / `u = v = k`
survived every coupling isolated so far -- Jordan loop
bound (pass 32), fat equality conditional on
`WingLoopWinding` (pass 33), sheet/bay separation
(passes 33--38), plane linking (pass 39), common winding
(pass 47).  Naive spiral designs failed simplicity or
`NoExtra` (pass 31); the best admissible candidate is
unjoined with bottleneck `0.00013` (pass 34).

Pass criteria, stated in advance.  Close (realization):
an explicit tentacle polygon, simple, `NoExtra`, gap
crossings, interior predictions, `T`-joining, halves
unjoined, exact enumeration.  Close (exclusion):
Jordan + `NoExtra` + joining bounds the excursions,
giving a half-subfamily or a square by earlier
conditionals.  Kill: excursion forces a classified
simplicity/`NoExtra`/joining failure, or the bound is
false in a design.  Conditional: exact extra hypothesis
or bounded-search classification.

Verdict: conditional, with a genuine strengthening --
the exterior fat equality is now unconditional, and
the excursion is matched prediction-by-prediction
under a named Jordan bound -- but no sector bound and
no realization.  The overlooked coupling: separation
from a nonzero winding *difference* is not Jordan
content.  The wing-loop winding numbers
`wingWindRight`/`wingWindLeft` are integers
(`wingWindRight_int`), their difference at the two
predictions is exactly the coupling
(`wingWindRight_sub_eq_coupling`), and winding is
constant on any preconnected set avoiding the loop
(`wingWindRight_eq_of_preconnected_avoid`) by
continuity of argument change in the point
(`Mirror.change_cont`) plus integer constancy -- tools
that arrived in passes 36--46, after pass 33 isolated
`WingLoopWinding` as a named hypothesis.  The
prediction corridor `predPoint A '' T` is such a set
on the exterior side (`predImage_avoid_wingLoopRight`),
so `exterior_coupling_eq_zero_unconditional` deletes
`WingLoopWinding` from the fat-equality chain, and
the tight double spiral is killed with no named
hypotheses (`not_unitPair_of_couplings_ne_zero_unconditional`).

The interior coupling is a rotated-prediction winding
difference of the exterior loop
(`interior_coupling_eq_rotated_winding`, via the
rotation identity `wingWindLeft_eq_neg_wingWindRight`):
both couplings vanish if `-iP, -i(P*R)` lie in one
preconnected set avoiding the right loop
(`both_couplings_eq_zero_of_rotated_avoid`).  The
obstruction is exactly the pocket position of the
rotated predictions relative to the loop, which the
package does not determine.  Under the named Jordan
bound `WingLoopJordanBound`, tentacle matching holds
at each prediction separately
(`abs_wingWindRight_le_one`): an excursion of the left
wing around `P` must be replicated by the rotated
right wing around `P`, distribution between the
predictions included, not only the difference
`α - β⁽ⁱ⁾`.  Every excursion is paid for in segment
contacts (`exists_contact_of_level_between`): each
half-integer level strictly between the endpoint phases
of an arc is a distinct segment contact on that arc.

None of this bounds the sector: `abstract_coupling_no_bound`
(pass 32) carries exact coupling on both sides, gap
turn `1`, sign-incoherence and floors, with `β - α`
below any bound, and is consistent with every coupling
above.  Computationally
(`research/2026-12-25-tentacle-winding.py`, float): a
right-wing finger loop around `i(P*R)` realizes the
excursion `β⁽ⁱ⁾ = 3/4` admissibly (simple, `NoExtra`
contacts endpoint-only, predictions interior, gap
crossings `1/1`) but unjoined, halves unjoined; the
matching left-wing finger around `P*R` realizes
`α = 3/4` simply but makes `P*R` exterior and creates
extra contacts on both wings; the compensated pair is
simple with fat equality `α = β⁽ⁱ⁾ = 3/4` yet
`P*R` exterior and contacts extra.  Excursion on one
side is cheap; excursion with interiority, `NoExtra`,
and joining simultaneously is the remaining design
problem, and exclusion would need the rotated-pocket
position or liftability input the formalism does not
contain.  Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.TentacleWinding
open Set Filter Topology Real SidePasting Transport Mirror Nested
  AlignedIncidence
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
  NonCollapseEnd ChartBundle PhaseHeightChart PhasePivotBound
  WingWinding SheetSeparation FatRightWing NestingCrossing
  PocketContactOrder SpiralCorridor PinchBay LinkingInvariant
  PinchLoopLinking ChordDegree CommonWinding
open scoped unitInterval ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- The rotated right wing arc `-i γ[c,s]`, seen from
`Z`.  It runs `1 → R`, like the left wing arc. -/
def rotRightPath (A : Reading) (s : ℝ) (Z : ℂ) : I → ℂ :=
  fun t => -Complex.I * A.γ (A.c + (t : ℝ) * (s - A.c)) - Z

/-- The rotated left wing arc `i γ[b,r]`, seen from `Z`.
It runs `i → iR`, like the right wing arc. -/
def rotLeftPath (A : Reading) (b : ℝ) (Z : ℂ) : I → ℂ :=
  fun t => Complex.I * A.γ (b + (t : ℝ) * (A.r - b)) - Z

/-- Winding of the right wing loop
`J_R = γ[b,r] ∪ (-i γ[c,s])` around `Z`, in turns:
argument change along the left wing minus argument
change along the rotated right wing, both arcs running
`1 → R`.  Junk value if `Z` lies on the loop;
avoidance hypotheses are carried explicitly. -/
def wingWindRight (A : Reading) (b s : ℝ) (Z : ℂ) : ℝ :=
  (change (arcPath A b A.r Z) - change (rotRightPath A s Z))
    / (2 * π)

/-- Winding of the left wing loop
`J_L = γ[c,s] ∪ i γ[b,r]` around `Z`, in turns. -/
def wingWindLeft (A : Reading) (b s : ℝ) (Z : ℂ) : ℝ :=
  (change (arcPath A A.c s Z) - change (rotLeftPath A b Z))
    / (2 * π)

private theorem param_mem_Icc {u v : ℝ} (huv : u ≤ v)
    (t : I) : u + (t : ℝ) * (v - u) ∈ Icc u v := by
  constructor
  · have h1 : (0 : ℝ) ≤ (t : ℝ) * (v - u) :=
      mul_nonneg t.2.1 (by linarith)
    linarith
  · have h1 : (t : ℝ) * (v - u) ≤ v - u := by
      nth_rewrite 2 [← one_mul (v - u)]
      exact mul_le_mul_of_nonneg_right t.2.2 (by linarith)
    linarith

theorem clear_arcPath_of_avoid {u v : ℝ} (huv : u ≤ v)
    {Z : ℂ} (hZ : ∀ t ∈ Icc u v, A.γ t ≠ Z) :
    Clear (arcPath A u v Z) := by
  refine ⟨(A.cg.comp (continuous_const.add
      (continuous_subtype_val.mul continuous_const))).sub
      continuous_const, fun t => ?_⟩
  exact sub_ne_zero.mpr (hZ _ (param_mem_Icc huv t))

theorem clear_rotRightPath_of_avoid (u : UnitPair A k b s d T)
    {Z : ℂ} (hZ : ∀ t ∈ Icc A.c s, -Complex.I * A.γ t ≠ Z) :
    Clear (rotRightPath A s Z) := by
  refine ⟨(continuous_const.mul (A.cg.comp
      (continuous_const.add
        (continuous_subtype_val.mul continuous_const)))).sub
      continuous_const, fun t => ?_⟩
  exact sub_ne_zero.mpr (hZ _ (param_mem_Icc u.cs.le t))

theorem clear_rotLeftPath_of_avoid (u : UnitPair A k b s d T)
    {Z : ℂ} (hZ : ∀ t ∈ Icc b A.r, Complex.I * A.γ t ≠ Z) :
    Clear (rotLeftPath A b Z) := by
  refine ⟨(continuous_const.mul (A.cg.comp
      (continuous_const.add
        (continuous_subtype_val.mul continuous_const)))).sub
      continuous_const, fun t => ?_⟩
  exact sub_ne_zero.mpr (hZ _ (param_mem_Icc u.br.le t))

/-- Argument change is unchanged by a constant nonzero
multiple of the path. -/
theorem change_const_mul {c : ℂ} (hc : c ≠ 0)
    {u : I → ℂ} (hu : Clear u) :
    change (fun t => c * u t) = change u := by
  obtain ⟨l, hl⟩ := hu.lift
  have h : Reads (fun t => c * u t)
      (fun t => l t + Complex.arg c) := by
    refine ⟨hl.1.add continuous_const, fun t => ?_⟩
    rw [Circle.exp_add, hl.2]
    apply Circle.ext
    have hexp : (Circle.exp (Complex.arg c) : ℂ)
        = c / ‖c‖ := by
      rw [Circle.coe_exp]
      have h1 := Complex.norm_mul_exp_arg_mul_I c
      have hnorm : (‖c‖ : ℂ) ≠ 0 :=
        by exact_mod_cast norm_ne_zero_iff.mpr hc
      rw [eq_div_iff hnorm, mul_comm]
      exact h1
    rw [Circle.coe_mul, hexp,
      PinchLoopLinking.coe_bearing' (hu.2 t),
      PinchLoopLinking.coe_bearing'
        (mul_ne_zero hc (hu.2 t)), norm_mul]
    field_simp
    ring
  rw [h.eval, hl.eval]
  ring

/-- Bearing of a cross product is the quotient of
bearings. -/
theorem bearing_mul_conj {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    bearing (z * conj w) = bearing z / bearing w := by
  have hpos : z * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) * (z / w) := by
    have h1 : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← mul_div_assoc, eq_div_iff hw, h1]
    ring
  have hb : bearing (((‖w‖ ^ 2 : ℝ) : ℂ) * (z / w))
      = bearing (z / w) := by
    apply Circle.ext
    rw [PinchLoopLinking.coe_bearing'
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)))
        (div_ne_zero hz hw)),
      PinchLoopLinking.coe_bearing' (div_ne_zero hz hw),
      norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos (norm_pos_iff.mpr hw) 2)]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    rw [mul_div_mul_left _ _
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr hw)))]
  rw [hpos, hb, PinchLoopLinking.bearing_div' hz hw]

/-- Two clear paths with the same bearing at every point
have the same argument change. -/
theorem change_eq_of_bearing_eq {u v : I → ℂ}
    (hu : Clear u) (_hv : Clear v)
    (h : ∀ t, bearing (u t) = bearing (v t)) :
    change u = change v := by
  obtain ⟨l, hl⟩ := hu.lift
  have hv' : Reads v l :=
    ⟨hl.1, fun t => by rw [hl.2, h t]⟩
  rw [hl.eval, hv'.eval]

/-- The right wing-loop winding is an integer at every
point off the loop: both arcs run `1 → R`, so their
argument changes have the same exponential.  No Jordan
theorem, no embeddedness. -/
theorem wingWindRight_int (u : UnitPair A k b s d T)
    {Z : ℂ} (hL : ∀ t ∈ Icc b A.r, A.γ t ≠ Z)
    (hM : ∀ t ∈ Icc A.c s, -Complex.I * A.γ t ≠ Z) :
    ∃ n : ℤ, wingWindRight A b s Z = n := by
  have hc1 := clear_arcPath_of_avoid u.br.le hL
  have hc2 := clear_rotRightPath_of_avoid u hM
  have hend : arcPath A b A.r Z 1 = rotRightPath A s Z 1 ∧
      arcPath A b A.r Z 0 = rotRightPath A s Z 0 := by
    constructor
    · show A.γ (b + ((1 : I) : ℝ) * (A.r - b)) - Z
          = -Complex.I * A.γ (A.c + ((1 : I) : ℝ) * (s - A.c)) - Z
      simp only [show ((1 : I) : ℝ) = 1 from rfl, one_mul,
        show b + (A.r - b) = A.r by ring,
        show A.c + (s - A.c) = s by ring]
      rw [A.data.atR, u.last_mark]
      congr 1
      linear_combination A.R * Complex.I_mul_I
    · show A.γ (b + ((0 : I) : ℝ) * (A.r - b)) - Z
          = -Complex.I * A.γ (A.c + ((0 : I) : ℝ) * (s - A.c)) - Z
      simp only [show ((0 : I) : ℝ) = 0 from rfl, zero_mul,
        add_zero]
      rw [u.one, A.data.atC]
      congr 1
      simp [← mul_assoc]
  have hexp : Circle.exp (change (arcPath A b A.r Z)
      - change (rotRightPath A s Z)) = 1 := by
    rw [Circle.exp_sub, hc1.exp, hc2.exp, hend.1, hend.2,
      div_self']
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hexp
  refine ⟨n, ?_⟩
  unfold wingWindRight
  rw [hn]
  field_simp

/-- The left wing-loop winding is an integer off the
loop, by the same endpoint comparison. -/
theorem wingWindLeft_int (u : UnitPair A k b s d T)
    {Z : ℂ} (hR : ∀ t ∈ Icc A.c s, A.γ t ≠ Z)
    (hM : ∀ t ∈ Icc b A.r, Complex.I * A.γ t ≠ Z) :
    ∃ n : ℤ, wingWindLeft A b s Z = n := by
  have hc1 := clear_arcPath_of_avoid u.cs.le hR
  have hc2 := clear_rotLeftPath_of_avoid u hM
  have hend : arcPath A A.c s Z 1 = rotLeftPath A b Z 1 ∧
      arcPath A A.c s Z 0 = rotLeftPath A b Z 0 := by
    constructor
    · show A.γ (A.c + ((1 : I) : ℝ) * (s - A.c)) - Z
          = Complex.I * A.γ (b + ((1 : I) : ℝ) * (A.r - b)) - Z
      simp only [show ((1 : I) : ℝ) = 1 from rfl, one_mul,
        show A.c + (s - A.c) = s by ring,
        show b + (A.r - b) = A.r by ring]
      rw [u.last_mark, A.data.atR]
    · show A.γ (A.c + ((0 : I) : ℝ) * (s - A.c)) - Z
          = Complex.I * A.γ (b + ((0 : I) : ℝ) * (A.r - b)) - Z
      simp only [show ((0 : I) : ℝ) = 0 from rfl, zero_mul,
        add_zero]
      rw [A.data.atC, u.one, mul_one]
  have hexp : Circle.exp (change (arcPath A A.c s Z)
      - change (rotLeftPath A b Z)) = 1 := by
    rw [Circle.exp_sub, hc1.exp, hc2.exp, hend.1, hend.2,
      div_self']
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hexp
  refine ⟨n, ?_⟩
  unfold wingWindLeft
  rw [hn]
  field_simp

/-- The coupling is the wing-loop winding difference at
the predictions: `α - β⁽ⁱ⁾` is `wind_J(P) - wind_J(P*R)`
for the right loop, under the same avoidance of rotated
predictions on the right wing as pass 32. -/
theorem wingWindRight_sub_eq_coupling
    (u : UnitPair A k b s d T)
    (havoid : ∀ t ∈ Icc A.c s,
      A.γ t ≠ Complex.I * P ∧ A.γ t ≠ Complex.I * (P * A.R)) :
    wingWindRight A b s P - wingWindRight A b s (P * A.R)
      = (A.φ A.r - A.φ b) - rotIncRight A s := by
  have hrot : change (rotRightPath A s P)
      - change (rotRightPath A s (P * A.R))
      = 2 * π * rotIncRight A s := by
    have hcP : Clear (rotRightPath A s P) :=
      clear_rotRightPath_of_avoid u (fun t ht => by
        intro h
        apply (havoid t ht).1
        have h2 := congrArg (fun z => Complex.I * z) h
        dsimp only at h2
        rw [← mul_assoc] at h2
        simpa using h2)
    have hcPR : Clear (rotRightPath A s (P * A.R)) :=
      clear_rotRightPath_of_avoid u (fun t ht => by
        intro h
        apply (havoid t ht).2
        have h2 := congrArg (fun z => Complex.I * z) h
        dsimp only at h2
        rw [← mul_assoc] at h2
        simpa using h2)
    have hquot : change (fun t => rotRightPath A s P t
          / rotRightPath A s (P * A.R) t)
        = change (fun t : I => cross (Complex.I * P)
            (Complex.I * (P * A.R))
            (A.γ (A.c + (t : ℝ) * (s - A.c)))) := by
      apply change_eq_of_bearing_eq
        ⟨(hcP.1.div hcPR.1 (fun t => hcPR.2 t)), fun t =>
          div_ne_zero (hcP.2 t) (hcPR.2 t)⟩
      · refine ⟨?_, fun t => ?_⟩
        · unfold cross
          exact ((A.cg.comp (continuous_const.add
              (continuous_subtype_val.mul
                continuous_const))).sub
              continuous_const).mul
            (Complex.continuous_conj.comp
              ((A.cg.comp (continuous_const.add
                (continuous_subtype_val.mul
                  continuous_const))).sub continuous_const))
        · have hmem := param_mem_Icc u.cs.le t
          unfold cross
          exact mul_ne_zero
            (sub_ne_zero.mpr (havoid _ hmem).1)
            (star_ne_zero.mpr
              (sub_ne_zero.mpr (havoid _ hmem).2))
      · intro t
        have hmem := param_mem_Icc u.cs.le t
        have h1 : rotRightPath A s P t
            / rotRightPath A s (P * A.R) t
            = (A.γ (A.c + (t : ℝ) * (s - A.c)) - Complex.I * P)
              / (A.γ (A.c + (t : ℝ) * (s - A.c))
                - Complex.I * (P * A.R)) := by
          unfold rotRightPath
          rw [div_eq_div_iff
            (sub_ne_zero.mpr (by
              intro h
              apply (havoid _ hmem).2
              have h2 := congrArg (fun z => Complex.I * z) h
              dsimp only at h2
              rw [← mul_assoc] at h2
              simpa using h2))
            (sub_ne_zero.mpr (havoid _ hmem).2)]
          linear_combination
            (A.γ (A.c + (t : ℝ) * (s - A.c)) * (P * A.R - P)) *
              Complex.I_mul_I
        simp only [Pi.div_apply]
        rw [h1, PinchLoopLinking.bearing_div'
          (sub_ne_zero.mpr (havoid _ hmem).1)
          (sub_ne_zero.mpr (havoid _ hmem).2)]
        unfold cross
        rw [bearing_mul_conj
          (sub_ne_zero.mpr (havoid _ hmem).1)
          (sub_ne_zero.mpr (havoid _ hmem).2)]
    rw [← change_div hcP hcPR, hquot]
    unfold rotIncRight
    field_simp
  unfold wingWindRight
  have harc := arc_change_diff (A := A) b A.r
  field_simp
  linarith [harc, hrot]

/-- Mirror: `β - α⁽⁺ⁱ⁾` is the left loop's winding
difference at the predictions. -/
theorem wingWindLeft_sub_eq_coupling
    (u : UnitPair A k b s d T)
    (havoid : ∀ t ∈ Icc b A.r,
      A.γ t ≠ -Complex.I * P ∧ A.γ t ≠ -Complex.I * (P * A.R)) :
    wingWindLeft A b s P - wingWindLeft A b s (P * A.R)
      = (A.φ s - A.φ A.c) - rotIncLeft A b := by
  have hrot : change (rotLeftPath A b P)
      - change (rotLeftPath A b (P * A.R))
      = 2 * π * rotIncLeft A b := by
    have hcP : Clear (rotLeftPath A b P) :=
      clear_rotLeftPath_of_avoid u (fun t ht => by
        intro h
        apply (havoid t ht).1
        have h2 := congrArg (fun z => -Complex.I * z) h
        dsimp only at h2
        rw [← mul_assoc] at h2
        simpa using h2)
    have hcPR : Clear (rotLeftPath A b (P * A.R)) :=
      clear_rotLeftPath_of_avoid u (fun t ht => by
        intro h
        apply (havoid t ht).2
        have h2 := congrArg (fun z => -Complex.I * z) h
        dsimp only at h2
        rw [← mul_assoc] at h2
        simpa using h2)
    have hquot : change (fun t => rotLeftPath A b P t
          / rotLeftPath A b (P * A.R) t)
        = change (fun t : I => cross (-Complex.I * P)
            (-Complex.I * (P * A.R))
            (A.γ (b + (t : ℝ) * (A.r - b)))) := by
      apply change_eq_of_bearing_eq
        ⟨(hcP.1.div hcPR.1 (fun t => hcPR.2 t)), fun t =>
          div_ne_zero (hcP.2 t) (hcPR.2 t)⟩
      · refine ⟨?_, fun t => ?_⟩
        · unfold cross
          exact ((A.cg.comp (continuous_const.add
              (continuous_subtype_val.mul
                continuous_const))).sub
              continuous_const).mul
            (Complex.continuous_conj.comp
              ((A.cg.comp (continuous_const.add
                (continuous_subtype_val.mul
                  continuous_const))).sub continuous_const))
        · have hmem := param_mem_Icc u.br.le t
          unfold cross
          exact mul_ne_zero
            (sub_ne_zero.mpr (havoid _ hmem).1)
            (star_ne_zero.mpr
              (sub_ne_zero.mpr (havoid _ hmem).2))
      · intro t
        have hmem := param_mem_Icc u.br.le t
        have h1 : rotLeftPath A b P t
            / rotLeftPath A b (P * A.R) t
            = (A.γ (b + (t : ℝ) * (A.r - b)) + Complex.I * P)
              / (A.γ (b + (t : ℝ) * (A.r - b))
                + Complex.I * (P * A.R)) := by
          unfold rotLeftPath
          rw [div_eq_div_iff
            (sub_ne_zero.mpr (by
              intro h
              apply (havoid _ hmem).2
              have h2 := congrArg (fun z => -Complex.I * z) h
              dsimp only at h2
              rw [← mul_assoc] at h2
              simpa using h2))
            (by
              intro h
              apply (havoid _ hmem).2
              linear_combination h)]
          linear_combination
            (A.γ (b + (t : ℝ) * (A.r - b)) * (P * A.R - P)) *
              Complex.I_mul_I
        simp only [Pi.div_apply]
        rw [h1]
        have h2 : (A.γ (b + (t : ℝ) * (A.r - b)) + Complex.I * P)
            = A.γ (b + (t : ℝ) * (A.r - b)) - (-Complex.I * P) := by
          ring
        have h3 : (A.γ (b + (t : ℝ) * (A.r - b))
              + Complex.I * (P * A.R))
            = A.γ (b + (t : ℝ) * (A.r - b))
              - (-Complex.I * (P * A.R)) := by
          ring
        rw [h2, h3, PinchLoopLinking.bearing_div'
          (sub_ne_zero.mpr (havoid _ hmem).1)
          (sub_ne_zero.mpr (havoid _ hmem).2)]
        unfold cross
        rw [bearing_mul_conj
          (sub_ne_zero.mpr (havoid _ hmem).1)
          (sub_ne_zero.mpr (havoid _ hmem).2)]
    rw [← change_div hcP hcPR, hquot]
    unfold rotIncLeft
    field_simp
  unfold wingWindLeft
  have harc := arc_change_diff (A := A) A.c s
  field_simp
  linarith [harc, hrot]

/-- Winding constancy on a preconnected set avoiding
the right loop: continuity of argument change in the
point plus integer constancy.  This is the step pass 33
lacked a winding API for; it needs no Jordan theorem,
no embeddedness, no simplicity. -/
theorem wingWindRight_eq_of_preconnected_avoid
    (u : UnitPair A k b s d T)
    {Q : Set ℂ} (hQ : IsPreconnected Q)
    (hdisj : Disjoint Q (wingLoopRight A b s))
    {Z₁ Z₂ : ℂ} (h1 : Z₁ ∈ Q) (h2 : Z₂ ∈ Q) :
    wingWindRight A b s Z₁ = wingWindRight A b s Z₂ := by
  have havoid : ∀ Z ∈ Q,
      (∀ t ∈ Icc b A.r, A.γ t ≠ Z) ∧
      (∀ t ∈ Icc A.c s, -Complex.I * A.γ t ≠ Z) := by
    intro Z hZ
    constructor
    · intro t ht h
      exact Set.disjoint_left.mp hdisj hZ
        (Or.inl ⟨t, ht, h⟩)
    · intro t ht h
      exact Set.disjoint_left.mp hdisj hZ
        (Or.inr ⟨A.γ t, ⟨t, ht, rfl⟩, h⟩)
  apply int_const_of_preconnected hQ _ _ h1 h2
  · -- continuity on Q, via the subtype
    rw [continuousOn_iff_continuous_restrict]
    have hcont1 : Continuous fun Z : Q =>
        change (arcPath A b A.r Z) := by
      apply change_cont (f := fun p : Q × I =>
        A.γ (b + (p.2 : ℝ) * (A.r - b)) - (p.1 : ℂ))
      · exact (A.cg.comp (continuous_const.add
          ((continuous_subtype_val.comp continuous_snd).mul
            continuous_const))).sub
          (continuous_subtype_val.comp continuous_fst)
      · rintro ⟨⟨Z, hZ⟩, t⟩
        exact sub_ne_zero.mpr
          ((havoid Z hZ).1 _ (param_mem_Icc u.br.le t))
    have hcont2 : Continuous fun Z : Q =>
        change (rotRightPath A s Z) := by
      apply change_cont (f := fun p : Q × I =>
        -Complex.I * A.γ (A.c + (p.2 : ℝ) * (s - A.c))
          - (p.1 : ℂ))
      · exact (continuous_const.mul (A.cg.comp
          (continuous_const.add
            ((continuous_subtype_val.comp continuous_snd).mul
              continuous_const)))).sub
          (continuous_subtype_val.comp continuous_fst)
      · rintro ⟨⟨Z, hZ⟩, t⟩
        exact sub_ne_zero.mpr
          ((havoid Z hZ).2 _ (param_mem_Icc u.cs.le t))
    exact ((hcont1.sub hcont2).div_const _)
  · intro Z hZ
    exact wingWindRight_int u (havoid Z hZ).1 (havoid Z hZ).2

/-- Mirror constancy for the left loop. -/
theorem wingWindLeft_eq_of_preconnected_avoid
    (u : UnitPair A k b s d T)
    {Q : Set ℂ} (hQ : IsPreconnected Q)
    (hdisj : Disjoint Q (wingLoopLeft A b s))
    {Z₁ Z₂ : ℂ} (h1 : Z₁ ∈ Q) (h2 : Z₂ ∈ Q) :
    wingWindLeft A b s Z₁ = wingWindLeft A b s Z₂ := by
  have havoid : ∀ Z ∈ Q,
      (∀ t ∈ Icc A.c s, A.γ t ≠ Z) ∧
      (∀ t ∈ Icc b A.r, Complex.I * A.γ t ≠ Z) := by
    intro Z hZ
    constructor
    · intro t ht h
      exact Set.disjoint_left.mp hdisj hZ
        (Or.inl ⟨t, ht, h⟩)
    · intro t ht h
      exact Set.disjoint_left.mp hdisj hZ
        (Or.inr ⟨A.γ t, ⟨t, ht, rfl⟩, h⟩)
  apply int_const_of_preconnected hQ _ _ h1 h2
  · rw [continuousOn_iff_continuous_restrict]
    have hcont1 : Continuous fun Z : Q =>
        change (arcPath A A.c s Z) := by
      apply change_cont (f := fun p : Q × I =>
        A.γ (A.c + (p.2 : ℝ) * (s - A.c)) - (p.1 : ℂ))
      · exact (A.cg.comp (continuous_const.add
          ((continuous_subtype_val.comp continuous_snd).mul
            continuous_const))).sub
          (continuous_subtype_val.comp continuous_fst)
      · rintro ⟨⟨Z, hZ⟩, t⟩
        exact sub_ne_zero.mpr
          ((havoid Z hZ).1 _ (param_mem_Icc u.cs.le t))
    have hcont2 : Continuous fun Z : Q =>
        change (rotLeftPath A b Z) := by
      apply change_cont (f := fun p : Q × I =>
        Complex.I * A.γ (b + (p.2 : ℝ) * (A.r - b))
          - (p.1 : ℂ))
      · exact (continuous_const.mul (A.cg.comp
          (continuous_const.add
            ((continuous_subtype_val.comp continuous_snd).mul
              continuous_const)))).sub
          (continuous_subtype_val.comp continuous_fst)
      · rintro ⟨⟨Z, hZ⟩, t⟩
        exact sub_ne_zero.mpr
          ((havoid Z hZ).2 _ (param_mem_Icc u.br.le t))
    exact ((hcont1.sub hcont2).div_const _)
  · intro Z hZ
    exact wingWindLeft_int u (havoid Z hZ).1 (havoid Z hZ).2

private theorem norm_P : ‖P‖ = Real.sqrt 2 := by
  rw [Complex.norm_def]
  norm_num [P, Complex.normSq_apply]

private theorem avoid_right_Icc_of_exterior
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0) :
    ∀ t ∈ Icc A.c s,
      A.γ t ≠ Complex.I * P ∧ A.γ t ≠ Complex.I * (P * A.R) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | htc
  · rw [A.data.atC]
    constructor
    · intro h
      have h2 := congrArg (fun z => -Complex.I * z) h
      dsimp only at h2
      rw [← mul_assoc] at h2
      simp only [neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h2
      rw [P] at h2
      exact absurd (congrArg Complex.im h2) (by norm_num)
    · intro h
      have hnorm := congrArg norm h
      simp only [Complex.norm_I, norm_mul, A.unit, mul_one, one_mul] at hnorm
      rw [norm_P] at hnorm
      have : Real.sqrt 2 ≠ 1 := by
        rw [Ne, Real.sqrt_eq_one]
        norm_num
      exact this hnorm.symm
  rcases ht.2.eq_or_lt with rfl | hts
  · rw [u.last_mark]
    constructor
    · intro h
      have hnorm := congrArg norm h
      simp only [norm_mul, Complex.norm_I, A.unit, mul_one, one_mul] at hnorm
      rw [norm_P] at hnorm
      have : Real.sqrt 2 ≠ 1 := by
        rw [Ne, Real.sqrt_eq_one]
        norm_num
      exact this hnorm.symm
    · intro h
      have h2 := congrArg (fun z => -Complex.I * z) h
      dsimp only at h2
      rw [← mul_assoc, ← mul_assoc] at h2
      simp only [neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h2
      -- h2 : R = P * R, so P = 1 by cancellation (R ≠ 0)
      have hR : A.R ≠ 0 := by
        intro hR
        have hunit := A.unit
        rw [hR] at hunit
        simp at hunit
      have hP : P = 1 :=
        mul_right_cancel₀ hR (a := P) (b := A.R) (c := 1)
          (by rw [one_mul]; exact h2.symm)
      rw [P] at hP
      exact absurd (congrArg Complex.im hP) (by norm_num)
  · exact avoid_right_of_exterior u hsign ⟨htc, hts⟩

private theorem avoid_left_Icc_of_exterior
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0) :
    ∀ t ∈ Icc b A.r,
      A.γ t ≠ -Complex.I * P ∧ A.γ t ≠ -Complex.I * (P * A.R) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | htb
  · rw [u.one]
    constructor
    · intro h
      have hnorm := congrArg norm h
      simp only [norm_one, norm_mul, norm_neg,
        Complex.norm_I, mul_one, one_mul] at hnorm
      rw [norm_P] at hnorm
      have : Real.sqrt 2 ≠ 1 := by
        rw [Ne, Real.sqrt_eq_one]
        norm_num
      exact this hnorm.symm
    · intro h
      have hnorm := congrArg norm h
      simp only [norm_one, norm_mul, norm_neg,
        Complex.norm_I, A.unit, mul_one, one_mul] at hnorm
      rw [norm_P] at hnorm
      have : Real.sqrt 2 ≠ 1 := by
        rw [Ne, Real.sqrt_eq_one]
        norm_num
      exact this hnorm.symm
  rcases ht.2.eq_or_lt with rfl | htr
  · rw [A.data.atR]
    constructor
    · intro h
      have hnorm := congrArg norm h
      simp only [A.unit, norm_mul, norm_neg,
        Complex.norm_I, mul_one, one_mul] at hnorm
      rw [norm_P] at hnorm
      have : Real.sqrt 2 ≠ 1 := by
        rw [Ne, Real.sqrt_eq_one]
        norm_num
      exact this hnorm.symm
    · intro h
      have hnorm := congrArg norm h
      simp only [A.unit, norm_mul, norm_neg,
        Complex.norm_I, mul_one, one_mul] at hnorm
      rw [norm_P] at hnorm
      have : Real.sqrt 2 ≠ 1 := by
        rw [Ne, Real.sqrt_eq_one]
        norm_num
      exact this hnorm.symm
  · exact avoid_left_of_exterior u hsign ⟨htb, htr⟩

/-- Exterior fat equality, unconditional: `T`-joining
forces the exterior coupling to vanish, with no
`WingLoopWinding` hypothesis.  The prediction corridor
is a preconnected set containing both predictions and
avoiding the exterior loop, and winding is constant on
it.  This deletes the named hypothesis from pass 33's
chain. -/
theorem exterior_coupling_eq_zero_unconditional
    (u : UnitPair A k b s d T)
    (n : Transport.NoExtra A b s) :
    ((∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0) ∧
      (A.φ A.r - A.φ b) - rotIncRight A s = 0) ∨
    ((∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0) ∧
      (A.φ s - A.φ A.c) - rotIncLeft A b = 0) := by
  have hpre : IsPreconnected (predPoint A '' T) :=
    u.parents.1.image _ continuous_predPoint.continuousOn
  have hP : P ∈ predPoint A '' T :=
    ⟨(b, A.c, d), u.left, predPoint_left u⟩
  have hPR : P * A.R ∈ predPoint A '' T :=
    ⟨(A.r, s, d), u.right, predPoint_right u⟩
  rcases u.opposite n with ⟨hleft, -⟩ | ⟨-, hright⟩
  · refine Or.inr ⟨fun t ht => by simpa using hleft t ht, ?_⟩
    have hsign : ∀ t ∈ Ioo b A.r,
        k.ρ (Complex.I * A.γ t) < 0 :=
      fun t ht => by simpa using hleft t ht
    have hconst := wingWindLeft_eq_of_preconnected_avoid u
      hpre (predImage_avoid_wingLoopLeft u hsign) hP hPR
    have hsub := wingWindLeft_sub_eq_coupling u
      (avoid_left_Icc_of_exterior u hsign)
    linarith [hsub, hconst]
  · refine Or.inl ⟨fun t ht => by simpa using hright t ht, ?_⟩
    have hsign : ∀ t ∈ Ioo A.c s,
        k.ρ (-Complex.I * A.γ t) < 0 :=
      fun t ht => by simpa using hright t ht
    have hconst := wingWindRight_eq_of_preconnected_avoid u
      hpre (predImage_avoid_wingLoopRight u hsign) hP hPR
    have hsub := wingWindRight_sub_eq_coupling u
      (avoid_right_Icc_of_exterior u hsign)
    linarith [hsub, hconst]

/-- The tight double spiral cannot carry the package,
with no named hypotheses: both couplings nonzero is
impossible under `UnitPair + NoExtra`. -/
theorem not_unitPair_of_couplings_ne_zero_unconditional
    (u : UnitPair A k b s d T)
    (n : Transport.NoExtra A b s)
    (hr : (A.φ A.r - A.φ b) - rotIncRight A s ≠ 0)
    (hl : (A.φ s - A.φ A.c) - rotIncLeft A b ≠ 0) :
    False := by
  rcases exterior_coupling_eq_zero_unconditional u n with
    ⟨-, h⟩ | ⟨-, h⟩
  · exact hr h
  · exact hl h

/-- Rotation identity: the left loop is the right loop
rotated by `i`, with reversed cycle orientation, so
`wingWindLeft Z = -wingWindRight (-i Z)` under the
avoidance that makes both sides' changes meaningful. -/
theorem wingWindLeft_eq_neg_wingWindRight
    (u : UnitPair A k b s d T) {Z : ℂ}
    (hR : ∀ t ∈ Icc A.c s, A.γ t ≠ Z)
    (hL : ∀ t ∈ Icc b A.r, A.γ t ≠ -Complex.I * Z) :
    wingWindLeft A b s Z
      = -wingWindRight A b s (-Complex.I * Z) := by
  have h1 : change (rotRightPath A s (-Complex.I * Z))
      = change (arcPath A A.c s Z) := by
    have heq : rotRightPath A s (-Complex.I * Z)
        = fun t => -Complex.I * arcPath A A.c s Z t := by
      funext t
      unfold rotRightPath arcPath
      ring
    rw [heq]
    exact change_const_mul (by simp)
      (clear_arcPath_of_avoid u.cs.le hR)
  have h2 : change (rotLeftPath A b Z)
      = change (arcPath A b A.r (-Complex.I * Z)) := by
    have heq : rotLeftPath A b Z
        = fun t => Complex.I * arcPath A b A.r (-Complex.I * Z) t := by
      funext t
      unfold rotLeftPath arcPath
      linear_combination (-Z) * Complex.I_mul_I
    rw [heq]
    exact change_const_mul Complex.I_ne_zero
      (clear_arcPath_of_avoid u.br.le hL)
  unfold wingWindLeft wingWindRight
  rw [h1, h2]
  ring

/-- The interior coupling is a rotated-prediction
winding difference of the exterior loop.  Both
couplings therefore vanish if `-iP, -i(P*R)` lie in one
preconnected set avoiding the right loop; the pocket
position of the rotated predictions is the exact
remaining obstruction. -/
theorem interior_coupling_eq_rotated_winding
    (u : UnitPair A k b s d T)
    (havoid : ∀ t ∈ Icc b A.r,
      A.γ t ≠ -Complex.I * P ∧ A.γ t ≠ -Complex.I * (P * A.R)) :
    (A.φ s - A.φ A.c) - rotIncLeft A b
      = -(wingWindRight A b s (-Complex.I * P)
          - wingWindRight A b s (-Complex.I * (P * A.R))) := by
  rw [← wingWindLeft_sub_eq_coupling u havoid,
    wingWindLeft_eq_neg_wingWindRight u
      (fun t _ => (A.data.valid t).1)
      (fun t ht => (havoid t ht).1),
    wingWindLeft_eq_neg_wingWindRight u
      (fun t _ => (A.data.valid t).2.1)
      (fun t ht => (havoid t ht).2)]
  ring

/-- Both couplings vanish when the right side is
exterior and the rotated predictions lie in one
preconnected set avoiding the right loop. -/
theorem both_couplings_eq_zero_of_rotated_avoid
    (u : UnitPair A k b s d T)
    (hsign : ∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0)
    (havoid : ∀ t ∈ Icc b A.r,
      A.γ t ≠ -Complex.I * P ∧ A.γ t ≠ -Complex.I * (P * A.R))
    {Q : Set ℂ} (hQ : IsPreconnected Q)
    (hdisj : Disjoint Q (wingLoopRight A b s))
    (h1 : -Complex.I * P ∈ Q)
    (h2 : -Complex.I * (P * A.R) ∈ Q) :
    (A.φ A.r - A.φ b) - rotIncRight A s = 0 ∧
    (A.φ s - A.φ A.c) - rotIncLeft A b = 0 := by
  have hpre : IsPreconnected (predPoint A '' T) :=
    u.parents.1.image _ continuous_predPoint.continuousOn
  have hP : P ∈ predPoint A '' T :=
    ⟨(b, A.c, d), u.left, predPoint_left u⟩
  have hPR : P * A.R ∈ predPoint A '' T :=
    ⟨(A.r, s, d), u.right, predPoint_right u⟩
  constructor
  · have hconst := wingWindRight_eq_of_preconnected_avoid u
      hpre (predImage_avoid_wingLoopRight u hsign) hP hPR
    have hsub := wingWindRight_sub_eq_coupling u
      (avoid_right_Icc_of_exterior u hsign)
    linarith [hsub, hconst]
  · rw [interior_coupling_eq_rotated_winding u havoid,
      wingWindRight_eq_of_preconnected_avoid u hQ hdisj h1 h2]
    simp

/-- The Jordan winding bound for the wing loops, named
as a hypothesis: winding of each embedded loop around
any point off it lies in `{-1, 0, 1}`.  Same strength
as pass 32's `JordanLoopBound`, which it implies; the
new content is matching at each prediction separately. -/
def WingLoopJordanBound (A : Reading) (b s : ℝ) : Prop :=
  (∀ Z ∉ wingLoopRight A b s,
    wingWindRight A b s Z ∈ ({-1, 0, 1} : Set ℝ)) ∧
  (∀ Z ∉ wingLoopLeft A b s,
    wingWindLeft A b s Z ∈ ({-1, 0, 1} : Set ℝ))

/-- Individual tentacle matching under the Jordan
bound: the wing-loop winding at any point off the loop
has absolute value at most one, so an excursion of one
arc around a prediction must be replicated by the
rotated arc around the same prediction. -/
theorem abs_wingWindRight_le_one
    (h : WingLoopJordanBound A b s)
    {Z : ℂ} (hZ : Z ∉ wingLoopRight A b s) :
    |wingWindRight A b s Z| ≤ 1 := by
  have := h.1 Z hZ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h | h | h <;> rw [h] <;> norm_num

theorem abs_wingWindLeft_le_one
    (h : WingLoopJordanBound A b s)
    {Z : ℂ} (hZ : Z ∉ wingLoopLeft A b s) :
    |wingWindLeft A b s Z| ≤ 1 := by
  have := h.2 Z hZ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h | h | h <;> rw [h] <;> norm_num

/-- Every excursion is paid for in segment contacts:
each half-integer level strictly between the endpoint
phases of an arc is attained at an interior parameter
whose curve point lies on the open segment `P--P*R`.
Distinct levels give distinct parameters. -/
theorem exists_contact_of_level_between {u v : ℝ}
    (huv : u < v) {n : ℤ}
    (h : (A.φ u < 1 / 2 + n ∧ 1 / 2 + n < A.φ v) ∨
      (A.φ v < 1 / 2 + n ∧ 1 / 2 + n < A.φ u)) :
    ∃ t ∈ Ioo u v, A.φ t = 1 / 2 + n ∧
      Inside P (P * A.R) (A.γ t) := by
  have hcont : ContinuousOn A.φ (Icc u v) :=
    A.data.cont.continuousOn
  obtain ⟨t, ht, hφt⟩ : ∃ t ∈ Icc u v, A.φ t = 1 / 2 + n := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc huv.le hcont
        ⟨h1.le, h2.le⟩
    · exact intermediate_value_Icc' huv.le hcont
        ⟨h1.le, h2.le⟩
  refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, hφt,
    (half_integer_iff_inside A t).mp ⟨n, hφt⟩⟩
  · intro htu
    rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [htu, hφt] at h1
      exact lt_irrefl _ h1
    · rw [htu, hφt] at h2
      exact lt_irrefl _ h2
  · intro htv
    rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
    · rw [← htv, hφt] at h2
      exact lt_irrefl _ h2
    · rw [← htv, hφt] at h1
      exact lt_irrefl _ h1

end SquarePeg.TentacleWinding
end
