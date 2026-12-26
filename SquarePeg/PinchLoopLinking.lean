import SquarePeg.LinkingInvariant
import SquarePeg.LiftPivotCoupling

/-!
# Pinch-loop linking from phase/pivot data

Forty-fifth pass (December 25).  Pass 38 closed the pinch
strands with the between-segment to get a pinch loop whose
separation of the predictions would be genuine linking
content, and pass 39 named the missing input
`PinchLoopWinding`: a nonzero winding difference of that
loop around `P` versus `P * R`.  This pass asks whether
phase/pivot data -- the `Φ` variation `β - α`, wing
excursions, contact order -- forces that difference to be
nonzero.

The winding difference is now defined, not hypothesized
(`pinchWind`, `pinchWindDiff`: argument change along the
curve arc between the contacts plus the straight segment
return, in turns), and it has an exact formula:

  `pinchWindDiff A u v τu τv = A.φ v - A.φ u`

(`pinchWindDiff_eq`).  The segment return contributes
nothing around either prediction: from `P` it is a
positive real multiple of the fixed vector `P * R - P`,
from `P * R` a positive real multiple of `P - P * R`, so
its argument is constant (`segReturn_change_P`,
`segReturn_change_PR`).  The arc contributes the phase
excursion, because `φ` is exactly the argument lift of
the Möbius ratio `(γ t - P) / (γ t - P * R)`
(`arc_change_diff`).  Contact order along the segment
(`τu` versus `τv`) does not appear in the formula at all.

That formula kills the route as a closer.  At segment
contacts `φ` is a half-integer, so the difference is the
difference of contact levels (`pinchWindDiff_contacts`),
and a same-level contact pair -- one contact on the gap
arc, one on the far arc, at the *same* half-integer level
-- always exists (`exists_same_level_contacts`, the pair
the pass-27 contact proof already constructs).  For that
pair the winding difference is exactly zero
(`exists_pinchWindDiff_eq_zero`): the pinch loop winds
the same number of times around both predictions, so no
winding-difference separation is available.  A nonzero
difference requires contacts at different levels, i.e.
`φ` overshoot on one of the arcs beyond the level the
other arc reaches; neither the `Φ` wall variation
`β - α` (wing increments on the *wing* arcs, disjoint
from the gap/far contact arcs), nor contact order, nor
pivot data forces overshoot.  The designs confirm the
zero alternative: split-lobe and the best hill-climb
candidate have unique contacts at the same level, pinch
loop winding `1` around both predictions and `0` around
the exterior slit midpoint -- the loop separates the slit
from the predictions, not the predictions from each
other (float script
`research/2026-12-25-pinch-loop-linking.py`).

What remains conditional is the separation implication
itself: nonzero winding difference would separate, but
that is the named `PinchLoopWinding` hypothesis of
pass 39, and under joining plus a bay between-segment it
forces the difference -- hence the contact levels -- to
agree (`phi_eq_of_joining_of_bay_segment`): in the
package, different-level contacts can only occur when the
between-segment re-enters the interior.  Individual pinch
windings at genuine contacts are integers
(`pinchWind_int`), and the complementary loop has the
negated difference under calibration
(`pinchWindDiff_complementary`).  Route (2), C4, and ROOT
remain open.
-/

noncomputable section
namespace SquarePeg.PinchLoopLinking
open Set Filter Topology Real SidePasting Transport Mirror Nested
  AlignedIncidence
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
  NonCollapseEnd ChartBundle PhaseHeightChart PhasePivotBound
  WingWinding SheetSeparation FatRightWing NestingCrossing
  PocketContactOrder SpiralCorridor PinchBay LinkingInvariant
open scoped unitInterval ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- The curve arc from parameter `u` to parameter `v`,
seen from the point `Z`. -/
def arcPath (A : Reading) (u v : ℝ) (Z : ℂ) : I → ℂ :=
  fun s => A.γ (u + (s : ℝ) * (v - u)) - Z

/-- The straight segment return from the contact at segment
parameter `τv` to the contact at `τu`, seen from `Z`. -/
def segReturn (A : Reading) (τu τv : ℝ) (Z : ℂ) : I → ℂ :=
  fun s => segPoint A (τv + (s : ℝ) * (τu - τv)) - Z

/-- Winding of the pinch loop (arc `u → v` plus segment
return `τv → τu`) around `Z`, in turns. -/
def pinchWind (A : Reading) (u v τu τv : ℝ) (Z : ℂ) : ℝ :=
  (change (arcPath A u v Z) + change (segReturn A τu τv Z))
    / (2 * π)

/-- The pinch-loop winding difference around the two
predictions: the quantity pass 39 could only hypothesize. -/
def pinchWindDiff (A : Reading) (u v τu τv : ℝ) : ℝ :=
  pinchWind A u v τu τv P - pinchWind A u v τu τv (P * A.R)

theorem coe_bearing' {z : ℂ} (hz : z ≠ 0) :
    (bearing z : ℂ) = z / ‖z‖ := by
  have e := Complex.norm_mul_exp_arg_mul_I z
  have hnorm : (‖z‖ : ℂ) ≠ 0 :=
    by exact_mod_cast norm_ne_zero_iff.mpr hz
  apply (eq_div_iff hnorm).mpr
  rw [mul_comm]
  exact e

theorem bearing_div' {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    bearing (z / w) = bearing z / bearing w := by
  apply Circle.ext
  rw [Circle.coe_div, coe_bearing' (div_ne_zero hz hw),
    coe_bearing' hz, coe_bearing' hw, norm_div]
  field_simp
  ring

/-- Argument change of a quotient of clear paths. -/
theorem change_div {u v : I → ℂ} (hu : Clear u) (hv : Clear v) :
    change (fun s => u s / v s) = change u - change v := by
  obtain ⟨l, hl⟩ := hu.lift
  obtain ⟨m, hm⟩ := hv.lift
  have h : Reads (fun s => u s / v s) (fun s => l s - m s) := by
    refine ⟨hl.1.sub hm.1, fun s => ?_⟩
    rw [Circle.exp_sub, hl.2, hm.2,
      bearing_div' (hu.2 s) (hv.2 s)]
  rw [h.eval, hl.eval, hm.eval]
  ring

/-- A path that is a positive real multiple of a fixed
nonzero vector has constant argument. -/
theorem change_posReal_mul_eq_zero {a : I → ℝ} {w : ℂ}
    (ha : ∀ s, 0 < a s) (hw : w ≠ 0) :
    change (fun s => (a s : ℂ) * w) = 0 := by
  have h : Reads (fun s => (a s : ℂ) * w)
      (fun _ => Complex.arg w) := by
    refine ⟨continuous_const, fun s => ?_⟩
    apply Circle.ext
    show (bearing w : ℂ) = _
    rw [coe_bearing' hw, coe_bearing' (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (ha s).ne') hw),
      norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (ha s)]
    push_cast
    exact (mul_div_mul_left w (‖w‖ : ℂ)
      (Complex.ofReal_ne_zero.mpr (ha s).ne')).symm
  rw [h.eval]
  simp

theorem exp_eq_bearing_of_spin {z : ℂ} {t : ℝ}
    (hz : z ≠ 0) (h : Spin z t) :
    Circle.exp (2 * π * t) = bearing z := by
  apply Circle.ext
  rw [coe_bearing' hz]
  unfold Spin at h
  have hnorm : (‖z‖ : ℂ) ≠ 0 :=
    by exact_mod_cast norm_ne_zero_iff.mpr hz
  apply (eq_div_iff hnorm).mpr
  rw [mul_comm]
  exact h

theorem clear_arcPath {u v : ℝ} {Z : ℂ}
    (hZ : ∀ t, A.γ t ≠ Z) : Clear (arcPath A u v Z) :=
  ⟨(A.cg.comp ((continuous_const.add
      (continuous_subtype_val.mul continuous_const)))).sub
      continuous_const,
    fun _s => sub_ne_zero.mpr (hZ _)⟩

/-- The arc contribution to the winding difference is the
phase excursion: `φ` is the argument lift of the Möbius
ratio, so the difference of argument changes around the
two predictions is `2π (φ v - φ u)`. -/
theorem arc_change_diff (u v : ℝ) :
    change (arcPath A u v P)
      - change (arcPath A u v (P * A.R))
      = 2 * π * (A.φ v - A.φ u) := by
  have hclearP : Clear (arcPath A u v P) :=
    clear_arcPath (fun t => (A.data.valid t).1)
  have hclearPR : Clear (arcPath A u v (P * A.R)) :=
    clear_arcPath (fun t => (A.data.valid t).2.1)
  have hratio : (fun s => arcPath A u v P s
        / arcPath A u v (P * A.R) s)
      = fun s : I => mob A.R (A.γ (u + (s : ℝ) * (v - u))) := by
    funext s
    rfl
  have hreads : Reads
      (fun s : I => mob A.R (A.γ (u + (s : ℝ) * (v - u))))
      (fun s : I => 2 * π * A.φ (u + (s : ℝ) * (v - u))) := by
    refine ⟨continuous_const.mul (A.data.cont.comp
      (continuous_const.add
        (continuous_subtype_val.mul continuous_const))),
      fun s => ?_⟩
    exact exp_eq_bearing_of_spin (A.off _).ne
      (spin_mob (A.off _) (A.data.valid _).2.2)
  rw [← change_div hclearP hclearPR, hratio, hreads.eval]
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  rw [h1, h0]
  have hv' : u + 1 * (v - u) = v := by ring
  have hu' : u + 0 * (v - u) = u := by ring
  rw [hv', hu']
  ring

/-- The segment return has constant argument as seen from
`P`: it is a positive real multiple of `P * R - P`. -/
theorem segReturn_change_P {τu τv : ℝ}
    (hτu : τu ∈ Ioo (0 : ℝ) 1) (hτv : τv ∈ Ioo (0 : ℝ) 1) :
    change (segReturn A τu τv P) = 0 := by
  have hpos : ∀ s : I, 0 < τv + (s : ℝ) * (τu - τv) := by
    intro s
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    nlinarith [hτu.1, hτv.1, hs0, hs1,
      mul_nonneg hs0 (sub_nonneg.mpr hτu.1.le),
      mul_nonneg (sub_nonneg.mpr hs1) hτv.1.le]
  have hform : segReturn A τu τv P
      = fun s : I => ((τv + (s : ℝ) * (τu - τv) : ℝ) : ℂ)
          * (P * A.R - P) := by
    funext s
    unfold segReturn segPoint
    push_cast
    ring
  rw [hform]
  exact change_posReal_mul_eq_zero hpos
    (sub_ne_zero.mpr (fun h => A.ne (by
      have : P * A.R = P * 1 := by rw [h, mul_one]
      exact mul_left_cancel₀ P_ne this)))

/-- The segment return has constant argument as seen from
`P * R`: it is a positive real multiple of `P - P * R`. -/
theorem segReturn_change_PR {τu τv : ℝ}
    (hτu : τu ∈ Ioo (0 : ℝ) 1) (hτv : τv ∈ Ioo (0 : ℝ) 1) :
    change (segReturn A τu τv (P * A.R)) = 0 := by
  have hpos : ∀ s : I,
      0 < 1 - (τv + (s : ℝ) * (τu - τv)) := by
    intro s
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    nlinarith [hτu.2, hτv.2, hs0, hs1,
      mul_nonneg hs0 (sub_nonneg.mpr hτu.2.le),
      mul_nonneg (sub_nonneg.mpr hs1)
        (sub_nonneg.mpr hτv.2.le)]
  have hform : segReturn A τu τv (P * A.R)
      = fun s : I => ((1 - (τv + (s : ℝ) * (τu - τv)) : ℝ) : ℂ)
          * (P - P * A.R) := by
    funext s
    unfold segReturn segPoint
    push_cast
    ring
  rw [hform]
  exact change_posReal_mul_eq_zero hpos
    (sub_ne_zero.mpr (fun h => A.ne (by
      have : P * A.R = P * 1 := by rw [← h, mul_one]
      exact mul_left_cancel₀ P_ne this)))

/-- **Exact formula.**  The pinch-loop winding difference
around the predictions is the phase excursion between the
arc endpoints.  Segment contact order does not appear. -/
theorem pinchWindDiff_eq {u v τu τv : ℝ}
    (hτu : τu ∈ Ioo (0 : ℝ) 1) (hτv : τv ∈ Ioo (0 : ℝ) 1) :
    pinchWindDiff A u v τu τv = A.φ v - A.φ u := by
  unfold pinchWindDiff pinchWind
  rw [segReturn_change_P hτu hτv, segReturn_change_PR hτu hτv]
  have h := arc_change_diff (A := A) u v
  have hπ : (2 : ℝ) * π ≠ 0 := by positivity
  field_simp
  linarith [h]

/-- At genuine contacts the winding difference is the
difference of contact levels. -/
theorem pinchWindDiff_contacts {u v τu τv : ℝ} {m n : ℤ}
    (hτu : τu ∈ Ioo (0 : ℝ) 1) (hτv : τv ∈ Ioo (0 : ℝ) 1)
    (hu : A.φ u = 1 / 2 + m) (hv : A.φ v = 1 / 2 + n) :
    pinchWindDiff A u v τu τv = n - m := by
  rw [pinchWindDiff_eq hτu hτv, hu, hv]
  ring

/-- A same-level contact pair always exists: one contact on
the gap arc and one on the far arc at the same half-integer
phase level.  This is the pair the pass-27 contact argument
already constructs; `segment_contacts_of_reading` forgot
the level agreement. -/
theorem exists_same_level_contacts (A : Reading) :
    ∃ n : ℤ, ∃ u ∈ Ioo A.r A.c, ∃ v ∈ Ioo A.c (A.r + 1),
      A.φ u = 1 / 2 + n ∧ A.φ v = 1 / 2 + n ∧
      Inside P (P * A.R) (A.γ u) ∧
      Inside P (P * A.R) (A.γ v) := by
  obtain ⟨n, hlevel⟩ := exists_half_level_between A
  have valid : ∀ t ∈ Icc A.r (A.r + 1),
      A.γ t ≠ P ∧ A.γ t ≠ P * A.R ∧
        Spin (cross P (P * A.R) (A.γ t)) (A.φ t) :=
    fun t _ => A.data.valid t
  obtain ⟨u, hu, hφu, hinsideu⟩ := strict_hit A.data.rc.le
    A.data.cont.continuousOn
    (fun t ht => valid t ⟨ht.1, by
      have := A.data.short; linarith [ht.2]⟩)
    rfl rfl hlevel
  have hlevel' : (A.φ A.c < 1 / 2 + n ∧
        1 / 2 + (n : ℝ) < A.φ (A.r + 1)) ∨
      (A.φ (A.r + 1) < 1 / 2 + n ∧
        1 / 2 + (n : ℝ) < A.φ A.c) := by
    rw [A.data.per]
    rcases hlevel with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
  obtain ⟨v, hv, hφv, hinsidev⟩ := strict_hit A.data.short.le
    A.data.cont.continuousOn
    (fun t ht => valid t ⟨by
      have := A.data.rc; linarith [ht.1], ht.2⟩)
    rfl rfl hlevel'
  exact ⟨n, u, hu, v, hv, hφu, hφv, hinsideu, hinsidev⟩

/-- **The kill.**  There is always a pinch loop through a
gap contact and a far contact whose winding difference
around the predictions is exactly zero.  Phase/pivot data
therefore cannot force a nonzero difference: nonzero
requires different-level contacts, i.e. `φ` overshoot that
nothing in the package supplies. -/
theorem exists_pinchWindDiff_eq_zero (A : Reading) :
    ∃ u ∈ Ioo A.r A.c, ∃ v ∈ Ioo A.c (A.r + 1),
      ∃ τu ∈ Ioo (0 : ℝ) 1, ∃ τv ∈ Ioo (0 : ℝ) 1,
      A.γ u = segPoint A τu ∧ A.γ v = segPoint A τv ∧
      pinchWindDiff A u v τu τv = 0 := by
  obtain ⟨n, u, hu, v, hv, hφu, hφv, ⟨τu, hτu, hγu⟩,
    ⟨τv, hτv, hγv⟩⟩ := exists_same_level_contacts A
  refine ⟨u, hu, v, hv, τu, hτu, τv, hτv, ?_, ?_, ?_⟩
  · unfold segPoint
    exact hγu
  · unfold segPoint
    exact hγv
  · rw [pinchWindDiff_eq hτu hτv, hφu, hφv]
    simp

theorem clear_segReturn {τu τv : ℝ} {Z : ℂ}
    (hτu : τu ∈ Ioo (0 : ℝ) 1) (hτv : τv ∈ Ioo (0 : ℝ) 1)
    (hZ : Z = P ∨ Z = P * A.R) :
    Clear (segReturn A τu τv Z) := by
  refine ⟨(continuous_segPoint.comp
    (continuous_const.add
      (continuous_subtype_val.mul continuous_const))).sub
      continuous_const, fun s => ?_⟩
  have hτ : τv + (s : ℝ) * (τu - τv) ∈ Ioo (0 : ℝ) 1 := by
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    constructor <;> nlinarith [hτu.1, hτu.2, hτv.1, hτv.2,
      hs0, hs1, mul_nonneg hs0 (sub_nonneg.mpr hτu.1.le),
      mul_nonneg (sub_nonneg.mpr hs1) hτv.1.le,
      mul_nonneg hs0 (sub_nonneg.mpr hτu.2.le),
      mul_nonneg (sub_nonneg.mpr hs1)
        (sub_nonneg.mpr hτv.2.le)]
  unfold segReturn segPoint
  rcases hZ with rfl | rfl
  · have hne : P * A.R - P ≠ 0 :=
      sub_ne_zero.mpr (fun h => A.ne (by
        have : P * A.R = P * 1 := by rw [h, mul_one]
        exact mul_left_cancel₀ P_ne this))
    have : P + ((τv + (s : ℝ) * (τu - τv) : ℝ) : ℂ)
        * (P * A.R - P) - P
        = ((τv + (s : ℝ) * (τu - τv) : ℝ) : ℂ)
          * (P * A.R - P) := by ring
    rw [this]
    exact mul_ne_zero
      (Complex.ofReal_ne_zero.mpr hτ.1.ne') hne
  · have hne : P * A.R - P ≠ 0 :=
      sub_ne_zero.mpr (fun h => A.ne (by
        have : P * A.R = P * 1 := by rw [h, mul_one]
        exact mul_left_cancel₀ P_ne this))
    have : P + ((τv + (s : ℝ) * (τu - τv) : ℝ) : ℂ)
        * (P * A.R - P) - P * A.R
        = (((τv + (s : ℝ) * (τu - τv)) - 1 : ℝ) : ℂ)
          * (P * A.R - P) := by
      push_cast
      ring
    rw [this]
    exact mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (by linarith [hτ.2])) hne

/-- Individual pinch windings at genuine contacts are
integers: the loop is closed, so its total argument
change is a multiple of `2π`. -/
theorem pinchWind_int {u v τu τv : ℝ} {Z : ℂ}
    (hτu : τu ∈ Ioo (0 : ℝ) 1) (hτv : τv ∈ Ioo (0 : ℝ) 1)
    (hγu : A.γ u = segPoint A τu)
    (hγv : A.γ v = segPoint A τv)
    (hZ : Z = P ∨ Z = P * A.R) :
    ∃ n : ℤ, pinchWind A u v τu τv Z = n := by
  have hclearArc : Clear (arcPath A u v Z) :=
    clear_arcPath (fun t => by
      rcases hZ with rfl | rfl
      · exact (A.data.valid t).1
      · exact (A.data.valid t).2.1)
  have hclearSeg : Clear (segReturn A τu τv Z) :=
    clear_segReturn hτu hτv hZ
  have hexp : Circle.exp
      (change (arcPath A u v Z)
        + change (segReturn A τu τv Z)) = 1 := by
    rw [Circle.exp_add, hclearArc.exp, hclearSeg.exp]
    have harc0 : arcPath A u v Z 0 = A.γ u - Z := by
      simp [arcPath]
    have harc1 : arcPath A u v Z 1 = A.γ v - Z := by
      simp [arcPath]
    have hseg0 : segReturn A τu τv Z 0
        = segPoint A τv - Z := by simp [segReturn]
    have hseg1 : segReturn A τu τv Z 1
        = segPoint A τu - Z := by simp [segReturn]
    rw [harc0, harc1, hseg0, hseg1, ← hγu, ← hγv,
      ← inv_div, inv_mul_cancel]
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hexp
  refine ⟨n, ?_⟩
  unfold pinchWind
  rw [hn]
  field_simp

/-- The complementary loop has the negated winding
difference, under calibration (which makes `φ` periodic). -/
theorem pinchWindDiff_complementary
    (u : UnitPair A k b s d T) {x v τx τv : ℝ}
    (hτx : τx ∈ Ioo (0 : ℝ) 1) (hτv : τv ∈ Ioo (0 : ℝ) 1) :
    pinchWindDiff A v (x + 1) τv τx
      = - pinchWindDiff A x v τx τv := by
  rw [pinchWindDiff_eq hτv hτx, pinchWindDiff_eq hτx hτv,
    phi_periodic_of_calibrated u x]
  ring

/-- Conditional constraint from joining: granting the named
separation hypothesis `PinchLoopWinding` at the actual
difference level, a bay between-segment forces the contact
levels to agree.  Different-level contacts in the package
therefore require the between-segment to re-enter the
interior; the hypothesis itself is not supplied by phase
data, since the same-level pair has difference zero. -/
theorem phi_eq_of_joining_of_bay_segment
    (u : UnitPair A k b s d T) {x v τx τv : ℝ} {m n : ℤ}
    (_hτx : τx ∈ Ioo (0 : ℝ) 1) (_hτv : τv ∈ Ioo (0 : ℝ) 1)
    (hφx : A.φ x = 1 / 2 + m) (hφv : A.φ v = 1 / 2 + n)
    (hw : PinchLoopWinding A (n - m))
    (hseg : ∀ τ ∈ Icc τv τx, k.ρ (segPoint A τ) ≤ 0) :
    A.φ v = A.φ x := by
  have h0 : n - m = 0 :=
    pinchLoop_winding_eq_zero_of_joining (u' := x) (v' := v)
      u hw hseg
  rw [hφx, hφv]
  have : (n : ℝ) = m := by
    have hnm : n = m := by omega
    rw [hnm]
  rw [this]

/-- The pass-39 named hypothesis is in fact vacuous as
stated: it quantifies over all parameter choices, including
the empty loop `pinchLoop A 1 0 1 0 = ∅`, which does not
separate.  So `PinchLoopWinding A w` alone forces `w = 0`
with no joining or bay hypothesis, and computes nothing
about any actual loop.  A usable replacement must tie the
difference to matched contacts, as `pinchWindDiff` does --
and there the canonical value is zero. -/
theorem pinchLoopWinding_eq_zero {w : ℤ}
    (hw : PinchLoopWinding A w) : w = 0 := by
  by_contra hw0
  have hsep := hw hw0 1 0 1 0
  have hempty : pinchLoop A 1 0 1 0 = ∅ := by
    unfold pinchLoop
    simp [Set.Icc_eq_empty (by norm_num : ¬ (1 : ℝ) ≤ 0)]
  rw [hempty] at hsep
  exact not_separates_empty hsep

end SquarePeg.PinchLoopLinking
