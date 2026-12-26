import SquarePeg.NestedParents
import SquarePeg.NestedOrder
import SquarePeg.TransportRetreat
import SquarePeg.JumpParam

/-!
# Realizing the Dec 19–20 C4-G hypotheses: what can and cannot
# be supplied

The Dec 19–20 families (paired contacts, radial retreats, both
radial orders, farthest contacts, axial orders, encounter,
reflected pairs, acute transport, nested four-triangles) are
conditional implications.  Their inputs cluster into bundles:
compatible calibrated charts (`SidePasting.Sectors` +
`SidePasting.Calibrated`), a preconnected genuine parent family
in the correct sign/label state with two diagonal limits, a
unit encounter (`Mirror.Reading` + `Transport.UnitPair`),
the selection restrictions `NoExtra`/`Only`, and exclusion of
the short-return barrier `Transport.Separates`.  None of these
inputs is constructed from an arbitrary Jordan curve anywhere in
the repo; see the research note
`research/2026-12-23-c4-centered-component-dichotomy.md`
(eighth pass) for the full inventory.

This module formalizes three boundary facts about realizability.

1. **Charts are realizable in the model case.**  For the unit
   circle `γc t = exp(2πit)` the full chart bundle
   `Sectors γc` + `Calibrated` is constructed explicitly
   (`unitCircleSectors`, `unitCircleCalibrated`).  The lift is
   `chartLift X Z = 1/2 + arg(1 - Z/X)/(2π)`, which works
   because `Re(1 - Z/X) > 0` whenever `‖Z‖ ≤ ‖X‖` and `Z ≠ X`.
   For a general Jordan curve this is exactly where Jordan
   separation / Schoenflies input enters: a signed test `ρ`
   vanishing exactly on the curve, a phase `α` extending the
   parametrization, and continuous argument lifts on the two
   sides.  No such construction exists in the repo or Mathlib.

2. **`Only` cannot be obtained by shrinking.**  There is a
   preconnected set of triples containing two wall parents and
   a third wall triple such that *every* preconnected subset
   containing the two parents also contains the third
   (`only_not_by_shrinking`).  So `Only` is a genuine extra
   selection hypothesis on the family, not an artifact that a
   smaller choice of `T` removes.

3. **Strict interior parents do not exist on the unit
   circle.**  If `D, B, C` are unit complex numbers with
   `C - D = i(B - D)`, then the predicted fourth corner
   `P = B + C - D` also has norm `1`
   (`norm_prediction_eq_one_of_unit`).  Hence the `Parents`
   condition `ρ(prediction) > 0` with `ρ = 1 - ‖·‖` is
   unsatisfiable on the circle: interior parents are a
   genuinely non-circular, square-free-regime phenomenon, and
   their existence for an arbitrary Jordan curve is geometric
   content, not formalism.

4. **The short-return barrier yields a diagonal contact**
   (`separates_diagonal_contact`): `Separates` forces an actual
   curve point on one of the four open diagonal segments at
   scale `t/√2 ≤ 1/√2`, linking transport to the axial contact
   type instead of leaving the barrier as a dead end.

C4/ROOT remain open.  Nothing here realizes the hypotheses for
an arbitrary square-free Jordan curve.
-/

noncomputable section
namespace SquarePeg.C4Realization
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

/-- The unit circle, parametrized with period one. -/
def γc (t : ℝ) : ℂ := (Circle.exp (2 * π * t) : ℂ)

/-- The argument lift used for both charts on the unit circle. -/
def chartLift (X Z : ℂ) : ℝ := 1 / 2 + Complex.arg (1 - Z / X) / (2 * π)

theorem norm_γc (t : ℝ) : ‖γc t‖ = 1 := by
  simp [γc, Complex.norm_exp]

theorem coe_bearing {z : ℂ} (hz : z ≠ 0) : (bearing z : ℂ) = z / ‖z‖ := by
  have e := Complex.norm_mul_exp_arg_mul_I z
  have hnorm : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  apply (eq_div_iff hnorm).mpr
  rw [mul_comm]
  exact e

theorem coe_bearing_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    (bearing z : ℂ) = z := by
  rw [coe_bearing (norm_pos_iff.mp (by rw [hz]; norm_num)), hz]
  simp

theorem mem_range_γc_iff {z : ℂ} : z ∈ range γc ↔ ‖z‖ = 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact norm_γc t
  · intro hz
    refine ⟨Complex.arg z / (2 * π), ?_⟩
    have hπ : (2 : ℝ) * π ≠ 0 := by positivity
    show γc (Complex.arg z / (2 * π)) = z
    simp only [γc, mul_div_cancel₀ _ hπ]
    exact coe_bearing_of_norm_one hz

/-- The key half-plane fact: `1 - Z/X` lies in the open right
half-plane whenever `‖Z‖ ≤ ‖X‖` and `Z ≠ X`. -/
theorem re_one_sub_div_pos {X Z : ℂ} (hX : X ≠ 0) (hle : ‖Z‖ ≤ ‖X‖)
    (hne : Z ≠ X) : 0 < (1 - Z / X).re := by
  have hnorm : ‖Z / X‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hX)]
    exact hle
  have hre : (Z / X).re ≤ 1 :=
    le_trans (Complex.re_le_norm _) hnorm
  simp only [Complex.sub_re, Complex.one_re]
  by_contra h
  push_neg at h
  have hre1 : (Z / X).re = 1 := le_antisymm hre (by linarith)
  have him : (Z / X).im = 0 := by
    have hsq : Complex.normSq (Z / X) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (Z / X)]
    rw [Complex.normSq_apply, hre1] at hsq
    nlinarith [sq_nonneg (Z / X).im]
  apply hne
  have : Z / X = 1 := Complex.ext hre1 (by simp [him])
  exact (div_eq_one_iff_eq hX).mp this

theorem abs_arg_one_sub_div_lt {X Z : ℂ} (hX : X ≠ 0) (hle : ‖Z‖ ≤ ‖X‖)
    (hne : Z ≠ X) : |Complex.arg (1 - Z / X)| < π / 2 := by
  have hre := re_one_sub_div_pos hX hle hne
  rw [abs_lt]
  constructor
  · exact Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre)
  · exact Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)

/-- The lift identity, valid for any nonzero anchor. -/
theorem exp_chartLift {X Z : ℂ} (hX : X ≠ 0) (hne : Z ≠ X) :
    Circle.exp (2 * π * chartLift X Z) = bearing (Z - X) / bearing X := by
  have hw : (1 : ℂ) - Z / X ≠ 0 := by
    intro h
    apply hne
    have : Z / X = 1 := by linear_combination -h
    exact (div_eq_one_iff_eq hX).mp this
  apply Subtype.ext
  simp only [chartLift, Circle.coe_exp, Circle.coe_div,
    coe_bearing (sub_ne_zero.mpr hne), coe_bearing hX]
  have hexp : Complex.exp
        (((2 * π * (1 / 2 + Complex.arg (1 - Z / X) / (2 * π)) : ℝ) : ℂ)
          * Complex.I)
      = -((1 - Z / X) / ‖1 - Z / X‖) := by
    have hπ : (2 : ℝ) * π ≠ 0 := by positivity
    have e1r : (2 * π * (1 / 2 + Complex.arg (1 - Z / X) / (2 * π)) : ℝ)
        = π + Complex.arg (1 - Z / X) := by field_simp
    have e1 : ((2 * π * (1 / 2 + Complex.arg (1 - Z / X) / (2 * π)) : ℝ) : ℂ)
        = (π : ℂ) + Complex.arg (1 - Z / X) := by
      rw [e1r]; push_cast; ring
    rw [e1, add_mul, Complex.exp_add]
    have e2 : Complex.exp (π * Complex.I) = -1 := by
      rw [Complex.exp_mul_I]; simp
    have e3 : Complex.exp (Complex.arg (1 - Z / X) * Complex.I)
        = (1 - Z / X) / ‖1 - Z / X‖ := by
      have e := Complex.norm_mul_exp_arg_mul_I (1 - Z / X)
      have hnorm : (‖(1 : ℂ) - Z / X‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr hw
      apply (eq_div_iff hnorm).mpr
      rw [mul_comm]; exact e
    rw [e2, e3]; ring
  rw [hexp]
  have hnorm : ‖(1 : ℂ) - Z / X‖ = ‖Z - X‖ / ‖X‖ := by
    have h : (1 : ℂ) - Z / X = (X - Z) / X := by
      rw [eq_div_iff hX]; field_simp
    rw [h, norm_div, norm_sub_rev]
  rw [hnorm]
  field_simp
  ring

theorem continuousOn_chartLift {S : Set (ℂ × ℂ)}
    (hS : ∀ u ∈ S, u.1 ≠ 0 ∧ ‖u.2‖ ≤ ‖u.1‖ ∧ u.2 ≠ u.1) :
    ContinuousOn (Function.uncurry chartLift) S := by
  apply ContinuousOn.add continuousOn_const
  apply ContinuousOn.div_const
  refine ContinuousOn.comp (g := Complex.arg) (t := Complex.slitPlane) ?_ ?_ ?_
  · intro w hw
    exact (Complex.continuousAt_arg hw).continuousWithinAt
  · apply ContinuousOn.sub continuousOn_const
    exact continuousOn_snd.div continuousOn_fst
      (fun u hu => (hS u hu).1)
  · intro u hu
    obtain ⟨hX, hle, hne⟩ := hS u hu
    left
    exact re_one_sub_div_pos hX hle hne

/-- The exterior chart for the unit circle. -/
def unitCircleChart : Hull.Chart γc where
  ext := {z | 1 ≤ ‖z‖}
  boundary := fun s => by simp [norm_γc]
  α := bearing
  χ := chartLift
  cont := by
    apply continuousOn_chartLift
    rintro ⟨X, Y⟩ ⟨hX, hY, hne⟩
    rw [mem_range_γc_iff] at hY
    exact ⟨norm_pos_iff.mp (by simp only [mem_setOf_eq] at hX; linarith : 0 < ‖X‖), by rw [hY]; exact hX,
      fun h => hne h.symm⟩
  lift := by
    intro X hX s hne
    have hs : ‖γc s‖ = 1 := norm_γc s
    have hX0 : X ≠ 0 := norm_pos_iff.mp (by
      simp only [mem_setOf_eq] at hX; linarith)
    exact exp_chartLift hX0 (fun h => hne h.symm)

/-- The full compatible chart bundle for the unit circle:
signed test `ρ z = 1 - ‖z‖`, interior and exterior lifts both
given by `chartLift`. -/
def unitCircleSectors : Sectors γc where
  k := unitCircleChart
  ρ := fun z => 1 - ‖z‖
  ψ := chartLift
  cr := continuous_const.sub continuous_norm
  outside := by
    intro Z hZ
    change 1 - ‖Z‖ ≤ 0 at hZ
    show Z ∈ {z | 1 ≤ ‖z‖}
    simp only [mem_setOf_eq]
    linarith
  boundary := by
    intro Z
    rw [mem_range_γc_iff]
    constructor <;> intro h <;> linarith
  alpha := by
    intro X hX Y hY h
    rw [mem_range_γc_iff] at hX hY
    have e := congrArg (fun u : Circle => (u : ℂ)) h
    simp only [unitCircleChart] at e
    rw [coe_bearing_of_norm_one hX, coe_bearing_of_norm_one hY] at e
    exact e
  positive := by
    intro X hX Y hY hne
    rw [mem_range_γc_iff] at hX hY
    have hX0 : X ≠ 0 := norm_pos_iff.mp (by rw [hX]; norm_num)
    have hY0 : Y ≠ 0 := norm_pos_iff.mp (by rw [hY]; norm_num)
    have a1 := abs_arg_one_sub_div_lt hX0 (by rw [hX, hY]) hne.symm
    have a2 := abs_arg_one_sub_div_lt hY0 (by rw [hX, hY]) hne
    have b1 : |Complex.arg (1 - Y / X) / (2 * π)| < 1 / 4 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * π),
        div_lt_iff₀ (by positivity : (0:ℝ) < 2 * π)]
      linarith [a1, Real.pi_pos]
    have b2 : |Complex.arg (1 - X / Y) / (2 * π)| < 1 / 4 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * π),
        div_lt_iff₀ (by positivity : (0:ℝ) < 2 * π)]
      linarith [a2, Real.pi_pos]
    simp only [gap, unitCircleChart, chartLift]
    constructor <;> linarith [abs_lt.mp b1 |>.1, abs_lt.mp b1 |>.2,
      abs_lt.mp b2 |>.1, abs_lt.mp b2 |>.2]
  cont := by
    apply continuousOn_chartLift
    rintro ⟨X, Z⟩ ⟨hX, hρ, hne⟩
    rw [mem_range_γc_iff] at hX
    exact ⟨norm_pos_iff.mp (by rw [hX]; norm_num),
      by rw [hX]; linarith, hne.symm⟩
  lift := by
    intro X hX Z hρ hne
    rw [mem_range_γc_iff] at hX
    exact exp_chartLift (norm_pos_iff.mp (by rw [hX]; norm_num)) hne.symm
  agree := by
    intro X _ Y _ _
    rfl

theorem unitCircleCalibrated : Calibrated unitCircleSectors where
  cont := by
    show Continuous fun t => ((Circle.exp (2 * π * t) : Circle) : ℂ)
    exact continuous_subtype_val.comp
      (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  param := by
    intro t
    show unitCircleSectors.k.α (γc t) = Circle.exp (2 * π * t)
    apply Subtype.ext
    simp only [unitCircleSectors, unitCircleChart]
    rw [coe_bearing_of_norm_one (norm_γc t)]
    rfl

/-- `Only` cannot be obtained by shrinking the parent family:
this preconnected arc of triples crosses the wall `pivot = 0`
three times, and every preconnected subset containing the two
endpoint parents also contains the middle wall triple.  Hence
no preconnected subfamily containing both parents satisfies
`Only`. -/
theorem only_not_by_shrinking :
    ∃ T : Set Triple, IsPreconnected T ∧
      (0, 2, 0) ∈ T ∧ (1, 3, 0) ∈ T ∧ (1 / 2, 5 / 2, 0) ∈ T ∧
      ∀ Q : Set Triple, Q ⊆ T → IsPreconnected Q →
        (0, 2, 0) ∈ Q → (1, 3, 0) ∈ Q → (1 / 2, 5 / 2, 0) ∈ Q := by
  let f : ℝ → Triple := fun t => (t, t + 2, t * (t - 1 / 2) * (t - 1))
  have hf : Continuous f := by
    refine Continuous.prodMk continuous_id ?_
    refine Continuous.prodMk (continuous_id.add continuous_const) ?_
    fun_prop
  refine ⟨range f, isPreconnected_range hf, ⟨0, by norm_num [f]⟩,
    ⟨1, by norm_num [f]⟩, ⟨1 / 2, by norm_num [f]⟩, ?_⟩
  intro Q hQT hQ h0 h1
  have hmem : (1 / 2 : ℝ) ∈ Prod.fst '' Q := by
    have h := hQ.intermediate_value h0 h1 continuous_fst.continuousOn
    apply h
    norm_num
  obtain ⟨q, hqQ, hq1⟩ := hmem
  obtain ⟨t, ht⟩ := hQT hqQ
  have ht1 : t = 1 / 2 := by
    have := congrArg Prod.fst ht
    simp only [f] at this
    exact this.trans hq1
  have : q = (1 / 2, 5 / 2, 0) := by
    rw [← ht, ht1]
    norm_num [f]
  rwa [this] at hqQ

/-- Corollary: for the arc above, no preconnected subfamily
containing both endpoint parents satisfies `Only`. -/
theorem only_not_by_shrinking' :
    ∃ T : Set Triple, IsPreconnected T ∧
      (0, 2, 0) ∈ T ∧ (1, 3, 0) ∈ T ∧
      ¬ ∃ Q : Set Triple, Q ⊆ T ∧ IsPreconnected Q ∧
        (0, 2, 0) ∈ Q ∧ (1, 3, 0) ∈ Q ∧ Nested.Only Q 0 1 2 3 0 := by
  obtain ⟨T, hT, h0, h1, hmid, hforce⟩ := only_not_by_shrinking
  refine ⟨T, hT, h0, h1, ?_⟩
  rintro ⟨Q, hQT, hQ, hQ0, hQ1, hOnly⟩
  have hmidQ := hforce Q hQT hQ hQ0 hQ1
  rcases hOnly _ hmidQ rfl with h | h <;> norm_num at h

/-- On the unit circle the predicted fourth corner of a
right-isosceles triangle with all vertices on the circle is
again on the circle. -/
theorem norm_prediction_eq_one_of_unit {D B C : ℂ}
    (hD : ‖D‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1)
    (h : C - D = Complex.I * (B - D)) : ‖B + C - D‖ = 1 := by
  have hC' : C = D + Complex.I * (B - D) := by linear_combination h
  have sqD : D.re ^ 2 + D.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq D
    rw [hD] at h
    simpa [Complex.normSq_apply, sq] using h
  have sqB : B.re ^ 2 + B.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq B
    rw [hB] at h
    simpa [Complex.normSq_apply, sq] using h
  have sqC : C.re ^ 2 + C.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq C
    rw [hC] at h
    simpa [Complex.normSq_apply, sq] using h
  have key : Complex.normSq (B + C - D) = 1 := by
    rw [hC'] at sqC ⊢
    simp only [Complex.normSq_apply] at sqC ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at sqC ⊢
    linear_combination sqC + sqB - sqD
  have : ‖B + C - D‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, key]
  nlinarith [norm_nonneg (B + C - D)]

/-- Hence a nonempty interior parent family does not exist on
the unit circle: the `Parents` condition
`ρ(prediction) > 0` with `ρ = 1 - ‖·‖` is unsatisfiable, since
the prediction always lies on the circle.  Interior parents
are genuinely non-circular geometric content. -/
theorem parents_empty_unitCircle {T : Set Triple}
    (hT : Parents unitCircleSectors T) : T = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨-, heq, hρ⟩ := hT.2 t ht
  have hnorm := norm_prediction_eq_one_of_unit
    (norm_γc t.2.2) (norm_γc t.1) (norm_γc t.2.1) heq
  simp only [unitCircleSectors] at hρ
  rw [hnorm] at hρ
  norm_num at hρ

/-- The short-return barrier is not a dead end: it forces a
genuine diagonal contact.  Applying `Blocks` to the segment
`D → C` gives a return point `t·i`, `0 < t ≤ 1`, and unwinding
`Mark`/`swap` places an actual curve point on one of the four
open diagonal segments at scale `t/√2 ≤ 1/√2`: on `D→Q` or
`D→Q′` (the two diagonal midpoints `Q=(1+i)/2`, `Q′=R(1+i)/2`)
or on a clockwise sibling.  This is the axial-type contact
type; it does not exclude the barrier or give a square, and
connectedness of the barrier is used only through `Blocks`. -/
theorem separates_diagonal_contact {A : Reading} {b s : ℝ}
    (h : Separates A b s) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ((∃ y ∈ Ioo b A.r, A.γ y = t * (1 + Complex.I) / 2 ∨
          A.γ y = t * A.R * (1 - Complex.I) / 2) ∨
      (∃ y ∈ Ioo A.c s, A.γ y = t * (-1 + Complex.I) / 2 ∨
          A.γ y = t * A.R * (1 + Complex.I) / 2)) := by
  obtain ⟨K, -, -, hRet, hBlocks⟩ := h
  obtain ⟨u, huK⟩ := hBlocks (fun u : I => ((u : ℝ) : ℂ) * Complex.I)
    (by fun_prop) (by simp) (by simp)
    (fun u => by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg u.2.1]
      exact u.2.2)
  obtain ⟨hpos, -, hmark⟩ := hRet _ huK
  have ht : (0 : ℝ) < u := by
    have : ‖((u : ℝ) : ℂ) * Complex.I‖ = (u : ℝ) := by
      simp [abs_of_nonneg u.2.1]
    rwa [this] at hpos
  refine ⟨(u : ℝ), ht, u.2.2, ?_⟩
  have hswap : swap A.R (((u : ℝ) : ℂ) * Complex.I) = (u : ℝ) * A.R := by
    simp [swap, Complex.ext_iff]
    constructor <;> simp [mul_comm, mul_assoc]
  rcases hmark with ⟨y, -, hy⟩ | ⟨y, -, hy⟩
  · rcases hy with ⟨hyI, hxy⟩ | ⟨hyI, hxy⟩
    · left
      refine ⟨y, hyI, Or.inl ?_⟩
      simp only [Encounter.P] at hxy
      linear_combination (-(1 - Complex.I) / 2) * hxy + ((A.γ y - (u : ℝ)) / 2) * Complex.I_mul_I
    · right
      refine ⟨y, hyI, Or.inl ?_⟩
      simp only [Encounter.P, map_add, map_one, Complex.conj_I] at hxy
      linear_combination (-(1 + Complex.I) / 2) * hxy + ((A.γ y + (u : ℝ)) / 2) * Complex.I_mul_I
  · rw [hswap] at hy
    rcases hy with ⟨hyI, hxy⟩ | ⟨hyI, hxy⟩
    · left
      refine ⟨y, hyI, Or.inr ?_⟩
      simp only [Encounter.P] at hxy
      linear_combination (-(1 - Complex.I) / 2) * hxy + (A.γ y / 2) * Complex.I_mul_I
    · right
      refine ⟨y, hyI, Or.inr ?_⟩
      simp only [Encounter.P, map_add, map_one, Complex.conj_I] at hxy
      linear_combination (-(1 + Complex.I) / 2) * hxy + (A.γ y / 2) * Complex.I_mul_I

/-- Clean dichotomy form: under the full transport package,
either the nested quartet alternative holds or there is a
genuine diagonal contact in one of the testing arcs. -/
theorem quartet_or_diagonal_contact {A : Reading} {k : Sectors A.γ}
    {T : Set Triple} {b s d : ℝ} (u : UnitPair A k b s d T)
    (miss : ¬ Exchange.HasCenteredSquare (range A.γ))
    (w : Nested.Only T b A.r A.c s d) (n : NoExtra A b s) :
    (∃ e, ∃ z ∈ ({A.r, A.c} : Set ℝ), ∃ l v K L,
      Nested.Families k b A.r A.c s d e z l v K L ∧
        Transport.Opposite k K L ∧ Nested.Directed k K L ∧
        Nested.Outcome k K L d e) ∨
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ((∃ y ∈ Ioo b A.r, A.γ y = t * (1 + Complex.I) / 2 ∨
          A.γ y = t * A.R * (1 - Complex.I) / 2) ∨
      (∃ y ∈ Ioo A.c s, A.γ y = t * (-1 + Complex.I) / 2 ∨
          A.γ y = t * A.R * (1 + Complex.I) / 2)) :=
  (Nested.ordered u miss w n).imp id separates_diagonal_contact


end SquarePeg.C4Realization
end
