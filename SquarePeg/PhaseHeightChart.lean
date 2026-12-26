import SquarePeg.NonCollapseEnd
import SquarePeg.ReversedMinimizer
import SquarePeg.ChartBundle

/-!
# Phase/height chart compatibility

Thirtieth pass (December 24).  Pass 28 isolated the missing
input as a compatibility lemma between the package's two
charts: the `Reading` phase `φ` (a lift of the argument of
`cross P (P*R) (γ t)`, i.e. of `(γ t - P) / (γ t - P*R)`)
versus the `Sectors` height `ρ (pred)`.  Pass 27 showed the
gap turn forces phase-difference variation `Φ = φ y - φ x`
along the maximal component (conditionally on vanishing wing
turn and small `Φ` at the left wall parent), and pass 28
showed forcing a non-collapse end from that variation is
square-strength.  This pass asks whether segment contacts,
`NoExtra`, and prediction interiority supply the coupling.

Pass criteria, stated in advance.  Close: a lemma connecting
`φ` at parent coordinates to height, leg, or pivot sign, in
scale-invariant (sign/infimum) form, strong enough that the
forced `Φ` variation yields a non-collapse end, a
half-subfamily, or a square via the earlier conditionals.
Kill: phase and height are independent in the relevant sense
-- `Φ` variation at floored height in both pivot halves, by
model or exact design.  Conditional: the exact extra
hypothesis named and shown sufficient, with its strength
identified.

Verdict: conditional, with the strong forms false or
square-strength.  What is proved is the one exact
chart-compatibility identity the package does contain
(`phi_eq_psi_sub_add_int`): since both wall predictions are
interior, the sector lift `ψ` applies at `P` and `P*R`, the
chart phase `α (γ t)` cancels in the difference, and

  `φ t = ψ (γ t) P - ψ (γ t) (P*R) + j`

for a fixed integer `j`.  So `φ` *is* sector data -- but
only as an argument lift at two interior points, whose
integer part is exactly the winding freedom the `Sectors`
axioms do not bound.  Height enters only through the signs
`ρ P > 0`, `ρ (P*R) > 0` that license `ψ`.  The level-set
geometry is exact (`half_integer_iff_inside`): half-integer
phase is segment contact, and a contact can never be the
prediction of a locus triple, since that prediction would
have height zero (`pred_ne_curve_point_of_mem_parentLocus`)
-- contacts are linking data, not parent-locus data.  The
wing algebra (`phaseDiff_wall_eq`) rewrites the wall phase
differences as wing increments minus the gap turn, so the
forced variation is `β - α`, a difference of wing windings
that `NoExtra` -- a statement about which complementary
component the rotated wing arcs lie in -- does not bound.

Quantitative compatibility is false: constant rescaling
`ρ ↦ cρ` (`sectorsScaleConst`) preserves the parent locus,
the calibrated chart, `UnitPair`, `φ`, `Φ`, leg, and pivot,
while scaling every height by `c`
(`unitPair_sectorsScaleConst`,
`height_sectorsScaleConst_lt`).  Hence no bound
`height ≥ ε(Φ, leg)` with `ε` independent of the bundle
can hold; only sign and infimum-zero statements are
scale-invariant, as pass 21 already indicated.

The useful form is therefore conditional on the named
hypothesis `PhaseHeightCompatibility`: a `Φ` crossing of
half a turn from the left wall value on the maximal
component implies a non-collapse end.  With vanishing wing
turn and small left phase difference, the crossing exists
(`exists_phase_crossing_of_gap`, by continuity of `Φ` on the
preconnected component and the pass-27 variation), so
compatibility gives the square
(`square_of_phaseHeightCompatibility`).  But compatibility
is exactly as strong as excluding the protected branch:
under square exclusion it is false
(`not_phaseHeightCompatibility_of_no_square`), since the
crossing exists while a non-collapse end cannot
(pass 28).  Proving compatibility from the `γ`-linkage is
thus the incoherent subcase of route (2) itself, not an
elementary chart lemma.  Route (2), C4, and ROOT remain
open.
-/

noncomputable section
namespace SquarePeg.PhaseHeightChart
open Set Filter Topology Real SidePasting Transport Mirror Nested
  AlignedIncidence
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
  NonCollapseEnd ChartBundle
open scoped unitInterval ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- Continuity of the sector lift along the curve at a fixed
interior point `Z`: `t ↦ ψ (γ t) Z` is continuous whenever
`0 ≤ ρ Z` and the curve avoids `Z`. -/
theorem continuous_psi_curve (_u : UnitPair A k b s d T)
    {Z : ℂ} (hZ : 0 ≤ k.ρ Z) (hne : ∀ t, A.γ t ≠ Z) :
    Continuous fun t => k.ψ (A.γ t) Z := by
  have hcont : Continuous fun t => (A.γ t, Z) :=
    A.cg.prodMk continuous_const
  exact k.cont.comp_continuous hcont
    (fun t => ⟨mem_range_self t, hZ, hne t⟩)

/-- The exact chart-compatibility identity: the `Reading`
phase is the difference of the sector lifts at the two wall
predictions, up to a fixed integer.  Both predictions are
interior (`UnitPair.interior`), so `ψ` applies; the chart
phase `α (γ t)` cancels in the difference, and
`bearing (P - γ t) / bearing (P*R - γ t)` is the bearing of
`(γ t - P) / (γ t - P*R)`, whose argument lift is `φ`.
Height enters only through the signs `ρ P > 0`,
`ρ (P*R) > 0` licensing `ψ`; the integer part of the lift
is the winding freedom the `Sectors` axioms do not bound. -/
theorem phi_eq_psi_sub_add_int (u : UnitPair A k b s d T) :
    ∃ j : ℤ, ∀ t, A.φ t
      = k.ψ (A.γ t) P - k.ψ (A.γ t) (P * A.R) + j := by
  obtain ⟨hP, hPR⟩ := u.interior
  set f : ℝ → ℝ := fun t => A.φ t
    - (k.ψ (A.γ t) P - k.ψ (A.γ t) (P * A.R)) with hf
  have hcont : Continuous f :=
    A.data.cont.sub
      ((continuous_psi_curve u hP.le
        (fun t => (A.data.valid t).1)).sub
        (continuous_psi_curve u hPR.le
          (fun t => (A.data.valid t).2.1)))
  have hint : ∀ t, ∃ n : ℤ, f t = n := by
    intro t
    have hneP : A.γ t ≠ P := (A.data.valid t).1
    have hnePR : A.γ t ≠ P * A.R := (A.data.valid t).2.1
    have hspin : Spin (mob A.R (A.γ t)) (A.φ t) :=
      spin_mob ⟨hneP, hnePR⟩ (A.data.valid t).2.2
    have hmob : mob A.R (A.γ t) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr hneP)
        (sub_ne_zero.mpr hnePR)
    -- `exp (2πi φ t)` is the bearing of the Möbius ratio.
    have hexpφ : Circle.exp (2 * π * A.φ t)
        = bearing (mob A.R (A.γ t)) := by
      apply Circle.ext
      rw [C4Realization.coe_bearing hmob]
      unfold Spin at hspin
      have hnorm : (‖mob A.R (A.γ t)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (norm_ne_zero_iff.mpr hmob)
      rw [Circle.coe_exp] at hspin
      push_cast at hspin
      field_simp
      linear_combination hspin
    -- The sector lifts give the same bearing ratio.
    have hliftP := k.lift (A.γ t) (mem_range_self t) P
      hP.le hneP
    have hliftPR := k.lift (A.γ t) (mem_range_self t)
      (P * A.R) hPR.le hnePR
    have hexpψ : Circle.exp
        (2 * π * (k.ψ (A.γ t) P - k.ψ (A.γ t) (P * A.R)))
        = bearing (mob A.R (A.γ t)) := by
      rw [mul_sub, Circle.exp_sub, hliftP, hliftPR,
        div_div_div_cancel_right,
        show P - A.γ t = -(A.γ t - P) by ring,
        show P * A.R - A.γ t = -(A.γ t - P * A.R) by ring]
      have hneg : ∀ z : ℂ, z ≠ 0 →
          bearing (-z) = Circle.exp π * bearing z := by
        intro z hz
        apply Circle.ext
        rw [Circle.coe_mul, Circle.coe_exp,
          C4Realization.coe_bearing (neg_ne_zero.mpr hz),
          C4Realization.coe_bearing hz, norm_neg,
          Complex.exp_pi_mul_I]
        simp [neg_div]
      rw [hneg _ (sub_ne_zero.mpr hneP),
        hneg _ (sub_ne_zero.mpr hnePR)]
      rw [mul_div_mul_left_eq_div]
      apply Circle.ext
      rw [Circle.coe_div, C4Realization.coe_bearing hmob,
        C4Realization.coe_bearing (sub_ne_zero.mpr hneP),
        C4Realization.coe_bearing (sub_ne_zero.mpr hnePR)]
      unfold mob
      rw [norm_div]
      field_simp
      ring
    have hexp : Circle.exp (2 * π * f t) = 1 := by
      rw [hf]
      simp only []
      rw [mul_sub, Circle.exp_sub, hexpφ, hexpψ,
        div_self']
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hexp
    exact ⟨n, mul_left_cancel₀ two_pi_pos.ne' (by
      rw [hn]; ring)⟩
  obtain ⟨j, hj⟩ := hint 0
  refine ⟨j, fun t => ?_⟩
  have heq : f t = f 0 :=
    int_const_of_preconnected isPreconnected_univ
      hcont.continuousOn (fun x _ => hint x)
      (mem_univ t) (mem_univ 0)
  have hj' : A.φ 0
      - (k.ψ (A.γ 0) P - k.ψ (A.γ 0) (P * A.R)) = j := hj
  have heq' : A.φ t
        - (k.ψ (A.γ t) P - k.ψ (A.γ t) (P * A.R))
      = A.φ 0
        - (k.ψ (A.γ 0) P - k.ψ (A.γ 0) (P * A.R)) := heq
  rw [hj'] at heq'
  linarith [heq']

/-- Phase difference in sector language: `Φ` is the
difference of the `ψ`-differences at the two coordinates.
The integer ambiguity cancels, so this is exact -- and it
shows `Φ` is an argument-lift quantity at the two interior
predictions, with no height content beyond their interiority
signs. -/
theorem phaseDiff_eq_psi (u : UnitPair A k b s d T)
    (t : Triple) :
    phaseDiff A t
      = (k.ψ (A.γ t.2.1) P - k.ψ (A.γ t.2.1) (P * A.R))
        - (k.ψ (A.γ t.1) P - k.ψ (A.γ t.1) (P * A.R)) := by
  obtain ⟨j, hj⟩ := phi_eq_psi_sub_add_int u
  unfold phaseDiff
  rw [hj t.2.1, hj t.1]
  ring

/-- Half-integer phase is exactly segment contact: `φ t`
is a half-integer iff `γ t` lies on the open segment
`P--P*R`.  The forward direction is `inside_of_half`; the
converse is that on the segment `cross P (P*R) (γ t)` is a
negative real, so `1/2` is a spin lift and uniqueness of
lifts gives the integer. -/
theorem half_integer_iff_inside (A : Reading) (t : ℝ) :
    (∃ n : ℤ, A.φ t = 1 / 2 + n)
      ↔ Inside P (P * A.R) (A.γ t) := by
  constructor
  · rintro ⟨n, hn⟩
    exact inside_of_half (A.data.valid t).1
      (A.data.valid t).2.1 (hn ▸ (A.data.valid t).2.2)
  · rintro ⟨τ, hτ, hseg⟩
    have hneP : A.γ t ≠ P := (A.data.valid t).1
    have hnePR : A.γ t ≠ P * A.R := (A.data.valid t).2.1
    have hcross_ne : cross P (P * A.R) (A.γ t) ≠ 0 := by
      unfold cross
      exact mul_ne_zero (sub_ne_zero.mpr hneP)
        ((map_ne_zero _).2 (sub_ne_zero.mpr hnePR))
    have hneg : cross P (P * A.R) (A.γ t)
        = -‖cross P (P * A.R) (A.γ t)‖ := by
      have h1 : A.γ t - P = τ * (P * A.R - P) := by
        rw [hseg]; ring
      have h2 : A.γ t - P * A.R
          = (τ - 1) * (P * A.R - P) := by
        rw [hseg]; ring
      have hcross : cross P (P * A.R) (A.γ t)
          = (τ * (τ - 1) * ‖P * A.R - P‖ ^ 2 : ℝ) := by
        unfold cross
        rw [h1, h2]
        simp only [map_mul, Complex.conj_ofReal]
        rw [mul_mul_mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        simp only [map_sub, Complex.conj_ofReal,
          map_one]
        push_cast
        ring
      have hPR : P * A.R - P ≠ 0 := by
        intro h
        apply hneP
        have : A.γ t = P + τ * 0 := by rw [hseg, h]
        simpa using this
      have hsign : τ * (τ - 1) * ‖P * A.R - P‖ ^ 2 < 0 := by
        have hτ' : τ * (τ - 1) < 0 := by
          have : τ - 1 < 0 := by linarith [hτ.2]
          exact mul_neg_of_pos_of_neg hτ.1 this
        have hnorm : 0 < ‖P * A.R - P‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr hPR)
        exact mul_neg_of_neg_of_pos hτ' hnorm
      rw [hcross]
      have hnorm_eq : ‖((τ * (τ - 1)
          * ‖P * A.R - P‖ ^ 2 : ℝ) : ℂ)‖
          = -(τ * (τ - 1) * ‖P * A.R - P‖ ^ 2) := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg hsign]
      rw [hnorm_eq]
      push_cast
      ring
    have hspin_half : Spin (cross P (P * A.R) (A.γ t))
        (1 / 2 : ℝ) := by
      unfold Spin
      rw [show (2 : ℝ) * π * (1 / 2) = π by ring,
        Circle.coe_exp, Complex.exp_pi_mul_I, hneg]
      simp
    obtain ⟨n, hn⟩ := spin_unique hcross_ne
      (A.data.valid t).2.2 hspin_half
    exact ⟨n, by linarith⟩

/-- A segment contact can never be the prediction of a
parent-locus triple: the prediction has positive height,
while every curve point has height zero.  Contacts are
therefore height-zero candidates (square points if legs are
positive), never points of the locus, and cannot serve as
controlled parent coordinates. -/
theorem pred_ne_curve_point_of_mem_parentLocus
    {t : Triple} (ht : t ∈ parentLocus k) (u : ℝ) :
    A.γ t.1 + A.γ t.2.1 - A.γ t.2.2 ≠ A.γ u := by
  intro h
  have hpos : 0 < k.ρ (A.γ t.1 + A.γ t.2.1 - A.γ t.2.2) :=
    ht.2.2
  rw [h, (k.boundary (A.γ u)).mpr (mem_range_self u)] at hpos
  exact lt_irrefl 0 hpos

/-- Wing algebra for the wall phase differences: with gap
turn `n = φ r - φ c ≠ 0` and wing increments
`α = φ r - φ b`, `β = φ s - φ c`, the left wall phase
difference is `α - n` and the right is `β - n`.  The forced
variation is therefore `β - α`, a difference of wing
windings around the two predictions.  `NoExtra` constrains
which complementary component the rotated wing arcs lie in;
it does not bound either winding. -/
theorem phaseDiff_wall_eq (A : Reading) :
    ∃ n : ℤ, n ≠ 0 ∧
      phaseDiff A (b, A.c, d) = (A.φ A.r - A.φ b) - n ∧
      phaseDiff A (A.r, s, d) = (A.φ s - A.φ A.c) - n := by
  obtain ⟨n, hn0, hn⟩ := A.turn
  refine ⟨n, hn0, ?_, ?_⟩
  · unfold phaseDiff
    simp only []
    linarith
  · unfold phaseDiff
    simp only []
    linarith

/-- Constant rescaling of the signed test: another valid
`Sectors` bundle with the same chart, same `ψ`, and height
scaled by `c > 0`. -/
def sectorsScaleConst (a : Sectors A.γ) {c : ℝ} (hc : 0 < c) :
    Sectors A.γ where
  k := a.k
  ρ := fun z => c * a.ρ z
  ψ := a.ψ
  cr := continuous_const.mul a.cr
  outside := by
    intro Z hZ
    apply a.outside
    by_contra h
    push_neg at h
    have := mul_pos hc h
    linarith
  boundary := fun Z => by
    constructor
    · intro hZ
      exact (a.boundary Z).mp
        ((mul_eq_zero.mp hZ).resolve_left hc.ne')
    · intro hZ
      rw [(a.boundary Z).mpr hZ, mul_zero]
  alpha := a.alpha
  positive := a.positive
  cont := by
    have hset : {u : ℂ × ℂ | u.1 ∈ range A.γ
        ∧ 0 ≤ c * a.ρ u.2 ∧ u.1 ≠ u.2}
        = {u : ℂ × ℂ | u.1 ∈ range A.γ
          ∧ 0 ≤ a.ρ u.2 ∧ u.1 ≠ u.2} := by
      ext u
      simp only [mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, (mul_nonneg_iff_of_pos_left hc).mp h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, mul_nonneg hc.le h2, h3⟩
    rw [hset]
    exact a.cont
  lift := fun X hX Z hZ hne =>
    a.lift X hX Z ((mul_nonneg_iff_of_pos_left hc).mp hZ) hne
  agree := a.agree

/-- Rescaling does not change the parent locus: height sign
is all the locus sees. -/
theorem parentLocus_sectorsScaleConst (a : Sectors A.γ)
    {c : ℝ} (hc : 0 < c) :
    parentLocus (sectorsScaleConst a hc) = parentLocus a := by
  ext t
  unfold parentLocus sectorsScaleConst
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (mul_pos_iff_of_pos_left hc).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, mul_pos hc h3⟩

/-- Rescaling preserves `UnitPair`: the chart is unchanged,
so calibration is unchanged, and the parent family is the
same set by locus invariance. -/
theorem unitPair_sectorsScaleConst (u : UnitPair A k b s d T)
    {c : ℝ} (hc : 0 < c) :
    UnitPair A (sectorsScaleConst k hc) b s d T := by
  refine ⟨⟨u.calibrated.cont, fun t => ?_⟩,
    ⟨u.parents.1, fun t ht => ?_⟩,
    u.left, u.right, u.origin, u.one, u.br, u.cs⟩
  · unfold sectorsScaleConst
    exact u.calibrated.param t
  · obtain ⟨h1, h2, h3⟩ := u.parents.2 t ht
    refine ⟨h1, h2, ?_⟩
    unfold sectorsScaleConst
    exact mul_pos hc h3

/-- No bundle-independent quantitative height bound from
phase/leg data: in a genuine `UnitPair` package, rescaling
makes the height at the left wall parent -- leg `1`, fixed
`Φ` -- smaller than any prescribed `ε > 0`, with the same
curve, phase, locus, and maximal component.  Only sign and
infimum-zero conclusions are scale-invariant. -/
theorem height_sectorsScaleConst_lt (u : UnitPair A k b s d T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k' : Sectors A.γ, UnitPair A k' b s d T ∧
      parentLocus k' = parentLocus k ∧
      WallSlice.height k' (b, A.c, d) < ε := by
  obtain ⟨hP, -⟩ := u.interior
  set c := ε / (2 * k.ρ P) with hcdef
  have hc : 0 < c := by
    rw [hcdef]
    positivity
  refine ⟨sectorsScaleConst k hc,
    unitPair_sectorsScaleConst u hc,
    parentLocus_sectorsScaleConst k hc, ?_⟩
  unfold WallSlice.height sectorsScaleConst
  simp only []
  rw [show A.γ b + A.γ A.c - A.γ d = P by
    rw [u.origin, u.one, A.data.atC]; simp [P]]
  rw [hcdef, div_mul_eq_mul_div]
  have h2 : ε * k.ρ P / (2 * k.ρ P) = ε / 2 := by
    field_simp
    ring
  rw [h2]
  linarith

/-- The phase difference is continuous on triples, hence on
the maximal component. -/
theorem continuous_phaseDiff (A : Reading) :
    Continuous (fun t : Triple => phaseDiff A t) := by
  unfold phaseDiff
  exact (A.data.cont.comp
    (continuous_fst.comp continuous_snd)).sub
    (A.data.cont.comp continuous_fst)

/-- The forced phase crossing: under vanishing wing turn and
small left phase difference, `Φ` attains a value at distance
exactly `1/2` from its left wall value somewhere on the
maximal component.  This is the intermediate-value form of
the pass-27 variation, which is attained at the right wall
parent; the crossing triple itself has positive height, as
every locus triple does, and no leg floor is supplied. -/
theorem exists_phase_crossing_of_gap
    (u : UnitPair A k b s d T)
    (hm : A.φ s - A.φ b = 0)
    (hL : |phaseDiff A (b, A.c, d)| ≤ 1 / 4) :
    ∃ t ∈ maximalComponent A k b d,
      |phaseDiff A t - phaseDiff A (b, A.c, d)| = 1 / 2 := by
  obtain ⟨t₀, ht₀, hvar⟩ := phaseDiff_variation_of_gap u hm hL
  have hpre : IsPreconnected (maximalComponent A k b d) :=
    isPreconnected_connectedComponentIn
  have hleft : (b, A.c, d) ∈ maximalComponent A k b d :=
    (maximalComponent_unitPair u).left
  have hcont : ContinuousOn (phaseDiff A)
      (maximalComponent A k b d) :=
    (continuous_phaseDiff A).continuousOn
  rcases le_or_lt (phaseDiff A (b, A.c, d)) (phaseDiff A t₀)
    with hle | hlt
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hvar
    have hmem : phaseDiff A (b, A.c, d) + 1 / 2
        ∈ Icc (phaseDiff A (b, A.c, d)) (phaseDiff A t₀) := by
      constructor <;> linarith
    obtain ⟨t, ht, hteq⟩ :=
      hpre.intermediate_value hleft ht₀ hcont hmem
    refine ⟨t, ht, ?_⟩
    rw [hteq]
    simp
  · rw [abs_of_neg (sub_neg.mpr hlt)] at hvar
    have hmem : phaseDiff A (b, A.c, d) - 1 / 2
        ∈ Icc (phaseDiff A t₀) (phaseDiff A (b, A.c, d)) := by
      constructor <;> linarith
    obtain ⟨t, ht, hteq⟩ :=
      hpre.intermediate_value ht₀ hleft hcont hmem
    refine ⟨t, ht, ?_⟩
    rw [hteq]
    have : phaseDiff A (b, A.c, d) - 1 / 2
        - phaseDiff A (b, A.c, d) = -(1 / 2) := by ring
    rw [this, abs_neg]
    norm_num

/-- The named compatibility hypothesis: a half-turn phase
crossing on the maximal component implies a non-collapse
end (height infimum zero at positive leg floor).  This is
the scale-invariant form any phase/height lemma must take;
it is not supplied by segment contacts, `NoExtra`, or
prediction interiority as formalized. -/
def PhaseHeightCompatibility (A : Reading)
    (k : Sectors A.γ) (b d : ℝ) : Prop :=
  (∃ t ∈ maximalComponent A k b d,
    |phaseDiff A t - phaseDiff A (b, A.c, d)| = 1 / 2)
    → HasNonCollapseEnd A k b d

/-- Conditional close: compatibility plus the forced
crossing gives a square, via the non-collapse end. -/
theorem square_of_phaseHeightCompatibility
    (u : UnitPair A k b s d T)
    (hm : A.φ s - A.φ b = 0)
    (hL : |phaseDiff A (b, A.c, d)| ≤ 1 / 4)
    (hcompat : PhaseHeightCompatibility A k b d) :
    Exchange.HasCenteredSquare (range A.γ) :=
  square_of_noncollapse_end u
    (hcompat (exists_phase_crossing_of_gap u hm hL))

/-- Sharpness: compatibility is exactly as strong as
excluding the protected branch.  Under square exclusion,
with the same wing-turn and smallness hypotheses, the
crossing exists but a non-collapse end cannot, so
compatibility is false.  Any proof of compatibility from
the `γ`-linkage therefore proves the square directly; it
is the incoherent subcase of route (2), not an elementary
chart lemma. -/
theorem not_phaseHeightCompatibility_of_no_square
    (u : UnitPair A k b s d T)
    (hm : A.φ s - A.φ b = 0)
    (hL : |phaseDiff A (b, A.c, d)| ≤ 1 / 4)
    (hnosq : ¬ Exchange.HasCenteredSquare (range A.γ)) :
    ¬ PhaseHeightCompatibility A k b d :=
  fun hcompat => hnosq
    (square_of_phaseHeightCompatibility u hm hL hcompat)

end SquarePeg.PhaseHeightChart
end
