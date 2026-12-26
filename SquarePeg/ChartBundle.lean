import SquarePeg.SignCoherence
import SquarePeg.MirrorChange
import SquarePeg.C4Realization
import Mathlib.Tactic.Group

/-!
# Chart bundle for the polygon: reduction to lift data

Twenty-fifth pass (December 24).  Pass 23 realized a
sign-incoherent maximal component under `NoExtra` at the
polygon-plus-interiority level, modulo the
`Reading`/`Sectors`/`Calibrated` chart bundle, which is not
constructed in the repo for any polygon.  This pass attacks
that bundle.

Pass criteria, stated in advance.  Close: the bundle is
constructed in Lean for the explicit polygon, promoting the
realization to a full `UnitPair + NoExtra` sign-incoherent
counterexample to coherence.  Kill: some bundle field is
unsatisfiable for the polygon, or needs regularity the
polygon lacks.  Conditional: the bundle is constructed
modulo named lemmas with exact statements, or a maximal
subset is constructed and the remaining input is named
exactly.

Verdict: kill for this polygon, conditional in general.
The `Reading.gap` field is *false* for the pass-23 polygon:
exact rational minimization over its 30 segments gives
`min Re (cross P (P * R) z) = 67 / 349281 > 0` on the
curve (attained at vertex `B6`; script
`research/2026-12-24-chart-bundle.py`), and
`no_reading_of_re_pos` below proves that positive real part
of the cross product on the whole curve forces
`φ r = φ c` for any traversal, contradicting `Reading.gap`.
Geometrically the curve never crosses the segment
`P`--`P * R`, so neither arc separates `P` from `P * R`; a
repaired design must cross that segment on the `r`--`c`
arc.  The remaining bundle is reduced to named
topological lift data (`ChartData`): an exterior set, a
signed test `ρ`, a phase `α` calibrated on the curve, and
continuous argument lifts `χ` (exterior) and `ψ` (interior)
with one-point normalizations.  Three `Sectors` fields are
*derived*, not assumed: injectivity of `α` on the curve
(`ChartData.alpha_injOn`), the gap positivity
(`ChartData.positive`, in fact the exact formula
`gap (γ u) (γ v) = v - u` on the strip,
`ChartData.gap_eq`), and the agreement `ψ = χ` on curve
pairs (`ChartData.agree`).  The mechanism in both cases is
that the defect is a continuous integer-valued function on
the connected strip `{u < v < u + 1}`, hence constant, and
the one-point normalization pins the constant.  `Reading`
is constructed from curve data plus two winding conditions
on the cross product (`reading_of_data`), using the repo's
path-lift machinery; the phase `φ` is a genuine lift, not
an assumption.  The assembly (`polygon_promotion`) then
promotes the pass-23 polygon data to
`UnitPair + NoExtra + ¬ HalfSubfamily + ¬ SignCoherent`,
conditional exactly on: the polygon curve data (marks,
period injectivity, avoidance, winding; verified
computationally in pass 23, except the `hgap` winding
condition, which the obstruction above shows is false for
this polygon, so the promotion is vacuous for it and
applies to a repaired design), the lift data `ChartData`
(Jordan/Schoenflies-level input, not in Mathlib and not
constructed here for the polygon), and the parent-family
enumeration data (`Parents`, wall membership, `NoExtra`
clearance, no half-subfamily; verified computationally in
pass 23).  Non-vacuity: `ChartData` is inhabited for the
unit circle (`chartData_unitCircle`), extracted from the
pass-8 bundle, so the reduction is not vacuous.  Route
(2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.ChartBundle
open Set Real SidePasting Transport Mirror Encounter AlignedIncidence
open scoped unitInterval

/-- A continuous integer-valued function on a preconnected
set is constant. -/
theorem int_const_of_preconnected {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsPreconnected s) {f : X → ℝ}
    (hf : ContinuousOn f s) (hint : ∀ p ∈ s, ∃ n : ℤ, f p = n)
    {p q : X} (hp : p ∈ s) (hq : q ∈ s) : f p = f q := by
  have key : ∀ p q : X, p ∈ s → q ∈ s → f p < f q → False := by
    intro p q hp hq hlt
    obtain ⟨m, hm⟩ := hint p hp
    obtain ⟨n, hn⟩ := hint q hq
    have hmn : (m : ℝ) + 1 ≤ n := by
      have hlt' : m < n := by exact_mod_cast hm ▸ hn ▸ hlt
      exact_mod_cast Int.add_one_le_of_lt hlt'
    obtain ⟨x, hx, hfx⟩ := hs.intermediate_value hp hq hf
      (show f p + 1 / 2 ∈ Icc (f p) (f q) from
        ⟨by linarith, by rw [hm, hn]; linarith⟩)
    obtain ⟨k, hk⟩ := hint x hx
    rw [hfx, hm] at hk
    have h2 : (2 * k : ℤ) = 2 * m + 1 := by
      exact_mod_cast (by linarith : (2 * k : ℝ) = 2 * m + 1)
    omega
  rcases lt_trichotomy (f p) (f q) with h | h | h
  · exact absurd (key p q hp hq h) (not_false)
  · exact h
  · exact absurd (key q p hq hp h) (not_false)

/-- The strip of ordered parameter pairs within one period
is convex, hence preconnected. -/
theorem isPreconnected_strip :
    IsPreconnected {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  constructor <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; rw [hab]; simpa using hy1
    · nlinarith [mul_lt_mul_of_pos_left hx1 ha',
        mul_le_mul_of_nonneg_left hy1.le hb]
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; rw [hab]; simpa using hy2
    · nlinarith [mul_lt_mul_of_pos_left hx2 ha',
        mul_le_mul_of_nonneg_left hy2.le hb]

/-- The named topological lift data from which the full
`Sectors` + `Calibrated` bundle is derived.  The fields are
exactly the Jordan/Schoenflies-level input: an exterior set
containing the curve, a signed test vanishing exactly on
the curve and nonpositive only in the exterior, a phase
calibrated on the curve, and continuous argument lifts on
the exterior and interior sides, each pinned by a one-point
normalization.  Injectivity of the phase, gap positivity,
and agreement of the two lifts on the curve are derived
below, not assumed. -/
structure ChartData (γ : ℝ → ℂ) where
  cont : Continuous γ
  periodic : Function.Periodic γ 1
  inj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v
  ext : Set ℂ
  ext_range : range γ ⊆ ext
  α : ℂ → Circle
  param : ∀ t, α (γ t) = Circle.exp (2 * π * t)
  χ : ℂ → ℂ → ℝ
  χcont : ContinuousOn (Function.uncurry χ)
    {u | u.1 ∈ ext ∧ u.2 ∈ range γ ∧ u.1 ≠ u.2}
  χlift : ∀ X ∈ ext, ∀ s, X ≠ γ s →
    Circle.exp (2 * π * χ X (γ s)) = bearing (γ s - X) / α X
  gap_norm : ∃ u v, u < v ∧ v < u + 1 ∧
    χ (γ u) (γ v) - χ (γ v) (γ u) + 1 / 2 ∈ Ioo 0 1
  ρ : ℂ → ℝ
  ρcont : Continuous ρ
  ρoutside : ∀ Z, ρ Z ≤ 0 → Z ∈ ext
  ρboundary : ∀ Z, ρ Z = 0 ↔ Z ∈ range γ
  ψ : ℂ → ℂ → ℝ
  ψcont : ContinuousOn (Function.uncurry ψ)
    {u | u.1 ∈ range γ ∧ 0 ≤ ρ u.2 ∧ u.1 ≠ u.2}
  ψlift : ∀ X ∈ range γ, ∀ Z, 0 ≤ ρ Z → X ≠ Z →
    Circle.exp (2 * π * ψ X Z) = bearing (Z - X) / α X
  agree_norm : ∃ u v, u < v ∧ v < u + 1 ∧
    ψ (γ u) (γ v) = χ (γ u) (γ v)

namespace ChartData
variable {γ : ℝ → ℂ} (D : ChartData γ)

/-- Integer-period invariance of the curve. -/
theorem periodic_int (D : ChartData γ) (x : ℝ) (j : ℤ) : γ (x + j) = γ x := by
  have h := Function.Periodic.sub_zsmul_eq D.periodic (x := x + j) j
  simpa using h.symm

/-- Every curve point distinct from `γ u` has a parameter
in the open strip above `u`. -/
theorem exists_strip_param (D : ChartData γ) {u v : ℝ} (h : γ u ≠ γ v) :
    ∃ w, u < w ∧ w < u + 1 ∧ γ w = γ v := by
  refine ⟨u + Int.fract (v - u), by
    have := Int.fract_nonneg (v - u)
    have hpos : 0 < Int.fract (v - u) := by
      rcases eq_or_lt_of_le this with h0 | hpos
      · exfalso
        apply h
        have hv : v = u + ⌊v - u⌋ := by
          have := Int.fract_add_floor (v - u)
          rw [← h0] at this
          linarith
        rw [hv]
        exact (D.periodic_int u ⌊v - u⌋).symm
      · exact hpos
    linarith, by
    have := Int.fract_lt_one (v - u)
    linarith, ?_⟩
  have hw : u + Int.fract (v - u) = v - ⌊v - u⌋ := by
    have := Int.fract_add_floor (v - u)
    linarith
  rw [hw, show v - (⌊v - u⌋ : ℝ) = v + (-⌊v - u⌋ : ℤ) by push_cast; ring]
  exact D.periodic_int v (-⌊v - u⌋)

/-- Phase injectivity on the curve is derived from
calibration and period injectivity. -/
theorem alpha_injOn : InjOn D.α (range γ) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ h
  rw [D.param, D.param] at h
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.mp h
  have huv : u - v = j := by
    apply mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0)
    linarith
  have : γ u = γ (v + j) := by
    rw [show v + (j : ℝ) = u by linarith]
  rw [this]
  exact D.periodic_int v j

private theorem bearing_neg {z : ℂ} (hz : z ≠ 0) :
    (bearing (-z) : ℂ) = -(bearing z : ℂ) := by
  have rad (u : ℂ) : (‖u‖ : ℂ) * (bearing u : ℂ) = u :=
    Complex.norm_mul_exp_arg_mul_I _
  apply mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  rw [mul_neg, rad]
  simpa only [norm_neg] using rad (-z)

/-- The gap defect on the strip is integer-valued: the
exponential of the gap is the phase ratio, which
calibration identifies with the parameter difference. -/
theorem gap_defect_int {u v : ℝ} (h1 : u < v) (h2 : v < u + 1) :
    ∃ n : ℤ, D.χ (γ u) (γ v) - D.χ (γ v) (γ u) + 1 / 2 - (v - u) = n := by
  have hne : γ u ≠ γ v := D.inj u v h1 h2
  have e1 := D.χlift (γ u) (D.ext_range ⟨u, rfl⟩) v hne
  have e2 := D.χlift (γ v) (D.ext_range ⟨v, rfl⟩) u hne.symm
  have hflip : bearing (γ u - γ v) = Circle.exp π * bearing (γ v - γ u) := by
    apply Circle.ext
    rw [← neg_sub (γ v) (γ u), bearing_neg (sub_ne_zero.mpr hne.symm),
      Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
  have hexp : Circle.exp
      (2 * π * (D.χ (γ u) (γ v) - D.χ (γ v) (γ u) + 1 / 2 - (v - u))) = 1 := by
    rw [show (2 : ℝ) * π * (D.χ (γ u) (γ v) - D.χ (γ v) (γ u) + 1 / 2 - (v - u))
        = 2 * π * D.χ (γ u) (γ v) - 2 * π * D.χ (γ v) (γ u) + π
          - 2 * π * (v - u) by ring,
      Circle.exp_sub, Circle.exp_add, Circle.exp_sub, e1, e2, hflip,
      D.param, D.param,
      show (2 : ℝ) * π * (v - u) = 2 * π * v - 2 * π * u by ring,
      Circle.exp_sub]
    field_simp
    rw [div_eq_iff_eq_mul, one_mul]
    ac_rfl
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hexp
  refine ⟨n, ?_⟩
  apply mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0)
  rw [hn]
  ring

/-- Exact gap formula on the strip, derived from the lift,
calibration, continuity, and the one-point normalization:
the defect is a continuous integer on a connected strip,
hence constant, and the normalization pins it to zero. -/
theorem gap_eq {u v : ℝ} (h1 : u < v) (h2 : v < u + 1) :
    D.χ (γ u) (γ v) - D.χ (γ v) (γ u) + 1 / 2 = v - u := by
  obtain ⟨u₀, v₀, h1₀, h2₀, hnorm⟩ := D.gap_norm
  set F : ℝ × ℝ → ℝ := fun p =>
    D.χ (γ p.1) (γ p.2) - D.χ (γ p.2) (γ p.1) + 1 / 2 - (p.2 - p.1) with hF
  have hcont : ContinuousOn F {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} := by
    have hχ : ContinuousOn (fun p : ℝ × ℝ => D.χ (γ p.1) (γ p.2))
        {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} := by
      show ContinuousOn (Function.uncurry D.χ ∘
        fun p : ℝ × ℝ => (γ p.1, γ p.2)) _
      refine D.χcont.comp ?_ ?_
      · exact ((D.cont.comp continuous_fst).prodMk
          (D.cont.comp continuous_snd)).continuousOn
      · rintro ⟨a, b⟩ ⟨hab, hb⟩
        exact ⟨D.ext_range ⟨a, rfl⟩, ⟨b, rfl⟩, D.inj a b hab hb⟩
    have hχ' : ContinuousOn (fun p : ℝ × ℝ => D.χ (γ p.2) (γ p.1))
        {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} := by
      show ContinuousOn (Function.uncurry D.χ ∘
        fun p : ℝ × ℝ => (γ p.2, γ p.1)) _
      refine D.χcont.comp ?_ ?_
      · exact ((D.cont.comp continuous_snd).prodMk
          (D.cont.comp continuous_fst)).continuousOn
      · rintro ⟨a, b⟩ ⟨hab, hb⟩
        exact ⟨D.ext_range ⟨b, rfl⟩, ⟨a, rfl⟩, (D.inj a b hab hb).symm⟩
    exact ((hχ.sub hχ').add continuousOn_const).sub
      (continuousOn_snd.sub continuousOn_fst)
  have hint : ∀ p ∈ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1},
      ∃ n : ℤ, F p = n := by
    rintro ⟨a, b⟩ ⟨hab, hb⟩
    exact D.gap_defect_int hab hb
  have heq := int_const_of_preconnected isPreconnected_strip hcont hint
    (p := (u, v)) (q := (u₀, v₀)) ⟨h1, h2⟩ ⟨h1₀, h2₀⟩
  obtain ⟨n, hn⟩ := D.gap_defect_int h1₀ h2₀
  have hn0 : (n : ℝ) = 0 := by
    have h1' := hnorm.1
    have h2' := hnorm.2
    have hlt : (-1 : ℝ) < n := by linarith
    have hgt : (n : ℝ) < 1 := by linarith
    have : n = 0 := by
      have a : (-1 : ℤ) < n := by exact_mod_cast hlt
      have b : n < 1 := by exact_mod_cast hgt
      omega
    rw [this]; norm_num
  have : F (u, v) = 0 := by
    rw [heq]
    show D.χ (γ u₀) (γ v₀) - D.χ (γ v₀) (γ u₀) + 1 / 2 - (v₀ - u₀) = 0
    rw [hn, hn0]
  show D.χ (γ u) (γ v) - D.χ (γ v) (γ u) + 1 / 2 = v - u
  have := this
  simp only [hF] at this
  linarith

/-- Gap positivity for arbitrary distinct curve points,
derived. -/
theorem positive {X Y : ℂ} (hX : X ∈ range γ) (hY : Y ∈ range γ)
    (hne : X ≠ Y) :
    D.χ X Y - D.χ Y X + 1 / 2 ∈ Ioo 0 1 := by
  obtain ⟨u, rfl⟩ := hX
  obtain ⟨v, rfl⟩ := hY
  obtain ⟨w, h1, h2, hw⟩ := D.exists_strip_param hne
  rw [← hw, D.gap_eq h1 h2]
  constructor <;> linarith

/-- Agreement of the interior and exterior lifts on curve
pairs, derived by the same integer-defect mechanism. -/
theorem agree {X Y : ℂ} (hX : X ∈ range γ) (hY : Y ∈ range γ)
    (hne : X ≠ Y) : D.ψ X Y = D.χ X Y := by
  obtain ⟨u, rfl⟩ := hX
  obtain ⟨v, rfl⟩ := hY
  obtain ⟨w, h1, h2, hw⟩ := D.exists_strip_param hne
  rw [← hw]
  obtain ⟨u₀, v₀, h1₀, h2₀, hnorm⟩ := D.agree_norm
  set F : ℝ × ℝ → ℝ := fun p => D.ψ (γ p.1) (γ p.2) - D.χ (γ p.1) (γ p.2)
    with hF
  have hρ0 : ∀ t, D.ρ (γ t) = 0 := fun t => (D.ρboundary _).mpr ⟨t, rfl⟩
  have hcont : ContinuousOn F {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} := by
    have hψ : ContinuousOn (fun p : ℝ × ℝ => D.ψ (γ p.1) (γ p.2))
        {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} := by
      show ContinuousOn (Function.uncurry D.ψ ∘
        fun p : ℝ × ℝ => (γ p.1, γ p.2)) _
      refine D.ψcont.comp ?_ ?_
      · exact ((D.cont.comp continuous_fst).prodMk
          (D.cont.comp continuous_snd)).continuousOn
      · rintro ⟨a, b⟩ ⟨hab, hb⟩
        exact ⟨⟨a, rfl⟩, by rw [hρ0], D.inj a b hab hb⟩
    have hχ : ContinuousOn (fun p : ℝ × ℝ => D.χ (γ p.1) (γ p.2))
        {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} := by
      show ContinuousOn (Function.uncurry D.χ ∘
        fun p : ℝ × ℝ => (γ p.1, γ p.2)) _
      refine D.χcont.comp ?_ ?_
      · exact ((D.cont.comp continuous_fst).prodMk
          (D.cont.comp continuous_snd)).continuousOn
      · rintro ⟨a, b⟩ ⟨hab, hb⟩
        exact ⟨D.ext_range ⟨a, rfl⟩, ⟨b, rfl⟩, D.inj a b hab hb⟩
    exact hψ.sub hχ
  have hint : ∀ p ∈ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1},
      ∃ n : ℤ, F p = n := by
    rintro ⟨a, b⟩ ⟨hab, hb⟩
    have hne' : γ a ≠ γ b := D.inj a b hab hb
    have e1 := D.ψlift (γ a) ⟨a, rfl⟩ (γ b) (by rw [hρ0]) hne'
    have e2 := D.χlift (γ a) (D.ext_range ⟨a, rfl⟩) b hne'
    have hexp : Circle.exp (2 * π * F (a, b)) = 1 := by
      show Circle.exp (2 * π * (D.ψ (γ a) (γ b) - D.χ (γ a) (γ b))) = 1
      rw [mul_sub, Circle.exp_sub, e1, e2, div_self']
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hexp
    refine ⟨n, ?_⟩
    apply mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0)
    rw [hn]; ring
  have heq := int_const_of_preconnected isPreconnected_strip hcont hint
    (p := (u, w)) (q := (u₀, v₀)) ⟨h1, h2⟩ ⟨h1₀, h2₀⟩
  have h0 : F (u₀, v₀) = 0 := by
    show D.ψ (γ u₀) (γ v₀) - D.χ (γ u₀) (γ v₀) = 0
    rw [hnorm, sub_self]
  have : F (u, w) = 0 := by rw [heq, h0]
  simp only [hF] at this
  linarith

/-- The exterior chart assembled from lift data. -/
def chart : Hull.Chart γ where
  ext := D.ext
  boundary := fun s => D.ext_range ⟨s, rfl⟩
  α := D.α
  χ := D.χ
  cont := D.χcont
  lift := D.χlift

/-- The full `Sectors` bundle assembled from lift data,
with injectivity, positivity, and agreement derived. -/
def sectors : Sectors γ where
  k := D.chart
  ρ := D.ρ
  ψ := D.ψ
  cr := D.ρcont
  outside := D.ρoutside
  boundary := D.ρboundary
  alpha := D.alpha_injOn
  positive := fun _ hX _ hY hne => D.positive hX hY hne
  cont := D.ψcont
  lift := D.ψlift
  agree := fun _ hX _ hY hne => D.agree hX hY hne

/-- Calibration is part of the lift data. -/
theorem calibrated : Calibrated D.sectors where
  cont := D.cont
  param := D.param

end ChartData

/-- Non-vacuity: lift data exists for the unit circle,
extracted from the pass-8 bundle.  The reduction above is
therefore not vacuous; what is missing for the polygon is
the Jordan/Schoenflies input itself, not the assembly. -/
theorem chartData_unitCircle : Nonempty (ChartData C4Realization.γc) := by
  refine ⟨{
    cont := C4Realization.unitCircleCalibrated.cont
    periodic := C4Realization.unitCircleCalibrated.periodic
    inj := fun u v h1 h2 =>
      C4Realization.unitCircleCalibrated.ne (by linarith) (by linarith)
    ext := C4Realization.unitCircleSectors.k.ext
    ext_range := fun X hX => C4Realization.unitCircleSectors.on_curve hX
    α := C4Realization.unitCircleSectors.k.α
    param := C4Realization.unitCircleCalibrated.param
    χ := C4Realization.unitCircleSectors.k.χ
    χcont := C4Realization.unitCircleSectors.k.cont
    χlift := C4Realization.unitCircleSectors.k.lift
    gap_norm := ⟨0, 1 / 2, by norm_num, by norm_num, ?_⟩
    ρ := C4Realization.unitCircleSectors.ρ
    ρcont := C4Realization.unitCircleSectors.cr
    ρoutside := C4Realization.unitCircleSectors.outside
    ρboundary := C4Realization.unitCircleSectors.boundary
    ψ := C4Realization.unitCircleSectors.ψ
    ψcont := C4Realization.unitCircleSectors.cont
    ψlift := C4Realization.unitCircleSectors.lift
    agree_norm := ⟨0, 1 / 2, by norm_num, by norm_num,
      C4Realization.unitCircleSectors.agree _ ⟨0, rfl⟩ _ ⟨1 / 2, rfl⟩
        (C4Realization.unitCircleCalibrated.ne (by norm_num) (by norm_num))⟩
  }⟩
  have h := C4Realization.unitCircleSectors.positive _
    ⟨0, rfl⟩ _ ⟨1 / 2, rfl⟩
    (C4Realization.unitCircleCalibrated.ne (by norm_num) (by norm_num))
  exact h

/-- `Reading` constructed from curve data.  The phase `φ`
is a genuine argument lift of the cross product along the
curve, produced by the repo's path-lift machinery; the two
winding hypotheses are exactly periodicity of the lift
over one period and separation of the readings at `r` and
`c`. -/
theorem reading_of_data {γ : ℝ → ℂ} {r c : ℝ} {R : ℂ}
    (hcont : Continuous γ) (hper : Function.Periodic γ 1)
    (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
    (hatR : γ r = R) (hatC : γ c = Complex.I)
    (hrc : r < c) (hshort : c < r + 1)
    (hunit : ‖R‖ = 1) (hne : R ≠ 1)
    (havoid : ∀ t, γ t ≠ P ∧ γ t ≠ P * R)
    (hwind : Mirror.change
      (fun s : I => cross P (P * R) (γ (r + s))) = 0)
    (hgap : Mirror.change
      (fun s : I => cross P (P * R) (γ (r + s * (c - r)))) ≠ 0) :
    ∃ A : Reading, A.γ = γ ∧ A.r = r ∧ A.c = c ∧ A.R = R := by
  have hcross_ne : ∀ t, cross P (P * R) (γ t) ≠ 0 := by
    intro t
    unfold cross
    refine mul_ne_zero (sub_ne_zero.mpr (havoid t).1) ?_
    exact star_ne_zero.mpr (sub_ne_zero.mpr (havoid t).2)
  have hcross_cont : Continuous fun t => cross P (P * R) (γ t) := by
    unfold cross
    exact (hcont.sub continuous_const).mul
      ((Complex.continuous_conj).comp (hcont.sub continuous_const))
  -- The lifted phase, as a function of the endpoint.
  set g : ℝ × I → Circle := fun q =>
    bearing (cross P (P * R) (γ (r + q.2 * (q.1 - r)))) /
      bearing (cross P (P * R) (γ r)) with hg
  have hg_cont : Continuous g := by
    apply Continuous.div'
    · apply continuous_bearing _ (fun q => hcross_ne _)
      exact hcross_cont.comp (continuous_const.add
        ((continuous_subtype_val.comp continuous_snd).mul
          (continuous_fst.sub continuous_const)))
    · exact continuous_const
  obtain ⟨l, hl_cont, hl_exp, hl_zero, hl_final⟩ :=
    Exchange.path_family_lift g hg_cont (fun t => by simp [g])
  set φ : ℝ → ℝ := fun t =>
    (l t 1 + Complex.arg (cross P (P * R) (γ r))) / (2 * π) with hφ
  have hφ_cont : Continuous φ :=
    (hl_final.add continuous_const).div_const _
  have hspin : ∀ t, Spin (cross P (P * R) (γ t)) (φ t) := by
    intro t
    apply Spin.of_bearing
    have h2π : (2 : ℝ) * π ≠ 0 := by positivity
    show Circle.exp (2 * π * φ t) = bearing (cross P (P * R) (γ t))
    rw [hφ]
    simp only [mul_div_cancel₀ _ h2π, Circle.exp_add, hl_exp t 1]
    show (bearing (cross P (P * R) (γ (r + (1 : I) * (t - r)))) /
        bearing (cross P (P * R) (γ r))) *
      Circle.exp (Complex.arg (cross P (P * R) (γ r))) = _
    rw [show r + (1 : I) * (t - r) = t by simp]
    exact div_mul_cancel _ _
  -- Endpoint readings are the `change` of the corresponding paths.
  have hread : ∀ t, l t 1 = Mirror.change
      (fun s : I => cross P (P * R) (γ (r + s * (t - r)))) := by
    intro t
    have hReads : Mirror.Reads
        (fun s : I => cross P (P * R) (γ (r + s * (t - r))))
        (fun s => l t s + Complex.arg (cross P (P * R) (γ r))) := by
      refine ⟨(hl_cont t).add continuous_const, fun s => ?_⟩
      rw [Circle.exp_add, hl_exp t s]
      show (bearing (cross P (P * R) (γ (r + s * (t - r)))) /
          bearing (cross P (P * R) (γ r))) *
        Circle.exp (Complex.arg (cross P (P * R) (γ r))) = _
      exact div_mul_cancel _ _
    rw [hReads.eval, hl_zero]
    simp
  have hl_r : l r 1 = 0 := by
    have hexp1 : ∀ s : I, Circle.exp (l r s) = 1 := by
      intro s
      rw [hl_exp r s]
      show bearing (cross P (P * R) (γ (r + s * (r - r)))) /
          bearing (cross P (P * R) (γ r)) = 1
      simp
    have hint : ∀ s ∈ (univ : Set I), ∃ n : ℤ, l r s / (2 * π) = n := by
      intro s _
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp (hexp1 s)
      refine ⟨n, ?_⟩
      apply mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0)
      rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0), hn]
      ring
    have heq := int_const_of_preconnected isPreconnected_univ
      ((hl_cont r).div_const _).continuousOn hint
      (p := (1 : I)) (q := (0 : I)) (mem_univ _) (mem_univ _)
    rw [hl_zero] at heq
    simp only [zero_div] at heq
    exact (div_eq_zero_iff.mp heq).resolve_right
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hφ_per : φ (r + 1) = φ r := by
    have h1 : l (r + 1) 1 = 0 := by
      rw [hread (r + 1)]
      have : (fun s : I => cross P (P * R) (γ (r + s * (r + 1 - r))))
          = (fun s : I => cross P (P * R) (γ (r + s))) := by
        funext s
        congr 2
        ring
      rw [this, hwind]
    simp [hφ, h1, hl_r]
  have hφ_gap : φ r ≠ φ c := by
    intro h
    apply hgap
    have h1 : l c 1 = l r 1 := by
      have := congrArg (fun x => x * (2 * π)) h
      simp only [hφ] at this
      rw [div_mul_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0),
        div_mul_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0)] at this
      linarith
    rw [← hread c, h1, hl_r]
  refine ⟨{
    γ := γ
    r := r
    c := c
    R := R
    φ := φ
    data := {
      atR := hatR
      atC := hatC
      rc := hrc
      short := hshort
      cont := hφ_cont
      per := hφ_per
      valid := fun t => ⟨(havoid t).1, (havoid t).2, hspin t⟩
    }
    cg := hcont
    wrap := by
      have := hper r
      simpa using this
    inj := hinj
    unit := hunit
    ne := hne
    gap := hφ_gap
  }, rfl, rfl, rfl, rfl⟩


/-- The cross product takes the same value at the two marks
`R` and `i` when `‖R‖ = 1`. -/
theorem cross_R_eq_cross_I {R : ℂ} (hunit : ‖R‖ = 1) :
    cross P (P * R) R = cross P (P * R) Complex.I := by
  have hnorm : R.re ^ 2 + R.im ^ 2 = 1 := by
    have h2 : Complex.normSq R = 1 := by
      rw [Complex.normSq_eq_norm_sq, hunit]; norm_num
    rw [Complex.normSq_apply] at h2
    simpa [sq] using h2
  apply Complex.ext <;> simp [cross, P, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im] <;>
    nlinarith [hnorm]

/-- Obstruction: if the cross product has positive real
part on the whole curve, no `Reading` exists for that
curve.  The phase `φ` then differs from
`arg (cross P (P * R) (γ t)) / (2 * π)` by a continuous
integer, hence a constant; the cross product agrees at the
marks `R` and `i`, so `φ r = φ c`, contradicting
`Reading.gap`.  For the pass-23 polygon the hypothesis
holds with margin `67 / 349281` (exact segmentwise
minimization, `research/2026-12-24-chart-bundle.py`), so
the chart bundle is inconsistent with that polygon
specifically at `Reading.gap`: the curve never crosses the
segment `P`--`P * R`, and a repaired design must cross it
on the `r`--`c` arc so that the phase change there is a
nonzero integer. -/
theorem no_reading_of_re_pos (A : Reading)
    (hre : ∀ t, 0 < (cross P (P * A.R) (A.γ t)).re) : False := by
  have hcross_ne : ∀ t, cross P (P * A.R) (A.γ t) ≠ 0 := by
    intro t h
    have := hre t
    rw [h] at this
    simp at this
  have hcross_cont : Continuous fun t => cross P (P * A.R) (A.γ t) := by
    unfold cross
    exact (A.cg.sub continuous_const).mul
      (Complex.continuous_conj.comp (A.cg.sub continuous_const))
  set g : ℝ → ℝ := fun t =>
    A.φ t - Complex.arg (cross P (P * A.R) (A.γ t)) / (2 * π) with hg
  have hg_cont : Continuous g := by
    apply A.data.cont.sub
    apply Continuous.div_const
    rw [continuous_iff_continuousAt]
    intro t
    show ContinuousAt (Complex.arg ∘
      fun t => cross P (P * A.R) (A.γ t)) t
    exact ContinuousAt.comp
      (Complex.continuousAt_arg (Or.inl (hre t)))
      hcross_cont.continuousAt
  have hint : ∀ t ∈ (univ : Set ℝ), ∃ n : ℤ, g t = n := by
    intro t _
    have hexp : Circle.exp (2 * π * g t) = 1 := by
      have hspin := (A.data.valid t).2.2
      have hbearing : Circle.exp (2 * π * A.φ t)
          = bearing (cross P (P * A.R) (A.γ t)) := by
        apply Subtype.ext
        rw [C4Realization.coe_bearing (hcross_ne t)]
        unfold Spin at hspin
        have hnorm : (‖cross P (P * A.R) (A.γ t)‖ : ℂ) ≠ 0 := by
          exact_mod_cast norm_ne_zero_iff.mpr (hcross_ne t)
        rw [eq_div_iff hnorm]
        rw [mul_comm]
        exact hspin
      show Circle.exp (2 * π * (A.φ t
          - Complex.arg (cross P (P * A.R) (A.γ t)) / (2 * π))) = 1
      rw [mul_sub, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0),
        Circle.exp_sub, hbearing]
      exact div_self' _
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hexp
    refine ⟨n, ?_⟩
    apply mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0)
    rw [hn]; ring
  have heq := int_const_of_preconnected isPreconnected_univ
    hg_cont.continuousOn hint (mem_univ A.r) (mem_univ A.c)
  have hcross_eq : cross P (P * A.R) (A.γ A.r)
      = cross P (P * A.R) (A.γ A.c) := by
    rw [A.data.atR, A.data.atC]
    exact cross_R_eq_cross_I A.unit
  apply A.gap
  have : A.φ A.r - Complex.arg (cross P (P * A.R) (A.γ A.r)) / (2 * π)
      = A.φ A.c - Complex.arg (cross P (P * A.R) (A.γ A.c)) / (2 * π) := heq
  rw [hcross_eq] at this
  linarith

/-- The pass-23 polygon mark value `R = 195/197 + 28i/197`. -/
def polyR : ℂ := 195 / 197 + 28 / 197 * Complex.I

theorem polyR_norm : ‖polyR‖ = 1 := by
  have hsq : Complex.normSq polyR = 1 := by
    norm_num [polyR, Complex.normSq]
  have h := Complex.normSq_eq_norm_sq polyR
  rw [hsq] at h
  rcases sq_eq_one_iff.mp h.symm with h1 | h1
  · exact h1
  · linarith [norm_nonneg polyR]

theorem polyR_ne_one : polyR ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp [polyR] at this

/-- Conditional promotion of the pass-23 polygon realization
to a full bundle counterexample to sign coherence.  The
hypotheses are exactly the three remaining inputs, each
named: polygon curve data (marks at the pass-23 parameters
`d = 0 < b = 3/20 < r = 1/4 < c = 41/60 < s = 47/60`,
period injectivity, avoidance, winding; computationally
verified in pass 23), lift data `ChartData` (the
Jordan/Schoenflies input, not constructed here), and
parent-family data (`Parents`, wall membership, `NoExtra`
clearance, no half-subfamily; computationally verified in
pass 23).  The conclusion is the full
`UnitPair + NoExtra` package with neither sign coherence
nor a half-subfamily. -/
theorem polygon_promotion {γ : ℝ → ℂ} {T : Set Triple}
    (hcont : Continuous γ) (hper : Function.Periodic γ 1)
    (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
    (h0 : γ 0 = 0) (hb : γ (3 / 20) = 1) (hr : γ (1 / 4) = polyR)
    (hc : γ (41 / 60) = Complex.I)
    (hs : γ (47 / 60) = Complex.I * polyR)
    (havoid : ∀ t, γ t ≠ P ∧ γ t ≠ P * polyR)
    (hwind : Mirror.change
      (fun s : I => cross P (P * polyR) (γ (1 / 4 + s))) = 0)
    (hgap : Mirror.change
      (fun s : I => cross P (P * polyR)
        (γ (1 / 4 + s * (41 / 60 - 1 / 4)))) ≠ 0)
    (D : ChartData γ)
    (hparents : Parents D.sectors T)
    (hleft : ((3 / 20 : ℝ), (41 / 60 : ℝ), (0 : ℝ)) ∈ T)
    (hright : ((1 / 4 : ℝ), (47 / 60 : ℝ), (0 : ℝ)) ∈ T)
    (hclear_left : Transport.Clear γ Complex.I (3 / 20) (1 / 4))
    (hclear_right : Transport.Clear γ (-Complex.I) (41 / 60) (47 / 60))
    (hnohalf : ¬ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∃ Q ⊆ T,
      Parents D.sectors Q ∧ ((3 / 20 : ℝ), (41 / 60 : ℝ), (0 : ℝ)) ∈ Q ∧
      ((1 / 4 : ℝ), (47 / 60 : ℝ), (0 : ℝ)) ∈ Q ∧
      Q ⊆ Nested.half Nested.pivot 0 e) :
    ∃ A : Reading, ∃ k : Sectors A.γ,
      Transport.UnitPair A k (3 / 20) (47 / 60) 0 T ∧
      Transport.NoExtra A (3 / 20) (47 / 60) ∧
      ¬ SignCoherence.HalfSubfamily A k (3 / 20) (47 / 60) 0 T ∧
      ¬ SignCoherence.SignCoherent T 0 := by
  obtain ⟨A, hAγ, hAr, hAc, hAR⟩ := reading_of_data hcont hper hinj hr hc
    (by norm_num) (by norm_num) polyR_norm polyR_ne_one havoid hwind hgap
  subst hAγ
  have hnohalf' : ¬ SignCoherence.HalfSubfamily A D.sectors
      (3 / 20) (47 / 60) 0 T := by
    rintro ⟨e, he, Q, hQ, huQ, hhalf⟩
    have hleftQ := huQ.left
    rw [hAc] at hleftQ
    have hrightQ := huQ.right
    rw [hAr] at hrightQ
    exact hnohalf ⟨e, he, Q, hQ, huQ.parents, hleftQ, hrightQ, hhalf⟩
  refine ⟨A, D.sectors, ?_, ?_, hnohalf', ?_⟩
  · refine {
      calibrated := D.calibrated
      parents := hparents
      left := by rw [hAc]; exact hleft
      right := by rw [hAr]; exact hright
      origin := h0
      one := hb
      br := by rw [hAr]; norm_num
      cs := by rw [hAc]; norm_num
    }
  · unfold Transport.NoExtra
    rw [hAr, hAc]
    exact ⟨hclear_left, hclear_right⟩
  · intro hcoh
    obtain ⟨e, he, Q, hQ, huQ, hhalf, -, -⟩ :=
      SignCoherence.common_of_signCoherent
        (A := A) (k := D.sectors) (b := 3 / 20) (s := 47 / 60)
        (d := 0) (T := T)
        {
          calibrated := D.calibrated
          parents := hparents
          left := by rw [hAc]; exact hleft
          right := by rw [hAr]; exact hright
          origin := h0
          one := hb
          br := by rw [hAr]; norm_num
          cs := by rw [hAc]; norm_num
        } hcoh
    exact hnohalf' ⟨e, he, Q, hQ, huQ, hhalf⟩

end SquarePeg.ChartBundle
end
