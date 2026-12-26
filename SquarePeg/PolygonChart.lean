import SquarePeg.ChartBundle
import SquarePeg.MirrorVector

/-!
# Chart bundle for a repaired polygon: what is forced, what remains

Forty-first pass (December 25).  Collin chose "Chart bundle
for a polygon".  Pass 25 reduced `Sectors + Calibrated` to
the named lift data `ChartData` and killed the pass-23
polygon at `Reading.gap` (it never crosses the segment
`P`--`P * R`).  The repaired designs since then (split-lobe,
pass 29: gap crossings `1/1`, interior predictions, fat
equality, `T` not joined, reversed contact so `NoExtra`
fails; best hill-climb candidate, passes 34--38: `NoExtra`
endpoint contacts, gap crossings, interior predictions,
`T` unjoined, halves unjoined) cross the segment, but no
design has gap + `NoExtra` + interior predictions +
`T`-joining + incoherence, and `ChartData` is not
constructed in the repo for any polygon.

Pass criteria, stated in advance.  Close: `ChartData` and
`Reading` constructed in Lean for an explicit repaired
polygon, discharging the `polygon_promotion` hypotheses.
Kill: a `ChartData` field is unsatisfiable for the repaired
polygon, or the Schoenflies input is irreducible with exact
lemma statements.  Conditional: the bundle modulo named
Jordan/winding/interior lemmas with exact statements, with
the maximal subset constructed.

Verdict: conditional, with the Jordan content of
`ChartData` proved necessary and the remaining input
isolated exactly.  A full construction for an explicit
polygon is a Jordan-plus-covering-lift formalization
(signed `ρ`, calibrated phase extension `α`, and the two
argument lifts `χ`/`ψ` on two-dimensional domains), which
neither Mathlib (no Jordan curve theorem, no winding API;
covering lifts only for simply connected domains) nor the
repo (path-family lifts only) supplies.  What this pass
proves instead:

* Winding dichotomy (`chartData_winding_interior`,
  `chartData_winding_ext`): the argument change of
  `γ - Z` over one period is `2π` at every interior point
  `ρ Z > 0` and `0` at every exterior point `Z ∈ ext` off
  the curve.  Hence `ext` is not a choice:
  `chartData_ext_eq : D.ext = {Z | D.ρ Z ≤ 0}`, the sign
  of `ρ` is the winding sign, and `ρ > 0` is nonempty
  (`chartData_exists_rho_pos`, by contracting `α ∘ γ`
  through the plane if `ext` were everything).
* The phase is continuous on the exterior
  (`chartData_alpha_continuousOn_ext`), derived from the
  `χ` lift; calibration is a genuine extension problem.
* Equivalence with named Jordan lift data
  (`chartData_iff_jordanLiftData`): `ChartData` is exactly
  a signed test `ρ` vanishing on the curve, a calibrated
  phase continuous on `{ρ ≤ 0}`, and the two argument
  lifts with normalizations.  Those three items are the
  irreducible remaining input for any polygon; everything
  else in the bundle is derived (pass 25).
* `Reading` winding algebra (`change_cross`,
  `reading_of_windings`): the full-period winding condition
  `hwind` in `reading_of_data` is exactly equality of the
  windings of `γ` around the two predictions `P` and
  `P * R`, and the gap change on the `r`--`c` arc is an
  integer multiple of `2π` (`gap_change_int`), equal to
  `-2π` under an explicit single-crossing criterion
  (`change_eq_neg_two_pi_of_crossing`): the cross path
  starts in the third quadrant, avoids the positive real
  axis up to a negative-real contact, and avoids the
  negative real axis afterwards.  The split-lobe design
  satisfies the criterion hypotheses and both winding
  equalities computationally (exact contact and winding
  checks, numerical change values;
  `research/2026-12-25-polygon-chart.py`), so its
  `Reading` exists modulo the polygon curve data
  (continuity, periodicity, period injectivity, marks,
  avoidance), which are not formalized in Lean for the
  21-segment `Q(√3)` polygon.  Its `T`-joining and
  `NoExtra` fail regardless (pass 29), so no
  `UnitPair + NoExtra` promotion is claimed.

Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.PolygonChart
open Set Real Mirror Encounter AlignedIncidence ChartBundle Topology Filter
open scoped unitInterval ComplexConjugate

/-- Argument change of a product of clear paths adds. -/
theorem change_mul {u v : I → ℂ} (hu : Clear u) (hv : Clear v) :
    change (fun s => u s * v s) = change u + change v := by
  obtain ⟨l, hl⟩ := hu.lift
  obtain ⟨m, hm⟩ := hv.lift
  have h : Reads (fun s => u s * v s) (fun s => l s + m s) := by
    refine ⟨hl.1.add hm.1, fun s => ?_⟩
    rw [Circle.exp_add, hl.2, hm.2, bearing_mul (hu.2 s) (hv.2 s)]
  rw [h.eval, hl.eval, hm.eval]
  ring

/-- The argument change of a closed clear path is an integer
multiple of `2π`. -/
theorem change_loop_int {u : I → ℂ} (hu : Clear u) (hloop : u 1 = u 0) :
    ∃ n : ℤ, change u = n * (2 * π) := by
  have h := hu.exp
  rw [hloop] at h
  simp at h
  exact Circle.exp_eq_one.mp h

/-- Winding of a period-`1` curve around a point, as argument
change over one period divided by `2π`.  This is
`Mirror.around` of the restricted path, normalized. -/
def winding (γ : ℝ → ℂ) (Z : ℂ) : ℝ :=
  change (fun s : I => γ s - Z) / (2 * π)

theorem winding_int {γ : ℝ → ℂ} (hcont : Continuous γ)
    (hper : Function.Periodic γ 1) {Z : ℂ} (hZ : Z ∉ range γ) :
    ∃ n : ℤ, winding γ Z = n := by
  have hclear : Clear (fun s : I => γ s - Z) :=
    ⟨(hcont.comp continuous_subtype_val).sub continuous_const,
      fun s => sub_ne_zero.mpr (fun h => hZ ⟨s, by simpa using h⟩)⟩
  have hloop : (fun s : I => γ s - Z) 1 = (fun s : I => γ s - Z) 0 := by
    show γ (1 : I) - Z = γ (0 : I) - Z
    have h1 : γ (1 : ℝ) = γ 0 := by
      have := hper 0
      simpa using this
    simp [h1]
  obtain ⟨n, hn⟩ := change_loop_int hclear hloop
  refine ⟨n, ?_⟩
  unfold winding
  rw [hn]
  field_simp

private theorem bearing_neg' {z : ℂ} (hz : z ≠ 0) :
    bearing (-z) = Circle.exp π * bearing z := by
  rw [show (-z) = (-1 : ℂ) * z by ring, bearing_mul (by simp) hz]
  congr 1
  unfold bearing
  rw [Complex.arg_neg_one]

variable {γ : ℝ → ℂ} (D : ChartData γ)

private theorem chartData_gamma_one (D : ChartData γ) : γ 1 = γ 0 := by
  have := D.periodic 0
  simpa using this

/-- Interior winding is forced: at every point with `ρ Z > 0`
the curve winds once around `Z`.  The `ψ` lift, corrected by
the calibration, is an argument lift of `γ - Z`. -/
theorem chartData_winding_interior {Z : ℂ} (hZ : 0 < D.ρ Z) :
    winding γ Z = 1 := by
  have hne : ∀ s : I, γ s ≠ Z := by
    intro s h
    have h0 : D.ρ Z = 0 := (D.ρboundary Z).mpr ⟨s, by simpa using h⟩
    linarith
  have hlcont : Continuous (fun s : I => 2 * π * D.ψ (γ s) Z + 2 * π * (s : ℝ) - π) := by
    have hψ : Continuous (fun s : I => D.ψ (γ s) Z) := by
      apply D.ψcont.comp_continuous
        ((D.cont.comp continuous_subtype_val).prodMk continuous_const)
      intro s
      exact ⟨⟨s, rfl⟩, hZ.le, hne s⟩
    have h1 : Continuous (fun s : I => 2 * π * D.ψ (γ s) Z) :=
      continuous_const.mul hψ
    have h2 : Continuous (fun s : I => 2 * π * (s : ℝ)) :=
      continuous_const.mul continuous_subtype_val
    exact (h1.add h2).sub continuous_const
  have hreads : Reads (fun s : I => γ s - Z)
      (fun s => 2 * π * D.ψ (γ s) Z + 2 * π * (s : ℝ) - π) := by
    refine ⟨hlcont, fun s => ?_⟩
    have hψ := D.ψlift (γ s) ⟨s, rfl⟩ Z hZ.le (hne s)
    rw [D.param] at hψ
    have hflip : bearing (Z - γ s)
        = Circle.exp π * bearing (γ s - Z) := by
      have h := bearing_neg' (z := γ s - Z) (sub_ne_zero.mpr (hne s))
      rw [neg_sub] at h
      exact h
    have hexp : Circle.exp (2 * π * D.ψ (γ s) Z + 2 * π * (s : ℝ) - π)
        = bearing (γ s - Z) := by
      rw [Circle.exp_sub, Circle.exp_add, hψ, hflip,
        @div_mul_cancel Circle _ _ _, @mul_div_cancel_left Circle _ _ _]
    exact hexp
  unfold winding
  rw [hreads.eval]
  have hγ : γ (1 : I) = γ (0 : I) := by
    show γ (1 : ℝ) = γ (0 : ℝ)
    exact chartData_gamma_one D
  have hdiff : (fun s : I => 2 * π * D.ψ (γ s) Z + 2 * π * (s : ℝ) - π) 1
      - (fun s : I => 2 * π * D.ψ (γ s) Z + 2 * π * (s : ℝ) - π) 0 = 2 * π := by
    show 2 * π * D.ψ (γ ((1 : I) : ℝ)) Z + 2 * π * ((1 : I) : ℝ) - π
      - (2 * π * D.ψ (γ ((0 : I) : ℝ)) Z + 2 * π * ((0 : I) : ℝ) - π)
      = 2 * π
    rw [show ((1 : I) : ℝ) = 1 from rfl, show ((0 : I) : ℝ) = 0 from rfl,
      chartData_gamma_one D]
    ring
  rw [hdiff]
  field_simp

/-- Exterior winding is forced to vanish: at every exterior
point off the curve the argument change of `γ - Z` over one
period is `0`.  The `χ` lift is an argument lift up to the
constant phase `α Z`. -/
theorem chartData_winding_ext {Z : ℂ} (hZ : Z ∈ D.ext) (hne : Z ∉ range γ) :
    winding γ Z = 0 := by
  have hne' : ∀ s : I, Z ≠ γ s :=
    fun s h => hne ⟨s, by simpa using h.symm⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, D.α Z = Circle.exp θ :=
    ⟨Complex.arg (D.α Z : ℂ), (Circle.exp_arg _).symm⟩
  have hlcont : Continuous (fun s : I => 2 * π * D.χ Z (γ s) + θ) := by
    have hχ : Continuous (fun s : I => D.χ Z (γ s)) := by
      apply D.χcont.comp_continuous
        (continuous_const.prodMk (D.cont.comp continuous_subtype_val))
      intro s
      exact ⟨hZ, ⟨s, rfl⟩, hne' s⟩
    exact (continuous_const.mul hχ).add continuous_const
  have hreads : Reads (fun s : I => γ s - Z)
      (fun s => 2 * π * D.χ Z (γ s) + θ) := by
    refine ⟨hlcont, fun s => ?_⟩
    have hχ := D.χlift Z hZ s (hne' s)
    rw [Circle.exp_add, hχ, ← hθ]
    exact div_mul_cancel _ _
  unfold winding
  rw [hreads.eval]
  have hγ : γ (1 : I) = γ (0 : I) := by
    show γ (1 : ℝ) = γ (0 : ℝ)
    exact chartData_gamma_one D
  have hdiff : (fun s : I => 2 * π * D.χ Z (γ s) + θ) 1
      - (fun s : I => 2 * π * D.χ Z (γ s) + θ) 0 = 0 := by
    show 2 * π * D.χ Z (γ ((1 : I) : ℝ)) + θ
      - (2 * π * D.χ Z (γ ((0 : I) : ℝ)) + θ) = 0
    rw [show ((1 : I) : ℝ) = 1 from rfl, show ((0 : I) : ℝ) = 0 from rfl,
      chartData_gamma_one D]
    ring
  rw [hdiff]
  simp

/-- The exterior set is not a choice: it is exactly the
nonpositive side of the signed test.  A point of `ext` with
`ρ > 0` would have winding both `1` and `0`. -/
theorem chartData_ext_eq : D.ext = {Z | D.ρ Z ≤ 0} := by
  apply Subset.antisymm
  · intro Z hZ
    by_contra h
    simp only [mem_setOf_eq, not_le] at h
    have hne : Z ∉ range γ := by
      intro hmem
      have h0 : D.ρ Z = 0 := (D.ρboundary Z).mpr hmem
      linarith
    have h1 := chartData_winding_interior D h
    have h0 := chartData_winding_ext D hZ hne
    rw [h1] at h0
    norm_num at h0
  · intro Z hZ
    exact D.ρoutside Z hZ


private theorem bearing_coe {z : ℂ} (hz : z ≠ 0) :
    ((bearing z : Circle) : ℂ) = z / (‖z‖ : ℂ) := by
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).2
  unfold bearing
  rw [Circle.coe_exp, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

private theorem continuousAt_bearing {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt bearing z := by
  rw [ContinuousAt, IsInducing.subtypeVal.tendsto_nhds_iff]
  simp only [Function.comp_def]
  have h : (fun w => ((bearing w : Circle) : ℂ))
      =ᶠ[𝓝 z] fun w => w / (‖w‖ : ℂ) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    exact bearing_coe hw
  refine Tendsto.congr' h.symm ?_
  rw [bearing_coe hz]
  apply ContinuousAt.div continuousAt_id
  · exact Complex.continuous_ofReal.continuousAt.comp
      continuous_norm.continuousAt
  · simp [hz]

/-- The calibrated phase is continuous on the exterior,
derived from the `χ` lift: near any exterior point, fix a
curve point distinct from it and solve the lift equation
for `α`. -/
theorem chartData_alpha_continuousOn_ext : ContinuousOn D.α D.ext := by
  intro X₀ hX₀
  -- A curve point distinct from `X₀`: one of `γ 0`, `γ (1/2)`.
  have hγ : γ 0 ≠ γ (1 / 2) := D.inj 0 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, γ s ≠ X₀ := by
    by_cases h : γ 0 = X₀
    · exact ⟨1 / 2, fun h' => hγ (h.trans h'.symm)⟩
    · exact ⟨0, h⟩
  -- The formula for `α` near `X₀`.
  have hform : ∀ X ∈ D.ext, X ≠ γ s →
      D.α X = bearing (γ s - X) / Circle.exp (2 * π * D.χ X (γ s)) := by
    intro X hX hne
    have hχ := D.χlift X hX s hne
    rw [eq_div_iff_mul_eq', hχ, div_eq_mul_inv,
      mul_comm (bearing (γ s - X)) (D.α X)⁻¹, ← mul_assoc,
      mul_inv_cancel, one_mul]
  have hcont : ContinuousWithinAt
      (fun X => bearing (γ s - X) / Circle.exp (2 * π * D.χ X (γ s)))
      D.ext X₀ := by
    apply ContinuousWithinAt.div'
    · exact (continuousAt_bearing (sub_ne_zero.mpr hs)).comp_continuousWithinAt
        (continuousWithinAt_const.sub continuousWithinAt_id)
    · apply ContinuousWithinAt.comp Circle.exp.continuous.continuousWithinAt
        _ (mapsTo_univ _ _)
      refine ContinuousWithinAt.mul continuousWithinAt_const ?_
      -- `χ · (γ s)` is continuous within `ext` near `X₀`.
      have hχ : ContinuousWithinAt (Function.uncurry D.χ)
          {u | u.1 ∈ D.ext ∧ u.2 ∈ range γ ∧ u.1 ≠ u.2} (X₀, γ s) :=
        D.χcont _ ⟨hX₀, ⟨s, rfl⟩, hs.symm⟩
      have hmap : ContinuousWithinAt (fun X : ℂ => (X, γ s)) D.ext X₀ :=
        continuousWithinAt_id.prodMk continuousWithinAt_const
      have hmem : ∀ᶠ X in 𝓝[D.ext] X₀,
          (X, γ s) ∈ {u | u.1 ∈ D.ext ∧ u.2 ∈ range γ ∧ u.1 ≠ u.2} := by
        have hopen : ∀ᶠ X in 𝓝 X₀, X ≠ γ s :=
          isOpen_compl_singleton.mem_nhds hs.symm
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen]
          with X hX hne
        exact ⟨hX, ⟨s, rfl⟩, hne⟩
      have htend : Tendsto (fun X : ℂ => (X, γ s)) (𝓝[D.ext] X₀)
          (𝓝[{u | u.1 ∈ D.ext ∧ u.2 ∈ range γ ∧ u.1 ≠ u.2}] (X₀, γ s)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmap hmem
      have hχ' : ContinuousWithinAt (fun X : ℂ => D.χ X (γ s))
          D.ext X₀ := Tendsto.comp hχ htend
      exact hχ'
  apply hcont.congr_of_eventuallyEq _ (hform X₀ hX₀ hs.symm)
  have hopen : ∀ᶠ X in 𝓝 X₀, X ≠ γ s :=
    isOpen_compl_singleton.mem_nhds hs.symm
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen]
    with X hX hne
  exact hform X hX hne

/-- The interior is nonempty: if `ρ ≤ 0` everywhere then
`ext` is the whole plane, `α` is continuous everywhere, and
contracting `α ∘ γ` through the plane contradicts the
calibration winding. -/
theorem chartData_exists_rho_pos : ∃ Z, 0 < D.ρ Z := by
  by_contra h
  push_neg at h
  have hext : D.ext = univ := by
    rw [chartData_ext_eq D]
    exact eq_univ_of_forall fun Z => h Z
  have hα : Continuous D.α := by
    have := chartData_alpha_continuousOn_ext D
    rw [hext] at this
    exact continuous_iff_continuousOn_univ.mpr this
  -- Argument change of `α (s • γ ·)` is continuous in `s`,
  -- integer-valued in units of `2π`, `0` at `s = 0`, `2π` at
  -- `s = 1`: contradiction.
  set f : I × I → ℂ := fun z => (D.α (z.1 * γ z.2) : ℂ) with hf
  have hfcont : Continuous f :=
    continuous_subtype_val.comp (hα.comp
      ((Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst)).mul
        (D.cont.comp (continuous_subtype_val.comp continuous_snd))))
  have hfne : ∀ z, f z ≠ 0 := fun z => Circle.coe_ne_zero _
  have hchange_cont : Continuous fun s : I =>
      change (fun t : I => f (s, t)) :=
    change_cont hfcont hfne
  have hint : ∀ s ∈ (univ : Set I), ∃ n : ℤ,
      change (fun t : I => f (s, t)) / (2 * π) = n := by
    intro s _
    have hclear : Clear (fun t : I => f (s, t)) :=
      ⟨hfcont.comp (continuous_const.prodMk continuous_id),
        fun t => hfne (s, t)⟩
    have hloop : f (s, 1) = f (s, 0) := by
      show (D.α (s * γ (1 : I)) : ℂ) = (D.α (s * γ (0 : I)) : ℂ)
      have hγ : γ (1 : I) = γ (0 : I) := by
        show γ (1 : ℝ) = γ (0 : ℝ)
        exact chartData_gamma_one D
      rw [hγ]
    obtain ⟨n, hn⟩ := change_loop_int hclear hloop
    exact ⟨n, by rw [hn]; field_simp⟩
  have heq := int_const_of_preconnected isPreconnected_univ
    ((hchange_cont.div_const _).continuousOn) hint
    (mem_univ (1 : I)) (mem_univ (0 : I))
  have h0 : change (fun t : I => f (0, t)) = 0 := by
    have : (fun t : I => f (0, t)) = fun _ => (D.α 0 : ℂ) := by
      funext t
      simp [hf]
    rw [this]
    exact change_const _
  have h1 : change (fun t : I => f (1, t)) = 2 * π := by
    have hreads : Reads (fun t : I => f (1, t)) (fun t : I => 2 * π * (t : ℝ)) := by
      refine ⟨continuous_const.mul continuous_subtype_val, fun t => ?_⟩
      show Circle.exp (2 * π * (t : ℝ)) = bearing (D.α (1 * γ t) : ℂ)
      rw [one_mul, D.param]
      unfold bearing
      rw [Circle.exp_arg]
    rw [hreads.eval]
    simp
  rw [h1, h0] at heq
  simp at heq
  exact Real.pi_ne_zero heq


/-- The exact remaining Jordan input, with the exterior set
eliminated (it is forced to be `{ρ ≤ 0}`) and phase
continuity on the exterior made explicit (it is derived
from `ChartData`).  A signed test vanishing exactly on the
curve, a calibrated phase continuous on the nonpositive
side, and the two argument lifts with normalizations. -/
structure JordanLiftData (γ : ℝ → ℂ) where
  cont : Continuous γ
  periodic : Function.Periodic γ 1
  inj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v
  ρ : ℂ → ℝ
  ρcont : Continuous ρ
  ρboundary : ∀ Z, ρ Z = 0 ↔ Z ∈ range γ
  wind_pos : ∀ Z, 0 < ρ Z → winding γ Z = 1
  wind_neg : ∀ Z, ρ Z < 0 → winding γ Z = 0
  α : ℂ → Circle
  αcont : ContinuousOn α {Z | ρ Z ≤ 0}
  param : ∀ t, α (γ t) = Circle.exp (2 * π * t)
  χ : ℂ → ℂ → ℝ
  χcont : ContinuousOn (Function.uncurry χ)
    {u | ρ u.1 ≤ 0 ∧ u.2 ∈ range γ ∧ u.1 ≠ u.2}
  χlift : ∀ X, ρ X ≤ 0 → ∀ s, X ≠ γ s →
    Circle.exp (2 * π * χ X (γ s)) = bearing (γ s - X) / α X
  gap_norm : ∃ u v, u < v ∧ v < u + 1 ∧
    χ (γ u) (γ v) - χ (γ v) (γ u) + 1 / 2 ∈ Ioo 0 1
  ψ : ℂ → ℂ → ℝ
  ψcont : ContinuousOn (Function.uncurry ψ)
    {u | u.1 ∈ range γ ∧ 0 ≤ ρ u.2 ∧ u.1 ≠ u.2}
  ψlift : ∀ X ∈ range γ, ∀ Z, 0 ≤ ρ Z → X ≠ Z →
    Circle.exp (2 * π * ψ X Z) = bearing (Z - X) / α X
  agree_norm : ∃ u v, u < v ∧ v < u + 1 ∧
    ψ (γ u) (γ v) = χ (γ u) (γ v)

/-- `ChartData` is exactly the Jordan lift data: the exterior
set is forced and phase continuity is derived, so the
irreducible input for any polygon is the signed test, the
calibrated phase extension, and the two lifts. -/
theorem chartData_iff_jordanLiftData {γ : ℝ → ℂ} :
    Nonempty (ChartData γ) ↔ Nonempty (JordanLiftData γ) := by
  constructor
  · rintro ⟨D⟩
    refine ⟨{
      cont := D.cont
      periodic := D.periodic
      inj := D.inj
      ρ := D.ρ
      ρcont := D.ρcont
      ρboundary := D.ρboundary
      wind_pos := fun Z hZ => chartData_winding_interior D hZ
      wind_neg := by
        intro Z hZ
        apply chartData_winding_ext D (D.ρoutside Z hZ.le)
        intro hmem
        have h0 : D.ρ Z = 0 := (D.ρboundary Z).mpr hmem
        linarith
      α := D.α
      αcont := by rw [← chartData_ext_eq D]; exact chartData_alpha_continuousOn_ext D
      param := D.param
      χ := D.χ
      χcont := by
        have h := D.χcont
        rw [chartData_ext_eq D] at h
        exact h
      χlift := fun X hX s hne =>
        D.χlift X (D.ρoutside X hX) s hne
      gap_norm := D.gap_norm
      ψ := D.ψ
      ψcont := D.ψcont
      ψlift := D.ψlift
      agree_norm := D.agree_norm
    }⟩
  · rintro ⟨J⟩
    refine ⟨{
      cont := J.cont
      periodic := J.periodic
      inj := J.inj
      ext := {Z | J.ρ Z ≤ 0}
      ext_range := by
        rintro _ ⟨t, rfl⟩
        show J.ρ (γ t) ≤ 0
        rw [(J.ρboundary _).mpr ⟨t, rfl⟩]
      α := J.α
      param := J.param
      χ := J.χ
      χcont := J.χcont
      χlift := fun X hX s hne => J.χlift X hX s hne
      gap_norm := J.gap_norm
      ρ := J.ρ
      ρcont := J.ρcont
      ρoutside := fun Z hZ => hZ
      ρboundary := J.ρboundary
      ψ := J.ψ
      ψcont := J.ψcont
      ψlift := J.ψlift
      agree_norm := J.agree_norm
    }⟩

/-- Argument change of the cross product along an arc is the
difference of the argument changes around the two
predictions. -/
theorem change_cross {γ : ℝ → ℂ} {R : ℂ} {r : ℝ}
    (hcont : Continuous γ)
    (havoid : ∀ t, γ t ≠ P ∧ γ t ≠ P * R) :
    change (fun s : I => cross P (P * R) (γ (r + s)))
      = change (fun s : I => γ (r + s) - P)
        - change (fun s : I => γ (r + s) - P * R) := by
  have hclearP : Clear (fun s : I => γ (r + s) - P) :=
    ⟨(hcont.comp (continuous_const.add continuous_subtype_val)).sub
        continuous_const,
      fun s => sub_ne_zero.mpr (havoid _).1⟩
  have hclearPR : Clear (fun s : I => γ (r + s) - P * R) :=
    ⟨(hcont.comp (continuous_const.add continuous_subtype_val)).sub
        continuous_const,
      fun s => sub_ne_zero.mpr (havoid _).2⟩
  have hprod : (fun s : I => cross P (P * R) (γ (r + s)))
      = fun s : I => (γ (r + s) - P) * conj (γ (r + s) - P * R) := rfl
  rw [hprod]
  have hconj : Clear (fun s : I => conj (γ (r + s) - P * R)) :=
    ⟨Complex.continuous_conj.comp hclearPR.1,
      fun s => star_ne_zero.mpr (hclearPR.2 s)⟩
  rw [change_mul hclearP hconj, hclearPR.star]
  ring

/-- `Reading` from winding data: the full-period condition in
`reading_of_data` is exactly equality of the windings around
the two predictions. -/
theorem reading_of_windings {γ : ℝ → ℂ} {r c : ℝ} {R : ℂ}
    (hcont : Continuous γ) (hper : Function.Periodic γ 1)
    (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
    (hatR : γ r = R) (hatC : γ c = Complex.I)
    (hrc : r < c) (hshort : c < r + 1)
    (hunit : ‖R‖ = 1) (hne : R ≠ 1)
    (havoid : ∀ t, γ t ≠ P ∧ γ t ≠ P * R)
    (hwind : change (fun s : I => γ (r + s) - P)
      = change (fun s : I => γ (r + s) - P * R))
    (hgap : change
      (fun s : I => cross P (P * R) (γ (r + s * (c - r)))) ≠ 0) :
    ∃ A : Reading, A.γ = γ ∧ A.r = r ∧ A.c = c ∧ A.R = R := by
  apply reading_of_data hcont hper hinj hatR hatC hrc hshort hunit hne
    havoid _ hgap
  rw [change_cross hcont havoid, hwind, sub_self]

/-- The gap change on the `r`--`c` arc is an integer multiple
of `2π`, since the cross product agrees at the marks. -/
theorem gap_change_int {γ : ℝ → ℂ} {r c : ℝ} {R : ℂ}
    (hcont : Continuous γ)
    (hatR : γ r = R) (hatC : γ c = Complex.I)
    (hunit : ‖R‖ = 1)
    (havoid : ∀ t, γ t ≠ P ∧ γ t ≠ P * R) :
    ∃ n : ℤ, change
      (fun s : I => cross P (P * R) (γ (r + s * (c - r))))
      = n * (2 * π) := by
  have hclear : Clear
      (fun s : I => cross P (P * R) (γ (r + s * (c - r)))) := by
    constructor
    · unfold cross
      exact ((hcont.comp (continuous_const.add
          (continuous_subtype_val.mul continuous_const))).sub
          continuous_const).mul
        (Complex.continuous_conj.comp
          ((hcont.comp (continuous_const.add
            (continuous_subtype_val.mul continuous_const))).sub
            continuous_const))
    · intro s
      unfold cross
      exact mul_ne_zero (sub_ne_zero.mpr (havoid _).1)
        (star_ne_zero.mpr (sub_ne_zero.mpr (havoid _).2))
  apply change_loop_int hclear
  show cross P (P * R) (γ (r + (1 : I) * (c - r)))
    = cross P (P * R) (γ (r + (0 : I) * (c - r)))
  simp only [show ((1 : I) : ℝ) = 1 from rfl,
    show ((0 : I) : ℝ) = 0 from rfl, one_mul, zero_mul, add_zero]
  rw [show r + (c - r) = c by ring, hatR, hatC]
  exact (cross_R_eq_cross_I hunit).symm

/-- Single-crossing criterion for the gap change: a clear
path starting and ending at the same third-quadrant value,
avoiding the positive real axis up to a negative-real
contact, avoiding the negative real axis afterwards, and
leaving the contact into the upper half-plane, has argument
change exactly `-2π`.  This is the split-lobe cross path on
the `r`--`c` arc (hypotheses verified computationally; see
the research script).  The upper-half-plane exit condition
is necessary: without it the path can backtrack across the
contact with change `0`. -/
theorem change_eq_neg_two_pi_of_crossing {u : I → ℂ}
    (hu : Clear u) (hloop : u 1 = u 0)
    (hstart : (u 0).re < 0 ∧ (u 0).im < 0)
    {t₀ t₁ : I} (_ht₀ : 0 < t₀) (ht₁ : t₀ < t₁) (ht₁' : t₁ < 1)
    (hcontact : (u t₀).im = 0 ∧ (u t₀).re < 0)
    (hbefore : ∀ t : I, t ≤ t₀ → ¬ (0 ≤ (u t).re ∧ (u t).im = 0))
    (hafter : ∀ t : I, t₀ < t → ¬ ((u t).re ≤ 0 ∧ (u t).im = 0))
    (him : ∀ t : I, t₀ ≤ t → t ≤ t₁ → 0 ≤ (u t).im)
    (him₁ : 0 < (u t₁).im) :
    change u = -(2 * π) := by
  obtain ⟨l, hl⟩ := hu.lift
  set l' : I → ℝ := fun t => l t - (l 0 - Complex.arg (u 0)) with hl'
  have hl'cont : Continuous l' := hl.1.sub continuous_const
  have hl'exp : ∀ t, Circle.exp (l' t) = bearing (u t) := by
    intro t
    have h0 : Circle.exp (l 0 - Complex.arg (u 0)) = 1 := by
      rw [Circle.exp_sub, hl.2]
      unfold bearing
      rw [div_eq_mul_inv, mul_inv_cancel]
    show Circle.exp (l t - (l 0 - Complex.arg (u 0))) = _
    rw [Circle.exp_sub, hl.2, h0, div_one]
  have hl'0 : l' 0 = Complex.arg (u 0) := by simp [hl']
  have hu0 : u 0 ≠ 0 := hu.2 0
  have harg0 : Complex.arg (u 0) ∈ Set.Ioo (-π) (-(π / 2)) := by
    refine ⟨Complex.neg_pi_lt_arg _, ?_⟩
    by_contra hge'
    push_neg at hge'
    have hneg : Complex.arg (u 0) < 0 :=
      Complex.arg_neg_iff.mpr hstart.2
    have hcos : 0 ≤ Real.cos (Complex.arg (u 0)) :=
      Real.cos_nonneg_of_mem_Icc ⟨hge', by linarith [Real.pi_pos]⟩
    rw [Complex.cos_arg hu0] at hcos
    have hnorm : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
    have : (0:ℝ) ≤ (u 0).re := by
      have := (div_nonneg_iff.mp hcos).elim
        (fun h => h.1) (fun h => by linarith [h.2])
      exact this
    linarith [hstart.1]
  -- Sine and cosine of the lift are the normalized coordinates.
  have hsin : ∀ t, Real.sin (l' t) = (u t).im / ‖u t‖ := by
    intro t
    have h := congrArg (fun z : Circle => (z : ℂ).im) (hl'exp t)
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h
    rw [h]
    unfold bearing
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      Complex.sin_arg]
  have hcos : ∀ t, Real.cos (l' t) = (u t).re / ‖u t‖ := by
    intro t
    have h := congrArg (fun z : Circle => (z : ℂ).re) (hl'exp t)
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h
    rw [h]
    unfold bearing
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.cos_arg (hu.2 t)]
  -- IVT helper on the unit interval.
  have hivt : ∀ {a b : I} {y : ℝ}, a ≤ b →
      y ∈ Set.Icc (l' a) (l' b) → ∃ x ∈ Set.Icc a b, l' x = y := by
    intro a b y hab hy
    obtain ⟨x, hx, hxy⟩ :=
      intermediate_value_Icc hab hl'cont.continuousOn hy
    exact ⟨x, hx, hxy⟩
  have hivt' : ∀ {a b : I} {y : ℝ}, a ≤ b →
      y ∈ Set.Icc (l' b) (l' a) → ∃ x ∈ Set.Icc a b, l' x = y := by
    intro a b y hab hy
    obtain ⟨x, hx, hxy⟩ :=
      intermediate_value_Icc' hab hl'cont.continuousOn hy
    exact ⟨x, hx, hxy⟩
  -- Before the contact the lift avoids `2πℤ`.
  have havoid_int : ∀ t : I, t ≤ t₀ → ∀ n : ℤ, l' t ≠ n * (2 * π) := by
    intro t ht n hn
    apply hbefore t ht
    have hexp : bearing (u t) = 1 := by
      rw [← hl'exp t, hn]
      exact Circle.exp_int_mul_two_pi n
    have hnorm : (‖u t‖ : ℂ) * (bearing (u t) : ℂ) = u t :=
      Complex.norm_mul_exp_arg_mul_I _
    rw [hexp] at hnorm
    simp only [Circle.coe_one, mul_one] at hnorm
    constructor
    · rw [← hnorm]; simp
    · rw [← hnorm]; simp
  have hbefore_mem : ∀ t : I, t ≤ t₀ → l' t ∈ Set.Ioo (-(2 * π)) 0 := by
    intro t ht
    constructor
    · by_contra hle
      push_neg at hle
      obtain ⟨x, hx, hxy⟩ := hivt' (a := 0) (b := t) (y := -(2 * π))
        (t.2.1) ⟨hle, by rw [hl'0]; linarith [harg0.1, Real.pi_pos]⟩
      exact havoid_int x (le_trans hx.2 ht) (-1) (by rw [hxy]; ring)
    · by_contra hge
      push_neg at hge
      obtain ⟨x, hx, hxy⟩ := hivt (a := 0) (b := t) (y := 0)
        (t.2.1) ⟨by rw [hl'0]; linarith [harg0.2, Real.pi_pos], hge⟩
      exact havoid_int x (le_trans hx.2 ht) 0 (by rw [hxy]; simp)
  -- At the contact the lift is `-π`.
  have hl't₀ : l' t₀ = -π := by
    have hexp : Circle.exp (l' t₀) = Circle.exp π := by
      rw [hl'exp]
      unfold bearing
      rw [Complex.arg_eq_pi_iff.mpr ⟨hcontact.2, hcontact.1⟩]
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hexp
    have hmem := hbefore_mem t₀ le_rfl
    have hn' : n = -1 := by
      have h1 : (n : ℝ) < -1 / 2 := by
        have : π + n * (2 * π) < 0 := by rw [← hn]; exact hmem.2
        nlinarith [Real.pi_pos]
      have h2 : (-3 : ℝ) / 2 < n := by
        have : -(2 * π) < π + n * (2 * π) := by
          rw [← hn]; exact hmem.1
        nlinarith [Real.pi_pos]
      have a : n ≤ -1 := by
        by_contra hc
        push_neg at hc
        have : (0:ℝ) ≤ n := by exact_mod_cast hc
        linarith
      have b : -1 ≤ n := by
        by_contra hc
        push_neg at hc
        have : (n:ℝ) ≤ -2 := by exact_mod_cast (by omega : n ≤ -2)
        linarith
      omega
    rw [hn, hn']
    ring
  -- After the contact the lift avoids `π + 2πℤ`.
  have havoid_odd : ∀ t : I, t₀ < t → ∀ n : ℤ,
      l' t ≠ π + n * (2 * π) := by
    intro t ht n hn
    apply hafter t ht
    have hexp : bearing (u t) = Circle.exp π := by
      rw [← hl'exp t, hn, Circle.exp_add, Circle.exp_int_mul_two_pi,
        mul_one]
    have harg : Complex.arg (u t) = π := by
      have h := hexp
      unfold bearing at h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
      have hmem := Complex.arg_mem_Ioc (u t)
      have hm' : m = 0 := by
        by_contra hc
        rcases lt_or_gt_of_ne hc with hc | hc
        · have : (m:ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
          nlinarith [hmem.1, Real.pi_pos]
        · have : (1:ℝ) ≤ m := by exact_mod_cast hc
          nlinarith [hmem.2, Real.pi_pos]
      rw [hm, hm']
      simp
    exact ⟨(Complex.arg_eq_pi_iff.mp harg).1.le,
      (Complex.arg_eq_pi_iff.mp harg).2⟩
  -- The exit point `t₁` has lift in `(-2π, -π)`.
  have hsin₁ : 0 < Real.sin (l' t₁) := by
    rw [hsin]
    exact div_pos him₁ (norm_pos_iff.mpr (hu.2 t₁))
  have hl't₁_lt : l' t₁ < -π := by
    by_contra hge'
    push_neg at hge'
    rcases eq_or_lt_of_le hge' with heq | hgt
    · exact havoid_odd t₁ ht₁ (-1) (by rw [← heq]; ring)
    · rcases lt_or_ge (l' t₁) 0 with hneg | hnonneg
      · have hsinneg : Real.sin (l' t₁) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt hneg hgt
        linarith [hsin₁]
      · -- IVT hits `-π / 2`, where sine is negative, against `him`.
        obtain ⟨x, hx, hxy⟩ := hivt (a := t₀) (b := t₁) (y := -(π / 2))
          ht₁.le ⟨by rw [hl't₀]; have hπ := Real.pi_pos; linarith,
            le_trans (by have hπ := Real.pi_pos; linarith : -(π / 2) ≤ 0)
              hnonneg⟩
        have hsinx : Real.sin (l' x) < 0 := by
          rw [hxy]
          simp [Real.sin_neg, Real.sin_pi_div_two]
        rw [hsin] at hsinx
        have himx := him x hx.1 hx.2
        have hnorm : 0 < ‖u x‖ := norm_pos_iff.mpr (hu.2 x)
        have : (u x).im < 0 := by
          by_contra hc
          push_neg at hc
          exact not_lt.mpr (div_nonneg hc hnorm.le) hsinx
        linarith
  have hl't₁_gt : -(2 * π) < l' t₁ := by
    by_contra hle
    push_neg at hle
    -- Either `l' t₁ ∈ (-3π, -2π]`, where sine is nonpositive,
    -- or IVT hits `-3π` after the contact.
    rcases le_or_lt (l' t₁) (-(3 * π)) with h3 | h3
    · obtain ⟨x, hx, hxy⟩ := hivt' (a := t₀) (b := t₁) (y := -(3 * π))
        ht₁.le ⟨h3, by rw [hl't₀]; linarith [Real.pi_pos]⟩
      have hxt₀ : t₀ < x := by
        rcases eq_or_lt_of_le hx.1 with heq | hgt
        · exfalso
          rw [← heq, hl't₀] at hxy
          linarith [Real.pi_pos]
        · exact hgt
      exact havoid_odd x hxt₀ (-2) (by rw [hxy]; ring)
    · have hsin_le : Real.sin (l' t₁) ≤ 0 := by
        have hshift : Real.sin (l' t₁) = Real.sin (l' t₁ + 2 * π) := by
          rw [Real.sin_add_two_pi]
        rw [hshift]
        apply Real.sin_nonpos_of_nonnpos_of_neg_pi_le
        · linarith [Real.pi_pos]
        · linarith [Real.pi_pos]
      linarith
  -- The endpoint lift is in `(-3π, -π)`.
  have hl'1_mem : l' 1 ∈ Set.Ioo (-(3 * π)) (-π) := by
    constructor
    · by_contra hle
      push_neg at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact havoid_odd 1 (lt_trans ht₁ ht₁') (-2)
          (by rw [heq]; ring)
      · obtain ⟨x, hx, hxy⟩ := hivt' (a := t₁) (b := 1) (y := -(3 * π))
          ht₁'.le ⟨hlt.le, by linarith [Real.pi_pos]⟩
        exact havoid_odd x (lt_of_lt_of_le ht₁ hx.1) (-2)
          (by rw [hxy]; ring)
    · by_contra hge
      push_neg at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact havoid_odd 1 (lt_trans ht₁ ht₁') (-1)
          (by rw [← heq]; ring)
      · obtain ⟨x, hx, hxy⟩ := hivt (a := t₁) (b := 1) (y := -π)
          ht₁'.le ⟨hl't₁_lt.le, hgt.le⟩
        exact havoid_odd x (lt_of_lt_of_le ht₁ hx.1) (-1)
          (by rw [hxy]; ring)
  -- Hence the endpoint lift is `arg (u 0) - 2π`.
  have hl'1 : l' 1 = Complex.arg (u 0) - 2 * π := by
    have hexp : Circle.exp (l' 1) = Circle.exp (Complex.arg (u 0)) := by
      rw [hl'exp, hloop]
      rfl
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hexp
    have hn' : n = -1 := by
      have h1 : (n : ℝ) < 0 := by
        have : Complex.arg (u 0) + n * (2 * π) < -π := by
          rw [← hn]; exact hl'1_mem.2
        nlinarith [harg0.1, Real.pi_pos]
      have h2 : (-2 : ℝ) < n := by
        have : -(3 * π) < Complex.arg (u 0) + n * (2 * π) := by
          rw [← hn]; exact hl'1_mem.1
        nlinarith [harg0.2, Real.pi_pos]
      have a : n ≤ -1 := by
        by_contra hc
        push_neg at hc
        have : (0:ℝ) ≤ n := by exact_mod_cast hc
        linarith
      have b : -1 ≤ n := by
        by_contra hc
        push_neg at hc
        have : (n:ℝ) ≤ -2 := by exact_mod_cast (by omega : n ≤ -2)
        linarith
      omega
    rw [hn, hn']
    ring
  rw [hl.eval]
  have : l 1 - l 0 = l' 1 - l' 0 := by simp only [hl']; ring
  rw [this, hl'1, hl'0]
  ring

end SquarePeg.PolygonChart
end
