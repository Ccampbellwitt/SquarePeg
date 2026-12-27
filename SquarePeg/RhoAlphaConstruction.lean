import SquarePeg.PolygonChart
import Mathlib.Analysis.Complex.Tietze

/-!
# ρ/α construction from γ plus a winding-1 point

Forty-third pass (December 25).  Collin chose
"ρ/α construction from γ + winding-1 point".  Pass 41
reduced `ChartData` to `JordanLiftData`: a signed test `ρ`
with winding signs, a calibrated phase `α` continuous on
`{ρ ≤ 0}`, and the two argument lifts `χ`/`ψ` with
`gap_norm`/`agree_norm`.  The pass-41 analysis suggested
`ρ` and `α` are constructible from `γ` plus one winding-1
point (sign-by-winding distance, Tietze extension),
leaving only the lifts and `gap_norm`.

Pass criteria, stated in advance.  Close: `ρ` and `α`
constructed in Lean from curve hypotheses plus a
winding-1 point, narrowing the remainder to `χ`/`ψ` lifts
plus `gap_norm`.  Kill: the construction fails at an exact
field (continuity at the curve, sign characterization, or
the `α` calibration extension).  Conditional: the
construction modulo named winding/continuity lemmas, with
the maximal subset constructed.

Verdict: conditional, and the pass-41 suggestion needs two
corrections, both formalized here.

* `ρ` is constructible, but not from a winding-1 point
  alone: the sign-by-winding formula needs the winding
  dichotomy `WindingDichotomy` (winding is `0` or `1` at
  every point off the curve).  That dichotomy is exactly
  necessary -- it follows from `JordanLiftData`/`ChartData`
  (`windingDichotomy_of_jordanLiftData`) -- and it is the
  Jordan content: the double cover `t ↦ γc (2t)` has
  winding `2` at `0` (`winding_doubleCover`), and the
  reversed circle, which does satisfy strip injectivity,
  has winding `-1` at `0` (`winding_reversedCircle`), so
  neither injectivity alone nor a winding-1 point alone
  gives the sign pattern.  Given the dichotomy,
  `windingRho γ Z = sign(winding) * dist(Z, range γ)` is
  continuous (`continuous_windingRho`), vanishes exactly
  on the curve (`windingRho_eq_zero_iff`), and has the
  exact winding signs (`winding_eq_one_of_windingRho_pos`,
  `winding_eq_zero_of_windingRho_neg`).  A winding-1 point
  is exactly a point with `ρ > 0`
  (`exists_windingRho_pos_iff`).
* `α` is constructible from a winding-1 point, but not by
  Tietze alone.  On the curve, `paramPhase γ` is well
  defined by strip injectivity plus periodicity
  (`paramPhase_apply`) and continuous
  (`continuousOn_paramPhase_range`, quotient from the
  compact parameter interval).  Tietze extends the
  `ℂ`-valued phase to the whole plane
  (`exists_complex_extension_paramPhase`), and nonvanishing
  on `{ρ ≤ 0}` is the exact obstruction for that route
  (`alphaExtension_iff_exists_nonvanishing_extension`).
  The bearing correction removes it: given `Z₀` of winding
  `1`, `bearing (· - Z₀)` is continuous on `{ρ ≤ 0}` and
  has the same degree along the curve as the calibrated
  phase, so the ratio lifts to a real phase on the curve,
  Tietze extends that, and calibration is exact pointwise
  (`alphaExtension_of_winding_one`).  Conversely no
  calibrated phase exists on the whole plane
  (`not_exists_alpha_univ`, degree against contraction),
  and with no winding-1 point `{ρ ≤ 0}` is everything, so
  a winding-1 point is also necessary, with no dichotomy
  needed (`alphaExtension_iff_exists_winding_one`).  `α`
  is not Schoenflies-strength.

The narrowed remainder is exact: given curve hypotheses
and the dichotomy, `ChartData` is equivalent to
`RemainingLiftData` -- the `α` extension plus the `χ`/`ψ`
lifts with `gap_norm`/`agree_norm`, with `ρ` now the
constructed `windingRho` (`chartData_iff_remainingLiftData`).
`α` stays paired with `χ` there: a constructed `α` alone
does not a priori give a `χ` lift for that fixed `α`.
The remaining Jordan content is the two argument lifts;
`χ` in particular carries the dichotomy inside it.

Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.RhoAlphaConstruction
open Set Real Mirror AlignedIncidence ChartBundle PolygonChart Topology Filter
open scoped unitInterval

variable {γ : ℝ → ℂ}

/-- The winding dichotomy: winding is `0` or `1` at every
point off the curve.  This is the Jordan content of the
signed test `ρ`; it is necessary for the chart bundle and,
with the construction below, sufficient for `ρ`. -/
def WindingDichotomy (γ : ℝ → ℂ) : Prop :=
  ∀ Z ∉ range γ, winding γ Z = 0 ∨ winding γ Z = 1

open Classical in
/-- Sign-by-winding distance: `+dist` to the curve where
the winding is `1`, `-dist` elsewhere.  On the curve the
distance is `0`, so the junk winding value there is
irrelevant. -/
def windingRho (γ : ℝ → ℂ) (Z : ℂ) : ℝ :=
  (if winding γ Z = 1 then 1 else -1) * Metric.infDist Z (range γ)

open Classical in
/-- The calibrated phase on the curve, extended by `1`
off the curve.  Well-definedness on the curve is strip
injectivity plus periodicity. -/
def paramPhase (γ : ℝ → ℂ) (Z : ℂ) : Circle :=
  if h : Z ∈ range γ then Circle.exp (2 * π * h.choose) else 1

/-- The `α` extension problem, isolated: a calibrated
phase continuous on the nonpositive side of the
constructed `ρ`. -/
def AlphaExtension (γ : ℝ → ℂ) : Prop :=
  ∃ α : ℂ → Circle, ContinuousOn α {Z | windingRho γ Z ≤ 0} ∧
    ∀ t, α (γ t) = Circle.exp (2 * π * t)

/-- What remains of `JordanLiftData` after `ρ` is
constructed: the `α` extension and the two lifts with
their normalizations. -/
structure RemainingLiftData (γ : ℝ → ℂ) where
  α : ℂ → Circle
  αcont : ContinuousOn α {Z | windingRho γ Z ≤ 0}
  param : ∀ t, α (γ t) = Circle.exp (2 * π * t)
  χ : ℂ → ℂ → ℝ
  χcont : ContinuousOn (Function.uncurry χ)
    {u | windingRho γ u.1 ≤ 0 ∧ u.2 ∈ range γ ∧ u.1 ≠ u.2}
  χlift : ∀ X, windingRho γ X ≤ 0 → ∀ s, X ≠ γ s →
    Circle.exp (2 * π * χ X (γ s)) = bearing (γ s - X) / α X
  gap_norm : ∃ u v, u < v ∧ v < u + 1 ∧
    χ (γ u) (γ v) - χ (γ v) (γ u) + 1 / 2 ∈ Ioo 0 1
  ψ : ℂ → ℂ → ℝ
  ψcont : ContinuousOn (Function.uncurry ψ)
    {u | u.1 ∈ range γ ∧ 0 ≤ windingRho γ u.2 ∧ u.1 ≠ u.2}
  ψlift : ∀ X ∈ range γ, ∀ Z, 0 ≤ windingRho γ Z → X ≠ Z →
    Circle.exp (2 * π * ψ X Z) = bearing (Z - X) / α X
  agree_norm : ∃ u v, u < v ∧ v < u + 1 ∧
    ψ (γ u) (γ v) = χ (γ u) (γ v)

section CurveHypotheses
variable (hcont : Continuous γ) (hper : Function.Periodic γ 1)
  (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)

include hcont hper hinj in
/-- Integer-period invariance of the curve. -/
theorem periodic_int (x : ℝ) (j : ℤ) : γ (x + j) = γ x := by
  have h := hper.sub_zsmul_eq (x := x + j) j
  simpa using h.symm

include hcont hper hinj in
/-- Equal curve points differ by an integer parameter. -/
theorem exists_int_sub_of_apply_eq {u v : ℝ} (h : γ u = γ v) :
    ∃ n : ℤ, v = u + n := by
  refine ⟨⌊v - u⌋, ?_⟩
  by_contra hne
  have hfrac : Int.fract (v - u) ≠ 0 := by
    intro hf
    apply hne
    have := Int.fract_add_floor (v - u)
    rw [hf] at this
    linarith
  have hpos : 0 < Int.fract (v - u) :=
    lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hfrac)
  have hlt : Int.fract (v - u) < 1 := Int.fract_lt_one _
  apply hinj u (u + Int.fract (v - u)) (by linarith) (by linarith)
  have h1 : γ (u + Int.fract (v - u)) = γ v := by
    have heq : u + Int.fract (v - u) = v - ⌊v - u⌋ := by
      have := Int.fract_add_floor (v - u)
      linarith
    rw [heq, show v - (⌊v - u⌋ : ℝ) = v + (-⌊v - u⌋ : ℤ) by
      push_cast; ring]
    exact periodic_int hcont hper hinj v (-⌊v - u⌋)
  rw [h1]
  exact h

include hcont hper hinj in
/-- The range of a periodic continuous curve is compact,
hence closed. -/
theorem isCompact_range : IsCompact (range γ) := by
  have hrange : range γ = γ '' Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      have heq : Int.fract t = t - ⌊t⌋ := by
        have := Int.fract_add_floor t
        linarith
      rw [heq, show t - (⌊t⌋ : ℝ) = t + (-⌊t⌋ : ℤ) by push_cast; ring]
      exact periodic_int hcont hper hinj t (-⌊t⌋)
    · rintro _ ⟨t, _, rfl⟩
      exact ⟨t, rfl⟩
  rw [hrange]
  exact isCompact_Icc.image hcont

include hcont hper hinj in
theorem isClosed_range : IsClosed (range γ) :=
  (isCompact_range hcont hper hinj).isClosed

include hcont hper hinj in
/-- Winding is continuous on the complement of the curve:
argument change depends continuously on the base point
as long as the path stays clear. -/
theorem continuousOn_winding_compl :
    ContinuousOn (winding γ) (range γ)ᶜ := by
  have hchange : Continuous fun Z : ((range γ)ᶜ : Set ℂ) =>
      change (fun s : I => γ s - (Z : ℂ)) := by
    apply change_cont (f := fun p : ((range γ)ᶜ : Set ℂ) × I => γ p.2 - (p.1 : ℂ))
    · exact (hcont.comp (continuous_subtype_val.comp continuous_snd)).sub
        (continuous_subtype_val.comp continuous_fst)
    · rintro ⟨Z, s⟩
      exact sub_ne_zero.mpr (fun h => Z.2 ⟨s, by simpa using h⟩)
  have : Continuous fun Z : ((range γ)ᶜ : Set ℂ) => winding γ Z :=
    hchange.div_const _
  exact continuousOn_iff_continuous_restrict.mpr this

include hcont hper hinj in
/-- The calibrated phase on the curve takes the prescribed
values. -/
theorem paramPhase_apply (t : ℝ) :
    paramPhase γ (γ t) = Circle.exp (2 * π * t) := by
  unfold paramPhase
  rw [dif_pos ⟨t, rfl⟩]
  obtain ⟨n, hn⟩ := exists_int_sub_of_apply_eq hcont hper hinj
    (u := t) (v := (⟨t, rfl⟩ : γ t ∈ range γ).choose)
    (⟨t, rfl⟩ : γ t ∈ range γ).choose_spec.symm
  rw [hn]
  have : Circle.exp (2 * π * (t + n)) = Circle.exp (2 * π * t) := by
    rw [show 2 * π * (t + (n : ℝ)) = 2 * π * t + n * (2 * π) by
      push_cast; ring]
    rw [show (n : ℝ) * (2 * π) = 2 * π * n by ring, Circle.exp_add,
      Circle.exp_two_pi_mul_int, mul_one]
  exact this

include hcont hper hinj in
/-- A function on the curve whose pullback to the parameter
interval is continuous is continuous on the curve: the
parametrization from the compact interval is a quotient
map onto the curve. -/
theorem continuousOn_range_of_comp_I {β : Type*} [TopologicalSpace β]
    {F : ℂ → β} {g : I → β} (hg : Continuous g)
    (hFg : ∀ s : I, F (γ s) = g s) :
    ContinuousOn F (range γ) := by
  have hφcont : Continuous fun s : I => (⟨γ s, ⟨s, rfl⟩⟩ : range γ) :=
    Continuous.subtype_mk (hcont.comp continuous_subtype_val) _
  have hφsurj : Function.Surjective fun s : I => (⟨γ s, ⟨s, rfl⟩⟩ : range γ) := by
    rintro ⟨Z, t, rfl⟩
    refine ⟨⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    apply Subtype.ext
    show γ (Int.fract t) = γ t
    have heq : Int.fract t = t - ⌊t⌋ := by
      have := Int.fract_add_floor t
      linarith
    rw [heq, show t - (⌊t⌋ : ℝ) = t + (-⌊t⌋ : ℤ) by push_cast; ring]
    exact periodic_int hcont hper hinj t (-⌊t⌋)
  have hquot := IsQuotientMap.of_surjective_continuous hφsurj hφcont
  have hcomp : Continuous fun s : I => F (γ s) := by
    have heq : (fun s : I => F (γ s)) = g := funext hFg
    rw [heq]
    exact hg
  have hcont' : Continuous fun Z : range γ => F Z :=
    hquot.continuous_iff.mpr hcomp
  exact continuousOn_iff_continuous_restrict.mpr hcont'

include hcont hper hinj in
/-- The calibrated phase is continuous on the curve: the
parameter interval is compact and the phase composed with
the parametrization is `exp (2πt)`. -/
theorem continuousOn_paramPhase_range :
    ContinuousOn (paramPhase γ) (range γ) :=
  continuousOn_range_of_comp_I hcont hper hinj
    (Circle.exp.continuous.comp
      (continuous_const.mul continuous_subtype_val))
    (fun s => paramPhase_apply hcont hper hinj s)

end CurveHypotheses

section RhoConstruction
variable (hcont : Continuous γ) (hper : Function.Periodic γ 1)
  (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
  (hdich : WindingDichotomy γ)

include hcont hper hinj hdich in
theorem abs_windingRho (Z : ℂ) :
    |windingRho γ Z| = Metric.infDist Z (range γ) := by
  unfold windingRho
  rw [abs_mul, abs_of_nonneg Metric.infDist_nonneg]
  split <;> simp

include hcont hper hinj hdich in
theorem windingRho_eq_zero_iff (Z : ℂ) :
    windingRho γ Z = 0 ↔ Z ∈ range γ := by
  constructor
  · intro h
    by_contra hZ
    have hdist : 0 < Metric.infDist Z (range γ) := by
      exact (Metric.infDist_pos_iff_notMem_closure
        (s := range γ) ⟨γ 0, 0, rfl⟩).mp
        (fun hmem => hZ ((isClosed_range hcont hper hinj).closure_subset hmem))
    unfold windingRho at h
    split at h <;> simp at h <;> linarith
  · rintro ⟨t, rfl⟩
    unfold windingRho
    rw [Metric.infDist_zero_of_mem (s := range γ) (x := γ t) ⟨t, rfl⟩, mul_zero]

include hcont hper hinj hdich in
theorem winding_eq_one_of_windingRho_pos {Z : ℂ}
    (hZ : 0 < windingRho γ Z) : winding γ Z = 1 := by
  unfold windingRho at hZ
  split at hZ
  · assumption
  · have := Metric.infDist_nonneg (x := Z) (s := range γ)
    linarith

include hcont hper hinj hdich in
theorem winding_eq_zero_of_windingRho_neg {Z : ℂ}
    (hZ : windingRho γ Z < 0) : winding γ Z = 0 := by
  have hZrange : Z ∉ range γ := by
    intro hmem
    rw [(windingRho_eq_zero_iff hcont hper hinj hdich Z).mpr hmem] at hZ
    exact lt_irrefl 0 hZ
  rcases hdich Z hZrange with h | h
  · exact h
  · exfalso
    unfold windingRho at hZ
    rw [if_pos h] at hZ
    have := Metric.infDist_nonneg (x := Z) (s := range γ)
    linarith

include hcont hper hinj hdich in
theorem windingRho_pos_of_winding_eq_one {Z : ℂ} (hZ : Z ∉ range γ)
    (hw : winding γ Z = 1) : 0 < windingRho γ Z := by
  unfold windingRho
  rw [if_pos hw, one_mul]
  exact (Metric.infDist_pos_iff_notMem_closure
    (s := range γ) ⟨γ 0, 0, rfl⟩).mp
    (fun hmem => hZ ((isClosed_range hcont hper hinj).closure_subset hmem))

include hcont hper hinj hdich in
theorem windingRho_neg_of_winding_eq_zero {Z : ℂ} (hZ : Z ∉ range γ)
    (hw : winding γ Z = 0) : windingRho γ Z < 0 := by
  unfold windingRho
  rw [if_neg (by rw [hw]; norm_num)]
  have hdist : 0 < Metric.infDist Z (range γ) := by
    exact (Metric.infDist_pos_iff_notMem_closure
      (s := range γ) ⟨γ 0, 0, rfl⟩).mp
      (fun hmem => hZ ((isClosed_range hcont hper hinj).closure_subset hmem))
  linarith

include hcont hper hinj hdich in
/-- A winding-1 point is exactly a point where the
constructed `ρ` is positive. -/
theorem exists_windingRho_pos_iff :
    (∃ Z, 0 < windingRho γ Z) ↔ ∃ Z ∉ range γ, winding γ Z = 1 := by
  constructor
  · rintro ⟨Z, hZ⟩
    exact ⟨Z, fun hmem => by
      rw [(windingRho_eq_zero_iff hcont hper hinj hdich Z).mpr hmem] at hZ
      exact lt_irrefl 0 hZ, winding_eq_one_of_windingRho_pos hcont hper hinj hdich hZ⟩
  · rintro ⟨Z, hZ, hw⟩
    exact ⟨Z, windingRho_pos_of_winding_eq_one hcont hper hinj hdich hZ hw⟩

include hcont hper hinj hdich in
/-- The constructed signed test is continuous.  At curve
points this is the squeeze `|ρ| = dist`; off the curve
the winding, hence the sign, is locally constant because
winding is continuous and integer-valued there. -/
theorem continuous_windingRho : Continuous (windingRho γ) := by
  rw [continuous_iff_continuousAt]
  intro Z₀
  have hdistcont : Continuous fun Z => Metric.infDist Z (range γ) :=
    (Metric.lipschitz_infDist_pt _).continuous
  by_cases hZ₀ : Z₀ ∈ range γ
  · have h0 : windingRho γ Z₀ = 0 :=
      (windingRho_eq_zero_iff hcont hper hinj hdich Z₀).mpr hZ₀
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun Z => Metric.infDist Z (range γ)) (fun Z => ?_) ?_
    · rw [Real.norm_eq_abs, abs_windingRho hcont hper hinj hdich]
    · have hlim := hdistcont.tendsto Z₀
      rwa [Metric.infDist_zero_of_mem hZ₀] at hlim
  · -- Off the curve the sign is locally constant.
    have hopen : IsOpen (range γ)ᶜ := (isClosed_range hcont hper hinj).isOpen_compl
    have hwindAt : ContinuousAt (winding γ) Z₀ :=
      (continuousOn_winding_compl hcont hper hinj).continuousAt
        (hopen.mem_nhds hZ₀)
    have hev_range : ∀ᶠ Z in 𝓝 Z₀, Z ∉ range γ :=
      hopen.eventually_mem hZ₀
    have hev_close : ∀ᶠ Z in 𝓝 Z₀,
        dist (winding γ Z) (winding γ Z₀) < 1 / 2 :=
      hwindAt.eventually (Metric.ball_mem_nhds _ (by norm_num))
    have hev_sign : ∀ᶠ Z in 𝓝 Z₀,
        (if winding γ Z = 1 then (1 : ℝ) else -1) =
          if winding γ Z₀ = 1 then 1 else -1 := by
      filter_upwards [hev_range, hev_close] with Z hZ hclose
      rcases hdich Z hZ with h | h <;> rcases hdich Z₀ hZ₀ with h0 | h0 <;>
        simp [h, h0] at hclose ⊢ <;> norm_num at hclose
    have heq : (windingRho γ) =ᶠ[𝓝 Z₀]
        fun Z => (if winding γ Z₀ = 1 then (1 : ℝ) else -1) *
          Metric.infDist Z (range γ) := by
      filter_upwards [hev_sign] with Z hZ
      unfold windingRho
      rw [hZ]
    exact ContinuousAt.congr
      (continuousAt_const.mul hdistcont.continuousAt) heq.symm

end RhoConstruction

section Necessity

/-- The winding dichotomy is necessary for the chart
bundle: it is exactly the sign pattern of any signed test
in `JordanLiftData`. -/
theorem windingDichotomy_of_jordanLiftData (J : JordanLiftData γ) :
    WindingDichotomy γ := by
  intro Z hZ
  have hρ : J.ρ Z ≠ 0 := fun h => hZ ((J.ρboundary Z).mp h)
  rcases lt_or_gt_of_ne hρ with h | h
  · exact Or.inl (J.wind_neg Z h)
  · exact Or.inr (J.wind_pos Z h)

theorem windingDichotomy_of_chartData (D : ChartData γ) :
    WindingDichotomy γ := by
  obtain ⟨J⟩ := chartData_iff_jordanLiftData.mp ⟨D⟩
  exact windingDichotomy_of_jordanLiftData J

end Necessity

section AlphaObstruction
variable (hcont : Continuous γ) (hper : Function.Periodic γ 1)
  (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)

private theorem bearing_coe_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    bearing z = ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩ := by
  apply Subtype.ext
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h
  simp only [Complex.ofReal_one, one_mul] at h
  show (bearing z : ℂ) = z
  unfold bearing
  rw [Circle.coe_exp]
  exact h

private theorem bearing_exp (θ : ℝ) :
    bearing (Circle.exp θ : ℂ) = Circle.exp θ := by
  rw [bearing_coe_of_norm_one (by simp)]
  rfl

include hcont hper hinj in
/-- Tietze extends the calibrated phase as a `ℂ`-valued
map to the whole plane.  What Tietze does not give is
nonvanishing off the curve; that is the exact remaining
obstruction, see
`alphaExtension_iff_exists_nonvanishing_extension`. -/
theorem exists_complex_extension_paramPhase :
    ∃ F : ℂ → ℂ, Continuous F ∧
      ∀ t, F (γ t) = (Circle.exp (2 * π * t) : ℂ) := by
  let f : C(range γ, ℂ) :=
    ⟨fun Z => (paramPhase γ Z : ℂ),
      continuous_subtype_val.comp
        (continuousOn_iff_continuous_restrict.mp
          (continuousOn_paramPhase_range hcont hper hinj))⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq
    (isClosed_range hcont hper hinj) f
  refine ⟨g, g.continuous, fun t => ?_⟩
  have h := ContinuousMap.ext_iff.mp hg ⟨γ t, ⟨t, rfl⟩⟩
  simp only [ContinuousMap.restrict_apply] at h
  rw [h]
  show (paramPhase γ (γ t) : ℂ) = _
  rw [paramPhase_apply hcont hper hinj]

include hcont hper hinj in
/-- The `α` extension problem is exactly a nonvanishing
`ℂ`-valued extension of the calibrated phase to the
nonpositive side.  Tietze supplies an extension to the
whole plane; its zeros on `{ρ ≤ 0}` are the obstruction,
and no Tietze argument removes them. -/
theorem alphaExtension_iff_exists_nonvanishing_extension :
    AlphaExtension γ ↔
      ∃ F : ℂ → ℂ, ContinuousOn F {Z | windingRho γ Z ≤ 0} ∧
        (∀ t, F (γ t) = (Circle.exp (2 * π * t) : ℂ)) ∧
        ∀ Z, windingRho γ Z ≤ 0 → F Z ≠ 0 := by
  constructor
  · rintro ⟨α, hαcont, hαparam⟩
    refine ⟨fun Z => (α Z : ℂ),
      continuous_subtype_val.comp_continuousOn hαcont,
      fun t => by show ((α (γ t) : Circle) : ℂ) = _; rw [hαparam],
      fun Z _ hZ => ?_⟩
    have : ‖(α Z : ℂ)‖ = 1 := by simp
    simp only [] at hZ
    rw [hZ] at this
    simp at this
  · rintro ⟨F, hFcont, hFparam, hFne⟩
    refine ⟨fun Z => bearing (F Z), ?_, fun t => ?_⟩
    · rw [continuousOn_iff_continuous_restrict]
      apply continuous_bearing
      · exact continuousOn_iff_continuous_restrict.mp hFcont
      · intro Z
        exact hFne Z Z.2
    · show bearing (F (γ t)) = Circle.exp (2 * π * t)
      rw [hFparam t, bearing_exp]

include hcont hper hinj in
/-- A nonzero degree on the parameter circle cannot extend across the
plane. Contract the curve and use invariance of integer argument change. -/
theorem not_exists_alpha_degree {m : ℤ} (hm : m ≠ 0) :
    ¬ ∃ α : ℂ → Circle, Continuous α ∧
      ∀ t, α (γ t) = Circle.exp (2 * π * ((m : ℝ) * t)) := by
  rintro ⟨α, hαcont, hαparam⟩
  set D : I → ℝ := fun s =>
    change (fun t : I => (α ((s : ℝ) • γ t) : ℂ)) with hD
  have hDcont : Continuous D := by
    apply change_cont
      (f := fun p : I × I => (α ((p.1 : ℝ) • γ p.2) : ℂ))
    · exact continuous_subtype_val.comp
        (hαcont.comp ((continuous_subtype_val.comp continuous_fst).smul
          (hcont.comp (continuous_subtype_val.comp continuous_snd))))
    · intro p
      simp
  have hDint : ∀ s : I, ∃ n : ℤ, D s = n * (2 * π) := by
    intro s
    apply change_loop_int
    · refine ⟨?_, fun t => by simp⟩
      exact continuous_subtype_val.comp
        (hαcont.comp (continuous_const.smul
          (hcont.comp continuous_subtype_val)))
    · show (α ((s : ℝ) • γ ((1 : I) : ℝ)) : ℂ) =
        (α ((s : ℝ) • γ ((0 : I) : ℝ)) : ℂ)
      have hγ : γ (1 : ℝ) = γ 0 := by
        have := hper 0
        simpa using this
      change (α ((s : ℝ) • γ (1 : ℝ)) : ℂ) =
        (α ((s : ℝ) • γ (0 : ℝ)) : ℂ)
      rw [hγ]
  have hD0 : D 0 = 0 := by
    show change (fun t : I => (α (((0 : I) : ℝ) • γ t) : ℂ)) = 0
    show change (fun t : I => (α ((0 : ℝ) • γ t) : ℂ)) = 0
    simp only [zero_smul]
    exact change_const _
  have hD1 : D 1 = 2 * π * m := by
    have hreads : Reads (fun t : I => (α (((1 : I) : ℝ) • γ t) : ℂ))
        (fun t => 2 * π * ((m : ℝ) * (t : ℝ))) := by
      refine ⟨by fun_prop, fun t => ?_⟩
      have hb : bearing ((α (((1 : I) : ℝ) • γ t) : Circle) : ℂ) =
          α (γ (t : ℝ)) := by
        rw [show ((1 : I) : ℝ) • γ (t : ℝ) = γ (t : ℝ) by simp]
        simpa using bearing_coe_of_norm_one
          (z := ((α (γ (t : ℝ)) : Circle) : ℂ)) (by simp)
      exact (hαparam (t : ℝ)).symm.trans hb.symm
    show change (fun t : I => (α (((1 : I) : ℝ) • γ t) : ℂ)) = _
    rw [hreads.eval]
    simp
  have he := int_const_of_preconnected isPreconnected_univ
    ((hDcont.div_const (2 * π)).continuousOn)
    (fun s _ => by
      obtain ⟨n, hn⟩ := hDint s
      exact ⟨n, by rw [hn]; field_simp⟩)
    (mem_univ (1 : I)) (mem_univ (0 : I))
  rw [hD1, hD0, zero_div, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ)*π ≠ 0)] at he
  exact hm (by exact_mod_cast he)

include hcont hper hinj in
/-- Degree one is the calibration used in the chart. -/
theorem not_exists_alpha_univ :
    ¬ ∃ α : ℂ → Circle, Continuous α ∧
      ∀ t, α (γ t) = Circle.exp (2 * π * t) := by
  simpa using not_exists_alpha_degree hcont hper hinj (m := 1) one_ne_zero

include hcont hper hinj in
/-- With no winding-1 point, the nonpositive side of the
constructed `ρ` is the whole plane, so no `α` extension
exists: a winding-1 point is necessary for `α`.  No
dichotomy is needed. -/
theorem not_alphaExtension_of_no_winding_one
    (hno : ∀ Z ∉ range γ, winding γ Z ≠ 1) :
    ¬ AlphaExtension γ := by
  rintro ⟨α, hαcont, hαparam⟩
  apply not_exists_alpha_univ hcont hper hinj
  refine ⟨α, ?_, hαparam⟩
  rw [continuous_iff_continuousOn_univ]
  apply hαcont.mono
  intro Z _
  show windingRho γ Z ≤ 0
  by_cases hZ : Z ∈ range γ
  · obtain ⟨t, rfl⟩ := hZ
    unfold windingRho
    rw [Metric.infDist_zero_of_mem (s := range γ) (x := γ t) ⟨t, rfl⟩,
      mul_zero]
  · unfold windingRho
    rw [if_neg (hno Z hZ)]
    have := Metric.infDist_nonneg (x := Z) (s := range γ)
    linarith

include hcont hper hinj in
/-- The difference between the parameter phase of matching degree and
the bearing from the puncture extends as a real function to the plane.
Keeping this real correction lets us construct the exterior angle anchors. -/
theorem bearingCorrection_degree {Z₀ : ℂ} (hZ₀ : Z₀ ∉ range γ) {m : ℤ}
    (hw : winding γ Z₀ = (m : ℝ)) :
    ∃ g : ℂ → ℝ, Continuous g ∧ ∀ t, bearing (γ t - Z₀) * Circle.exp (2 * π * g (γ t))
      = Circle.exp (2 * π * ((m : ℝ) * t)) := by
  classical
  -- Argument lift of `γ - Z₀` over one period.
  have hclear : Clear (fun s : I => γ s - Z₀) :=
    ⟨(hcont.comp continuous_subtype_val).sub continuous_const,
      fun s => sub_ne_zero.mpr (fun h => hZ₀ ⟨s, by simpa using h⟩)⟩
  obtain ⟨ℓ, hℓ⟩ := hclear.lift
  have hℓdiff : ℓ 1 - ℓ 0 = (m : ℝ) * (2 * π) := by
    rw [← hℓ.eval]
    exact (div_eq_iff (by positivity : (2 : ℝ) * π ≠ 0)).mp hw
  set θI : I → ℝ := fun s => (m : ℝ) * s - ℓ s / (2 * π) with hθI
  have hθIcont : Continuous θI :=
    (continuous_const.mul continuous_subtype_val).sub (hℓ.1.div_const _)
  have hθI01 : θI 1 = θI 0 := by
    show (m : ℝ) * 1 - ℓ 1 / (2 * π) = (m : ℝ) * 0 - ℓ 0 / (2 * π)
    have hπ : (2 : ℝ) * π ≠ 0 := by positivity
    field_simp
    linarith
  -- Descend to the curve via the fractional parameter.
  set Θ : ℂ → ℝ := fun Z =>
    if h : Z ∈ range γ then
      θI ⟨Int.fract h.choose, Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩
    else 0 with hΘ
  have hΘγ : ∀ s : I, Θ (γ s) = θI s := by
    intro s
    have hmem : γ (s : ℝ) ∈ range γ := ⟨s, rfl⟩
    have hchoose : γ hmem.choose = γ (s : ℝ) := hmem.choose_spec
    have hγfract : γ (Int.fract hmem.choose) = γ (s : ℝ) := by
      have heq : Int.fract hmem.choose = hmem.choose - ⌊hmem.choose⌋ := by
        have := Int.fract_add_floor hmem.choose
        linarith
      rw [heq, show hmem.choose - (⌊hmem.choose⌋ : ℝ) =
          hmem.choose + (-⌊hmem.choose⌋ : ℤ) by push_cast; ring,
        periodic_int hcont hper hinj _ _, hchoose]
    show Θ (γ (s : ℝ)) = θI s
    rw [hΘ]
    show (if h : γ (s : ℝ) ∈ range γ then
      θI ⟨Int.fract h.choose, Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩ else 0) = θI s
    rw [dif_pos hmem]
    by_cases hs1 : (s : ℝ) = 1
    · have hfract : Int.fract hmem.choose = 0 := by
        by_contra hf
        have hpos : 0 < Int.fract hmem.choose :=
          lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hf)
        have hγ0 : γ (0 : ℝ) = γ (Int.fract hmem.choose) := by
          rw [hγfract, hs1]
          have := hper 0
          simpa using this.symm
        exact hinj 0 (Int.fract hmem.choose) hpos
          (by have := Int.fract_lt_one hmem.choose; linarith) hγ0
      have hsI : s = 1 := Subtype.ext hs1
      have hθ0 : θI ⟨Int.fract hmem.choose, Int.fract_nonneg _,
          (Int.fract_lt_one _).le⟩ = θI 0 :=
        congrArg θI (Subtype.ext hfract)
      rw [hθ0, ← hθI01, hsI]
    · have hslt : (s : ℝ) < 1 :=
        lt_of_le_of_ne s.2.2 hs1
      have hfs : Int.fract hmem.choose = (s : ℝ) := by
        rcases eq_or_ne (Int.fract hmem.choose) (s : ℝ) with hfs | hf
        · exact hfs
        exfalso
        rcases lt_or_gt_of_ne hf with h | h
        · exact hinj (Int.fract hmem.choose) (s : ℝ) h
            (by have h1 := Int.fract_nonneg hmem.choose; linarith) hγfract
        · exact hinj (s : ℝ) (Int.fract hmem.choose) h
            (by have h1 := Int.fract_lt_one hmem.choose
                linarith [s.2.1]) hγfract.symm
      congr 1
      apply Subtype.ext
      exact hfs
  have hΘcont : ContinuousOn Θ (range γ) :=
    continuousOn_range_of_comp_I hcont hper hinj hθIcont hΘγ
  -- Tietze extends the real phase to the plane.
  let f : C(range γ, ℝ) :=
    ⟨fun Z => Θ Z, continuousOn_iff_continuous_restrict.mp hΘcont⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq
    (isClosed_range hcont hper hinj) f
  have hgγ : ∀ t, g (γ t) = Θ (γ t) := by
    intro t
    have h := ContinuousMap.ext_iff.mp hg ⟨γ t, ⟨t, rfl⟩⟩
    simpa using h
  refine ⟨g, g.continuous, fun t => ?_⟩
  -- Reduce to the fractional parameter.
  have hγfract : γ (Int.fract t) = γ t := by
    have heq : Int.fract t = t - ⌊t⌋ := by
      have := Int.fract_add_floor t
      linarith
    rw [heq, show t - (⌊t⌋ : ℝ) = t + (-⌊t⌋ : ℤ) by push_cast; ring]
    exact periodic_int hcont hper hinj t (-⌊t⌋)
  have hΘt : Θ (γ t) =
      (m : ℝ) * Int.fract t - ℓ ⟨Int.fract t, Int.fract_nonneg t,
        (Int.fract_lt_one t).le⟩ / (2 * π) := by
    have h := hΘγ ⟨Int.fract t, Int.fract_nonneg t,
      (Int.fract_lt_one t).le⟩
    rw [show γ ((⟨Int.fract t, Int.fract_nonneg t,
        (Int.fract_lt_one t).le⟩ : I) : ℝ) = γ t from hγfract] at h
    exact h
  show bearing (γ t - Z₀) * Circle.exp (2 * π * g (γ t)) =
    Circle.exp (2 * π * ((m : ℝ) * t))
  rw [hgγ, hΘt]
  have hℓexp : Circle.exp
      (ℓ ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩) =
      bearing (γ t - Z₀) := by
    have h := hℓ.2 ⟨Int.fract t, Int.fract_nonneg t,
      (Int.fract_lt_one t).le⟩
    change Circle.exp _ = bearing (γ (Int.fract t) - Z₀) at h
    rw [hγfract] at h
    exact h
  have he : 2 * π * ((m : ℝ) * Int.fract t -
      ℓ ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ / (2 * π)) =
      2 * π * ((m : ℝ) * t) - (ℓ ⟨Int.fract t, Int.fract_nonneg t,
        (Int.fract_lt_one t).le⟩ + ((m * ⌊t⌋ : ℤ) : ℝ) * (2 * π)) := by
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0), Int.cast_mul]
    have hf : Int.fract t = t - ⌊t⌋ := by
      have := Int.fract_add_floor t
      linarith
    linear_combination 2 * π * (m : ℝ) * hf
  rw [he, Circle.exp_sub, Circle.exp_add, hℓexp, Circle.exp_int_mul_two_pi,
    mul_one, mul_div_cancel]

include hcont hper hinj in
theorem bearingCorrection {Z₀ : ℂ} (hZ₀ : Z₀ ∉ range γ)
    (hw : winding γ Z₀ = 1) :
    ∃ g : ℂ → ℝ, Continuous g ∧ ∀ t, bearing (γ t - Z₀) * Circle.exp (2 * π * g (γ t))
      = Circle.exp (2 * π * t) := by
  simpa using bearingCorrection_degree hcont hper hinj hZ₀ (m := 1) (by simpa using hw)

include hcont hper hinj in
theorem bearingLift_of_winding_zero {Z₀ : ℂ} (hZ₀ : Z₀ ∉ range γ)
    (hw : winding γ Z₀ = 0) :
    ∃ g : ℂ → ℝ, Continuous g ∧ ∀ t, Circle.exp (2 * π * g (γ t)) = bearing (γ t - Z₀) := by
  obtain ⟨g, cg, hg⟩ := bearingCorrection_degree hcont hper hinj hZ₀ (m := 0)
    (by simpa using hw)
  refine ⟨fun Z => -g Z, cg.neg, fun t => ?_⟩
  have h : bearing (γ t - Z₀) * Circle.exp (2 * π * g (γ t)) = 1 := by simpa using hg t
  rw [mul_neg, Circle.exp_neg]
  exact (eq_inv_of_mul_eq_one_left h).symm

include hcont hper hinj in
theorem alphaOnComplement_of_winding {Z₀ : ℂ} (hZ₀ : Z₀ ∉ range γ)
    {m : ℤ} (hw : winding γ Z₀ = (m : ℝ)) :
    ∃ α : ℂ → Circle, ContinuousOn α {Z₀}ᶜ ∧
      ∀ t, α (γ t) = Circle.exp (2 * π * ((m : ℝ) * t)) := by
  obtain ⟨g, cg, hg⟩ := bearingCorrection_degree hcont hper hinj hZ₀ hw
  refine ⟨fun Z => bearing (Z - Z₀) * Circle.exp (2 * π * g Z), ?_, hg⟩
  rw [continuousOn_iff_continuous_restrict]
  apply Continuous.mul
  · apply continuous_bearing
    · exact continuous_subtype_val.sub continuous_const
    · exact fun Z => sub_ne_zero.mpr Z.2
  · exact Circle.exp.continuous.comp (continuous_const.mul (cg.comp continuous_subtype_val))

include hcont hper hinj in
theorem alphaOnComplement_of_winding_one {Z₀ : ℂ} (hZ₀ : Z₀ ∉ range γ)
    (hw : winding γ Z₀ = 1) :
    ∃ α : ℂ → Circle, ContinuousOn α {Z₀}ᶜ ∧ ∀ t, α (γ t) = Circle.exp (2 * π * t) := by
  simpa using alphaOnComplement_of_winding hcont hper hinj hZ₀ (m := 1) (by simpa using hw)

include hcont hper hinj in
/-- The calibrated extension restricts to the closed exterior. -/
theorem alphaExtension_of_winding_one {Z₀ : ℂ} (hZ₀ : Z₀ ∉ range γ)
    (hw : winding γ Z₀ = 1) : AlphaExtension γ := by
  obtain ⟨α, cα, hα⟩ := alphaOnComplement_of_winding_one hcont hper hinj hZ₀ hw
  refine ⟨α, cα.mono ?_, hα⟩
  intro Z hZ
  change windingRho γ Z ≤ 0 at hZ
  show Z ≠ Z₀
  rintro rfl
  have hpos : 0 < windingRho γ Z := by
    unfold windingRho
    rw [if_pos hw, one_mul]
    exact (Metric.infDist_pos_iff_notMem_closure
      (s := range γ) ⟨γ 0, 0, rfl⟩).mp
      (fun hmem => hZ₀ ((isClosed_range hcont hper hinj).closure_subset hmem))
  exact (not_le.mpr hpos) hZ

include hcont hper hinj in
/-- The `α` extension exists iff there is a winding-1
point.  `α` is not Schoenflies-strength and does not need
the dichotomy. -/
theorem alphaExtension_iff_exists_winding_one :
    AlphaExtension γ ↔ ∃ Z ∉ range γ, winding γ Z = 1 := by
  constructor
  · intro hα
    by_contra hno
    push_neg at hno
    exact not_alphaExtension_of_no_winding_one hcont hper hinj hno hα
  · rintro ⟨Z, hZ, hw⟩
    exact alphaExtension_of_winding_one hcont hper hinj hZ hw

end AlphaObstruction

section NarrowedEquivalence
variable (hcont : Continuous γ) (hper : Function.Periodic γ 1)
  (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
  (hdich : WindingDichotomy γ)

include hcont hper hinj hdich in
/-- The narrowed remainder is exact: given the curve
hypotheses and the winding dichotomy, `ChartData` is the
`α` extension plus the two lifts, with `ρ` constructed. -/
theorem chartData_iff_remainingLiftData :
    Nonempty (ChartData γ) ↔ Nonempty (RemainingLiftData γ) := by
  rw [chartData_iff_jordanLiftData]
  constructor
  · rintro ⟨J⟩
    -- The sign patterns of `J.ρ` and `windingRho γ` agree.
    have hsign : ∀ Z, (J.ρ Z ≤ 0 ↔ windingRho γ Z ≤ 0) ∧
        (0 ≤ J.ρ Z ↔ 0 ≤ windingRho γ Z) := by
      intro Z
      by_cases hZ : Z ∈ range γ
      · rw [(J.ρboundary Z).mpr hZ,
          (windingRho_eq_zero_iff hcont hper hinj hdich Z).mpr hZ]
        simp
      · have hJρ : J.ρ Z ≠ 0 := fun h => hZ ((J.ρboundary Z).mp h)
        have hwρ : windingRho γ Z ≠ 0 := fun h =>
          hZ ((windingRho_eq_zero_iff hcont hper hinj hdich Z).mp h)
        rcases lt_or_gt_of_ne hJρ with h | h
        · have hw : winding γ Z = 0 := J.wind_neg Z h
          have hneg := windingRho_neg_of_winding_eq_zero
            hcont hper hinj hdich hZ hw
          constructor <;> constructor <;> intro _ <;> linarith
        · have hw : winding γ Z = 1 := J.wind_pos Z h
          have hpos := windingRho_pos_of_winding_eq_one
            hcont hper hinj hdich hZ hw
          constructor <;> constructor <;> intro _ <;> linarith
    refine ⟨{
      α := J.α
      αcont := J.αcont.mono fun Z hZ => (hsign Z).1.mpr hZ
      param := J.param
      χ := J.χ
      χcont := J.χcont.mono fun u hu =>
        ⟨(hsign u.1).1.mpr hu.1, hu.2⟩
      χlift := fun X hX s hne =>
        J.χlift X ((hsign X).1.mpr hX) s hne
      gap_norm := J.gap_norm
      ψ := J.ψ
      ψcont := J.ψcont.mono fun u hu =>
        ⟨hu.1, (hsign u.2).2.mpr hu.2.1, hu.2.2⟩
      ψlift := fun X hX Z hZ hne =>
        J.ψlift X hX Z ((hsign Z).2.mpr hZ) hne
      agree_norm := J.agree_norm
    }⟩
  · rintro ⟨R⟩
    exact ⟨{
      cont := hcont
      periodic := hper
      inj := hinj
      ρ := windingRho γ
      ρcont := continuous_windingRho hcont hper hinj hdich
      ρboundary := windingRho_eq_zero_iff hcont hper hinj hdich
      wind_pos := fun Z hZ => winding_eq_one_of_windingRho_pos hcont hper hinj hdich hZ
      wind_neg := fun Z hZ =>
        winding_eq_zero_of_windingRho_neg hcont hper hinj hdich hZ
      α := R.α
      αcont := R.αcont
      param := R.param
      χ := R.χ
      χcont := R.χcont
      χlift := R.χlift
      gap_norm := R.gap_norm
      ψ := R.ψ
      ψcont := R.ψcont
      ψlift := R.ψlift
      agree_norm := R.agree_norm
    }⟩

end NarrowedEquivalence

section Counterexamples

open C4Realization in
/-- The double cover has winding `2` at `0`: without strip
injectivity the sign-by-winding formula has no sign to
assign, and the dichotomy fails. -/
theorem winding_doubleCover :
    winding (fun t => C4Realization.γc (2 * t)) 0 = 2 := by
  unfold winding
  have hreads : Reads (fun s : I => C4Realization.γc (2 * s) - 0)
      (fun s => 4 * π * (s : ℝ)) := by
    refine ⟨continuous_const.mul continuous_subtype_val, fun s => ?_⟩
    simp only [sub_zero]
    show Circle.exp (4 * π * (s : ℝ)) =
      bearing (C4Realization.γc (2 * (s : ℝ)))
    unfold C4Realization.γc
    rw [show 2 * π * (2 * (s : ℝ)) = 4 * π * (s : ℝ) by ring,
      bearing_exp]
  rw [hreads.eval]
  simp
  field_simp
  ring

open C4Realization in
/-- The reversed circle satisfies strip injectivity but has
winding `-1` at `0`: injectivity alone does not give the
dichotomy, and orientation is part of the input. -/
theorem winding_reversedCircle :
    winding (fun t => C4Realization.γc (-t)) 0 = -1 ∧
      ∀ u v : ℝ, u < v → v < u + 1 →
        C4Realization.γc (-u) ≠ C4Realization.γc (-v) := by
  constructor
  · unfold winding
    have hreads : Reads (fun s : I => C4Realization.γc (-s) - 0)
        (fun s => -(2 * π * (s : ℝ))) := by
      refine ⟨(continuous_const.mul continuous_subtype_val).neg, fun s => ?_⟩
      simp only [sub_zero]
      show Circle.exp (-(2 * π * (s : ℝ))) =
        bearing (C4Realization.γc (-(s : ℝ)))
      unfold C4Realization.γc
      rw [show 2 * π * (-(s : ℝ)) = -(2 * π * (s : ℝ)) by ring,
        bearing_exp]
    rw [hreads.eval]
    simp
    field_simp
  · intro u v huv hv1 h
    have h' : Circle.exp (2 * π * (-u)) = Circle.exp (2 * π * (-v)) := by
      unfold C4Realization.γc at h
      exact Subtype.ext h
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.mp h'
    have hdiff : v - u = j := by
      have hπ : (2 : ℝ) * π ≠ 0 := by positivity
      apply mul_left_cancel₀ hπ
      linarith
    have hj0 : (0 : ℝ) < j := by rw [← hdiff]; linarith
    have hj1 : (j : ℝ) < 1 := by rw [← hdiff]; linarith
    have hj0' : 0 < j := by exact_mod_cast hj0
    have hj1' : j < 1 := by exact_mod_cast hj1
    omega

end Counterexamples

end SquarePeg.RhoAlphaConstruction
end
