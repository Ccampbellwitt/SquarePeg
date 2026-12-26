import SquarePeg.RhoAlphaConstruction

/-!
# χ/ψ lift existence and gap/agree redundancy

Forty-fourth pass (December 25).  Pass 43 reduced the chart
bundle, given curve hypotheses and the winding dichotomy,
to `RemainingLiftData`: the `α` extension plus the `χ`/`ψ`
lifts with the one-point normalizations `gap_norm` and
`agree_norm`, with `ρ = windingRho` constructed.  This pass
attacks the normalizations and the lift existence itself.

Pass criteria, stated in advance.  Close: `gap_norm` and
`agree_norm` are formalized as following from the lifts,
the `(α, χ)` pair implies the dichotomy, and
`RemainingLiftData` narrows to the two lifts alone; and/or
`χ`/`ψ` existence is constructed from winding hypotheses.
Kill: `gap_norm`/`agree_norm` are independent of the lifts
(countermodel by modifying a lift), or lift existence is
equivalent to the full Jordan input with the obstruction
exact.  Conditional: an exact named remainder.

Verdict: the redundancy half closes, with a correction in
each direction, and lift existence is isolated exactly.
`gap_norm` is derivable for a *given* `χ`, with no
normalization at all: the gap defect
`χ (γ u) (γ v) - χ (γ v) (γ u) + 1/2 - (v - u)` is a
continuous integer on the strip, hence a constant `n`
(`gap_defect_int`), and evaluating at the swapped strip
pair `(1/2, 1)` against `(0, 1/2)` gives `-n` by
periodicity, so `n = 0` and the exact gap formula
`χ (γ u) (γ v) - χ (γ v) (γ u) + 1/2 = v - u` holds for
every lift (`gap_eq`).  `agree_norm` is *not* derivable
for a given `ψ`: `ψ + 1` satisfies the same continuity and
lift fields and violates agreement at every curve pair
(`agreeNorm_not_of_psi_add_one`, on the unit-circle bundle).
But it is redundant for existence: the agree defect
`ψ - χ` is a constant integer `n` on the strip
(`agree_defect_const`), and shifting `ψ` by `-n` makes
agreement exact.  Hence `RemainingLiftData` is exactly
`TwoLifts` -- `α` paired with the two lifts, no
normalizations (`nonempty_remainingLiftData_iff_twoLifts`).

Two further pass-43 hypotheses turn out to be removable.
`windingRho` is continuous and vanishes exactly on the
curve under the curve hypotheses alone, with no dichotomy:
off the curve the winding is a locally constant integer, so
the sign is locally constant whether or not the integer is
`0` or `1` (`continuous_windingRho`,
`windingRho_eq_zero_iff`).  And the dichotomy is a
*consequence* of the lifts, not an input: for `X` off the
curve, a `χ` lift at `X` forces `winding γ X = 0` by the
`s`-loop `χ (X, γ s)` (`winding_eq_zero_of_chi_at`), so
where the winding is not `1` -- exactly where
`windingRho ≤ 0` and `χ` is defined -- it is `0`
(`windingDichotomy_of_twoLifts`).  Dually a `ψ` lift at a
fixed `Z` off the curve forces `winding γ Z = 1`
(`winding_eq_one_of_psi_at`), so the sign domains of the
two lifts are maximal: neither lift extends across the
curve to the other sign region.  Assembling, given only
the curve hypotheses, `ChartData` is exactly `TwoLifts`
(`chartData_iff_twoLifts`); the dichotomy hypothesis of
pass 43 is discharged by the lifts themselves.

What remains open is lift existence itself: given an `α`
extension (constructed in pass 43 from a winding-1 point),
constructing `χ` on `{windingRho ≤ 0} × range γ` off the
diagonal and `ψ` on `range γ × {windingRho ≥ 0}` off the
diagonal.  The exact obstruction is monodromy: the
circle-valued maps being lifted must have degree zero on
every loop in their domains.  The loop arguments above
settle the loops dichotomy controls (fixed exterior `X`,
`Y` traversing the curve; fixed interior `Z`, `u`
traversing), but three degree identities are not forced
by dichotomy plus `α`: the chord loop
`u ↦ (γ u, γ (u + δ))` needs
`deg bearing (γ (u + δ) - γ u) = 1` (elementary arguments
give constancy in `δ` and oddness, not the value `1`);
an exterior `X`-loop with `Y` fixed needs winding of the
loop around the boundary point `Y` to equal its winding
around an interior point; and an interior `Z`-loop with
`u` fixed needs winding around the boundary point `γ u`
to vanish.  These are filling statements -- the curve
bounds a disk in `{windingRho ≥ 0}` -- i.e.
Jordan/Schoenflies content, and sufficiency additionally
needs covering-lift theory on domains whose local
path-connectedness dichotomy does not supply.  The
pairing also matters: `χ` for one calibrated `α` does not
a priori give `χ` for another, since transferring needs a
lift of the ratio of the two phases on the exterior.
Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.LiftRedundancy
open Set Real Mirror AlignedIncidence ChartBundle PolygonChart
  RhoAlphaConstruction Topology Filter
open scoped unitInterval

variable {γ : ℝ → ℂ}

/-- The gap normalization as a standalone predicate on a
candidate exterior lift. -/
def GapNorm (γ : ℝ → ℂ) (χ : ℂ → ℂ → ℝ) : Prop :=
  ∃ u v, u < v ∧ v < u + 1 ∧
    χ (γ u) (γ v) - χ (γ v) (γ u) + 1 / 2 ∈ Ioo 0 1

/-- The agreement normalization as a standalone predicate
on candidate lifts. -/
def AgreeNorm (γ : ℝ → ℂ) (χ ψ : ℂ → ℂ → ℝ) : Prop :=
  ∃ u v, u < v ∧ v < u + 1 ∧ ψ (γ u) (γ v) = χ (γ u) (γ v)

/-- What remains after both normalizations are removed:
the `α` extension paired with the two lifts, with
`ρ = windingRho` constructed. -/
structure TwoLifts (γ : ℝ → ℂ) where
  α : ℂ → Circle
  αcont : ContinuousOn α {Z | windingRho γ Z ≤ 0}
  param : ∀ t, α (γ t) = Circle.exp (2 * π * t)
  χ : ℂ → ℂ → ℝ
  χcont : ContinuousOn (Function.uncurry χ)
    {u | windingRho γ u.1 ≤ 0 ∧ u.2 ∈ range γ ∧ u.1 ≠ u.2}
  χlift : ∀ X, windingRho γ X ≤ 0 → ∀ s, X ≠ γ s →
    Circle.exp (2 * π * χ X (γ s)) = bearing (γ s - X) / α X
  ψ : ℂ → ℂ → ℝ
  ψcont : ContinuousOn (Function.uncurry ψ)
    {u | u.1 ∈ range γ ∧ 0 ≤ windingRho γ u.2 ∧ u.1 ≠ u.2}
  ψlift : ∀ X ∈ range γ, ∀ Z, 0 ≤ windingRho γ Z → X ≠ Z →
    Circle.exp (2 * π * ψ X Z) = bearing (Z - X) / α X

section RhoWithoutDichotomy
variable (hcont : Continuous γ) (hper : Function.Periodic γ 1)
  (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)

/-- The constructed signed test vanishes on the curve, with
no hypotheses at all. -/
theorem windingRho_apply_curve (t : ℝ) : windingRho γ (γ t) = 0 := by
  unfold windingRho
  rw [Metric.infDist_zero_of_mem (s := range γ) (x := γ t) ⟨t, rfl⟩,
    mul_zero]

include hcont hper hinj in
/-- `|windingRho|` is the distance to the curve, with no
dichotomy. -/
theorem abs_windingRho (Z : ℂ) :
    |windingRho γ Z| = Metric.infDist Z (range γ) := by
  unfold windingRho
  rw [abs_mul, abs_of_nonneg Metric.infDist_nonneg]
  split <;> simp

include hcont hper hinj in
/-- The constructed signed test vanishes exactly on the
curve, with no dichotomy. -/
theorem windingRho_eq_zero_iff (Z : ℂ) :
    windingRho γ Z = 0 ↔ Z ∈ range γ := by
  constructor
  · intro h
    by_contra hZ
    have hdist : 0 < Metric.infDist Z (range γ) :=
      (Metric.infDist_pos_iff_notMem_closure
        (s := range γ) ⟨γ 0, 0, rfl⟩).mp
        (fun hmem => hZ ((isClosed_range hcont hper hinj).closure_subset
          hmem))
    unfold windingRho at h
    split at h <;> simp at h <;> linarith
  · rintro ⟨t, rfl⟩
    exact windingRho_apply_curve t

include hcont hper hinj in
/-- The constructed signed test is continuous under the
curve hypotheses alone: off the curve the winding is a
locally constant integer, so the sign is locally constant
whether or not the integer is `0` or `1`.  The dichotomy
hypothesis of pass 43 was unnecessary here. -/
theorem continuous_windingRho : Continuous (windingRho γ) := by
  rw [continuous_iff_continuousAt]
  intro Z₀
  have hdistcont : Continuous fun Z => Metric.infDist Z (range γ) :=
    (Metric.lipschitz_infDist_pt _).continuous
  by_cases hZ₀ : Z₀ ∈ range γ
  · obtain ⟨t, rfl⟩ := hZ₀
    rw [ContinuousAt, windingRho_apply_curve]
    refine squeeze_zero_norm
      (a := fun Z => Metric.infDist Z (range γ)) (fun Z => ?_) ?_
    · rw [Real.norm_eq_abs, abs_windingRho hcont hper hinj]
    · have hlim := hdistcont.tendsto (γ t)
      rwa [Metric.infDist_zero_of_mem (s := range γ) (x := γ t)
        ⟨t, rfl⟩] at hlim
  · have hopen : IsOpen (range γ)ᶜ :=
      (isClosed_range hcont hper hinj).isOpen_compl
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
      obtain ⟨m, hm⟩ := winding_int hcont hper hZ
      obtain ⟨n, hn⟩ := winding_int hcont hper hZ₀
      have hmn : m = n := by
        rw [hm, hn, Real.dist_eq] at hclose
        rcases lt_trichotomy m n with h | h | h
        · have hle : (m : ℝ) + 1 ≤ n := by
            exact_mod_cast Int.add_one_le_of_lt h
          rw [abs_of_neg (by linarith)] at hclose
          linarith
        · exact h
        · have hle : (n : ℝ) + 1 ≤ m := by
            exact_mod_cast Int.add_one_le_of_lt h
          rw [abs_of_pos (by linarith)] at hclose
          linarith
      have hw : winding γ Z = winding γ Z₀ := by rw [hm, hn, hmn]
      rw [hw]
    have heq : (windingRho γ) =ᶠ[𝓝 Z₀]
        fun Z => (if winding γ Z₀ = 1 then (1 : ℝ) else -1) *
          Metric.infDist Z (range γ) := by
      filter_upwards [hev_sign] with Z hZ
      unfold windingRho
      rw [hZ]
    exact ContinuousAt.congr
      (continuousAt_const.mul hdistcont.continuousAt) heq.symm

end RhoWithoutDichotomy

section GapRedundancy
variable (L : TwoLifts γ)
  (hcont : Continuous γ) (hper : Function.Periodic γ 1)
  (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)

private theorem bearing_neg {z : ℂ} (hz : z ≠ 0) :
    bearing (-z) = Circle.exp π * bearing z := by
  apply Circle.ext
  have rad (u : ℂ) : (‖u‖ : ℂ) * (bearing u : ℂ) = u :=
    Complex.norm_mul_exp_arg_mul_I _
  have hneg : (bearing (-z) : ℂ) = -(bearing z : ℂ) := by
    apply mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
    rw [mul_neg, rad]
    simpa only [norm_neg] using rad (-z)
  rw [hneg, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I,
    neg_one_mul]

include hinj in
/-- The gap defect on the strip is integer-valued for any
exterior lift, with no normalization assumed. -/
theorem gap_defect_int {u v : ℝ} (h1 : u < v) (h2 : v < u + 1) :
    ∃ n : ℤ, L.χ (γ u) (γ v) - L.χ (γ v) (γ u) + 1 / 2
      - (v - u) = n := by
  have hne : γ u ≠ γ v := hinj u v h1 h2
  have e1 := L.χlift (γ u)
    (by rw [windingRho_apply_curve]) v hne
  have e2 := L.χlift (γ v)
    (by rw [windingRho_apply_curve]) u hne.symm
  have hflip : bearing (γ u - γ v)
      = Circle.exp π * bearing (γ v - γ u) := by
    rw [← neg_sub (γ v) (γ u), bearing_neg (sub_ne_zero.mpr hne.symm)]
  have hexp : Circle.exp
      (2 * π * (L.χ (γ u) (γ v) - L.χ (γ v) (γ u) + 1 / 2
        - (v - u))) = 1 := by
    rw [show (2 : ℝ) * π * (L.χ (γ u) (γ v) - L.χ (γ v) (γ u)
          + 1 / 2 - (v - u))
        = 2 * π * L.χ (γ u) (γ v) - 2 * π * L.χ (γ v) (γ u) + π
          - 2 * π * (v - u) by ring,
      Circle.exp_sub, Circle.exp_add, Circle.exp_sub, e1, e2, hflip,
      L.param, L.param,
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

include hcont hper hinj in
/-- The exact gap formula holds for *every* exterior lift:
the defect is a constant integer `n` on the strip, and the
swapped pair `(1/2, 1)` against `(0, 1/2)` evaluates it
to `-n` by periodicity, so `n = 0`.  `gap_norm` is
redundant outright, not merely up to a shift -- a constant
integer shift of `χ` does not change the gap, and no other
shift is available on the connected strip. -/
theorem gap_eq {u v : ℝ} (h1 : u < v) (h2 : v < u + 1) :
    L.χ (γ u) (γ v) - L.χ (γ v) (γ u) + 1 / 2 = v - u := by
  set F : ℝ × ℝ → ℝ := fun p =>
    L.χ (γ p.1) (γ p.2) - L.χ (γ p.2) (γ p.1) + 1 / 2
      - (p.2 - p.1) with hF
  have hcontF : ContinuousOn F
      {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} := by
    have hχ : ContinuousOn (fun p : ℝ × ℝ => L.χ (γ p.1) (γ p.2))
        {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} := by
      show ContinuousOn (Function.uncurry L.χ ∘
        fun p : ℝ × ℝ => (γ p.1, γ p.2)) _
      refine L.χcont.comp ?_ ?_
      · exact ((hcont.comp continuous_fst).prodMk
          (hcont.comp continuous_snd)).continuousOn
      · rintro ⟨a, b⟩ ⟨hab, hb⟩
        exact ⟨by rw [windingRho_apply_curve], ⟨b, rfl⟩,
          hinj a b hab hb⟩
    have hχ' : ContinuousOn (fun p : ℝ × ℝ => L.χ (γ p.2) (γ p.1))
        {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} := by
      show ContinuousOn (Function.uncurry L.χ ∘
        fun p : ℝ × ℝ => (γ p.2, γ p.1)) _
      refine L.χcont.comp ?_ ?_
      · exact ((hcont.comp continuous_snd).prodMk
          (hcont.comp continuous_fst)).continuousOn
      · rintro ⟨a, b⟩ ⟨hab, hb⟩
        exact ⟨by rw [windingRho_apply_curve], ⟨a, rfl⟩,
          (hinj a b hab hb).symm⟩
    exact ((hχ.sub hχ').add continuousOn_const).sub
      (continuousOn_snd.sub continuousOn_fst)
  have hint : ∀ p ∈ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1},
      ∃ n : ℤ, F p = n := by
    rintro ⟨a, b⟩ ⟨hab, hb⟩
    exact gap_defect_int L hinj hab hb
  have heq : ∀ p q : ℝ × ℝ,
      p ∈ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} →
      q ∈ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} → F p = F q :=
    fun p q hp hq =>
      int_const_of_preconnected isPreconnected_strip hcontF hint hp hq
  -- The swapped pair forces the constant to vanish.
  have hγ1 : γ 1 = γ 0 := by
    have := hper 0
    simpa using this
  have hswap : F (0, 1 / 2) + F (1 / 2, 1) = 0 := by
    simp only [hF]
    rw [hγ1]
    ring
  have hconst : F (0, 1 / 2) = F (1 / 2, 1) :=
    heq _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hzero : F (0, 1 / 2) = 0 := by linarith
  have hFuv : F (u, v) = 0 :=
    (heq _ _ ⟨h1, h2⟩ ⟨by norm_num, by norm_num⟩).trans hzero
  simp only [hF] at hFuv
  linarith

include hcont hper hinj in
/-- `gap_norm` follows from the lift fields alone. -/
theorem gapNorm_of_twoLifts : GapNorm γ L.χ := by
  refine ⟨0, 1 / 2, by norm_num, by norm_num, ?_⟩
  rw [gap_eq L hcont hper hinj (by norm_num) (by norm_num)]
  constructor <;> norm_num

end GapRedundancy

section AgreeRedundancy
variable (L : TwoLifts γ)
  (hcont : Continuous γ) (hper : Function.Periodic γ 1)
  (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)

include hcont hper hinj in
/-- The agree defect `ψ - χ` is a constant integer on the
strip.  Agreement for a given `ψ` is therefore the
statement that this constant is `0`, which a constant
integer shift of `ψ` can always arrange -- and, by
`agreeNorm_not_of_psi_add_one`, can also destroy. -/
theorem agree_defect_const :
    ∃ n : ℤ, ∀ u v : ℝ, u < v → v < u + 1 →
      L.ψ (γ u) (γ v) - L.χ (γ u) (γ v) = n := by
  set F : ℝ × ℝ → ℝ := fun p => L.ψ (γ p.1) (γ p.2)
    - L.χ (γ p.1) (γ p.2) with hF
  have hcontF : ContinuousOn F
      {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} := by
    have hψ : ContinuousOn (fun p : ℝ × ℝ => L.ψ (γ p.1) (γ p.2))
        {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} := by
      show ContinuousOn (Function.uncurry L.ψ ∘
        fun p : ℝ × ℝ => (γ p.1, γ p.2)) _
      refine L.ψcont.comp ?_ ?_
      · exact ((hcont.comp continuous_fst).prodMk
          (hcont.comp continuous_snd)).continuousOn
      · rintro ⟨a, b⟩ ⟨hab, hb⟩
        exact ⟨⟨a, rfl⟩, by rw [windingRho_apply_curve],
          hinj a b hab hb⟩
    have hχ : ContinuousOn (fun p : ℝ × ℝ => L.χ (γ p.1) (γ p.2))
        {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1} := by
      show ContinuousOn (Function.uncurry L.χ ∘
        fun p : ℝ × ℝ => (γ p.1, γ p.2)) _
      refine L.χcont.comp ?_ ?_
      · exact ((hcont.comp continuous_fst).prodMk
          (hcont.comp continuous_snd)).continuousOn
      · rintro ⟨a, b⟩ ⟨hab, hb⟩
        exact ⟨by rw [windingRho_apply_curve], ⟨b, rfl⟩,
          hinj a b hab hb⟩
    exact hψ.sub hχ
  have hint : ∀ p ∈ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + 1},
      ∃ n : ℤ, F p = n := by
    rintro ⟨a, b⟩ ⟨hab, hb⟩
    have hne : γ a ≠ γ b := hinj a b hab hb
    have e1 := L.ψlift (γ a) ⟨a, rfl⟩ (γ b)
      (by rw [windingRho_apply_curve]) hne
    have e2 := L.χlift (γ a)
      (by rw [windingRho_apply_curve]) b hne
    have hexp : Circle.exp (2 * π * F (a, b)) = 1 := by
      show Circle.exp (2 * π * (L.ψ (γ a) (γ b)
        - L.χ (γ a) (γ b))) = 1
      rw [mul_sub, Circle.exp_sub, e1, e2, div_self']
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hexp
    refine ⟨n, ?_⟩
    apply mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0)
    rw [hn]; ring
  obtain ⟨n, hn⟩ := hint (0, 1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨n, fun u v h1 h2 => ?_⟩
  have heq := int_const_of_preconnected isPreconnected_strip
    hcontF hint (p := (u, v)) (q := (0, 1 / 2)) ⟨h1, h2⟩
    ⟨by norm_num, by norm_num⟩
  have hFn : F (u, v) = n := heq.trans hn
  exact hFn

include hcont hper hinj in
/-- Shifting `ψ` by the agree defect constant produces
`RemainingLiftData`: both normalizations are redundant for
existence. -/
def toRemainingLiftData : RemainingLiftData γ :=
  let n := (agree_defect_const L hcont hper hinj).choose
  { α := L.α
    αcont := L.αcont
    param := L.param
    χ := L.χ
    χcont := L.χcont
    χlift := L.χlift
    gap_norm := gapNorm_of_twoLifts L hcont hper hinj
    ψ := fun X Z => L.ψ X Z - n
    ψcont := L.ψcont.sub continuousOn_const
    ψlift := by
      intro X hX Z hZ hne
      have hexp : Circle.exp (2 * π * (L.ψ X Z - n))
          = Circle.exp (2 * π * L.ψ X Z) := by
        apply Circle.exp_eq_exp.mpr
        exact ⟨-n, by push_cast; ring⟩
      rw [hexp]
      exact L.ψlift X hX Z hZ hne
    agree_norm := by
      refine ⟨0, 1 / 2, by norm_num, by norm_num, ?_⟩
      have hn := (agree_defect_const L hcont hper hinj).choose_spec
        0 (1 / 2) (by norm_num) (by norm_num)
      show L.ψ (γ 0) (γ (1 / 2)) - n = L.χ (γ 0) (γ (1 / 2))
      linarith }

end AgreeRedundancy

/-- Forgetting the normalizations. -/
def toTwoLifts_of_remaining (R : RemainingLiftData γ) :
    TwoLifts γ where
  α := R.α
  αcont := R.αcont
  param := R.param
  χ := R.χ
  χcont := R.χcont
  χlift := R.χlift
  ψ := R.ψ
  ψcont := R.ψcont
  ψlift := R.ψlift

/-- `RemainingLiftData` is exactly the two lifts with no
normalizations, given the curve hypotheses. -/
theorem nonempty_remainingLiftData_iff_twoLifts
    (hcont : Continuous γ) (hper : Function.Periodic γ 1)
    (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v) :
    Nonempty (RemainingLiftData γ) ↔ Nonempty (TwoLifts γ) :=
  ⟨fun ⟨R⟩ => ⟨toTwoLifts_of_remaining R⟩,
    fun ⟨L⟩ => ⟨toRemainingLiftData L hcont hper hinj⟩⟩

/-- `agree_norm` is not derivable for a given `ψ`: on the
unit-circle bundle, `ψ + 1` satisfies the same continuity
and lift fields as `ψ` and violates agreement at every
strip pair.  The normalization is a choice of integer
branch, redundant for existence by
`agree_defect_const` but not a consequence of the lift
fields. -/
theorem agreeNorm_not_of_psi_add_one
    (D : ChartData C4Realization.γc) :
    ContinuousOn (Function.uncurry fun X Z => D.ψ X Z + 1)
        {u | u.1 ∈ range C4Realization.γc ∧ 0 ≤ D.ρ u.2
          ∧ u.1 ≠ u.2}
      ∧ (∀ X ∈ range C4Realization.γc, ∀ Z, 0 ≤ D.ρ Z →
          X ≠ Z → Circle.exp (2 * π * (D.ψ X Z + 1))
            = bearing (Z - X) / D.α X)
      ∧ ¬ AgreeNorm C4Realization.γc D.χ
          (fun X Z => D.ψ X Z + 1) := by
  refine ⟨D.ψcont.add continuousOn_const, fun X hX Z hZ hne => ?_,
    ?_⟩
  · have hexp : Circle.exp (2 * π * (D.ψ X Z + 1))
        = Circle.exp (2 * π * D.ψ X Z) := by
      apply Circle.exp_eq_exp.mpr
      exact ⟨1, by push_cast; ring⟩
    rw [hexp]
    exact D.ψlift X hX Z hZ hne
  · rintro ⟨u, v, h1, h2, h⟩
    have hagree := D.agree ⟨u, rfl⟩ ⟨v, rfl⟩ (D.inj u v h1 h2)
    simp only [] at h
    linarith

section LiftDegreeNecessity
variable (hcont : Continuous γ) (hper : Function.Periodic γ 1)

include hcont hper in
/-- A `χ` lift at a fixed exterior point `X` forces
`winding γ X = 0`: the `s`-loop `χ (X, γ s)` is an
argument lift of `γ s - X` up to the constant phase
`α X`, and it closes by periodicity.  This is the exact
necessary degree condition for the exterior lift, and it
is what makes `χ` carry the dichotomy. -/
theorem winding_eq_zero_of_chi_at {α : ℂ → Circle}
    {χ : ℂ → ℂ → ℝ} {X : ℂ} (hX : X ∉ range γ)
    (hχcont : Continuous fun s : I => χ X (γ s))
    (hχlift : ∀ s : ℝ, X ≠ γ s →
      Circle.exp (2 * π * χ X (γ s)) = bearing (γ s - X) / α X) :
    winding γ X = 0 := by
  obtain ⟨θ, hθ⟩ : ∃ θ, Circle.exp θ = α X :=
    ⟨Complex.arg (α X : ℂ), Circle.exp_arg _⟩
  have hreads : Reads (fun s : I => γ s - X)
      (fun s => 2 * π * χ X (γ s) + θ) := by
    refine ⟨(continuous_const.mul hχcont).add continuous_const,
      fun s => ?_⟩
    have hne : X ≠ γ s := fun h => hX ⟨s, h.symm⟩
    rw [Circle.exp_add, hχlift s hne, hθ, div_mul_cancel]
  have hγ1 : γ (1 : ℝ) = γ 0 := by
    have := hper 0
    simpa using this
  unfold winding
  rw [hreads.eval]
  show ((2 * π * χ X (γ 1) + θ) - (2 * π * χ X (γ 0) + θ))
      / (2 * π) = 0
  rw [hγ1]
  simp

include hcont hper in
/-- A `ψ` lift at a fixed point `Z` off the curve forces
`winding γ Z = 1`: the loop `ψ (γ u, Z)` corrected by the
calibration is an argument lift of `Z - γ u`, whose change
equals that of `γ u - Z`.  The sign domain of `ψ` is
therefore maximal -- no interior lift extends to a point
of winding other than `1`. -/
theorem winding_eq_one_of_psi_at {α : ℂ → Circle}
    {ψ : ℂ → ℂ → ℝ} {Z : ℂ} (hZ : Z ∉ range γ)
    (hparam : ∀ t, α (γ t) = Circle.exp (2 * π * t))
    (hψcont : Continuous fun u : I => ψ (γ u) Z)
    (hψlift : ∀ u : ℝ, γ u ≠ Z →
      Circle.exp (2 * π * ψ (γ u) Z)
        = bearing (Z - γ u) / α (γ u)) :
    winding γ Z = 1 := by
  have hreads : Reads (fun u : I => Z - γ u)
      (fun u => 2 * π * ψ (γ u) Z + 2 * π * u) := by
    refine ⟨(continuous_const.mul hψcont).add
      (continuous_const.mul continuous_subtype_val), fun u => ?_⟩
    have hne : γ (u : ℝ) ≠ Z := fun h => hZ ⟨u, h⟩
    rw [Circle.exp_add, hψlift u hne, hparam, div_mul_cancel]
  have hγ1 : γ (1 : ℝ) = γ 0 := by
    have := hper 0
    simpa using this
  have hchange : change (fun s : I => γ s - Z) = 2 * π := by
    have hreads' : Reads (fun s : I => γ s - Z)
        (fun s => 2 * π * ψ (γ s) Z + 2 * π * s + π) := by
      refine ⟨hreads.1.add continuous_const, fun s => ?_⟩
      have hne : γ (s : ℝ) ≠ Z := fun h => hZ ⟨s, h⟩
      show Circle.exp (2 * π * ψ (γ (s : ℝ)) Z + 2 * π * s + π)
          = bearing (γ (s : ℝ) - Z)
      rw [Circle.exp_add, hreads.2 s,
        show γ (s : ℝ) - Z = -(Z - γ (s : ℝ)) by ring,
        bearing_neg (sub_ne_zero.mpr hne.symm), mul_comm]
    rw [hreads'.eval]
    show (2 * π * ψ (γ 1) Z + 2 * π * 1 + π)
        - (2 * π * ψ (γ 0) Z + 2 * π * 0 + π) = 2 * π
    rw [hγ1]
    ring
  unfold winding
  rw [hchange]
  field_simp

end LiftDegreeNecessity

section DichotomyFromLifts
variable (hcont : Continuous γ) (hper : Function.Periodic γ 1)
  (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)

include hcont hper hinj in
/-- The two lifts imply the winding dichotomy, with no
dichotomy assumed: where the winding is not `1`,
`windingRho ≤ 0`, the `χ` lift is defined, and the
`s`-loop forces the winding to be `0`. -/
theorem windingDichotomy_of_twoLifts (L : TwoLifts γ) :
    WindingDichotomy γ := by
  intro Z hZ
  by_cases hw : winding γ Z = 1
  · exact Or.inr hw
  · refine Or.inl ?_
    have hρ : windingRho γ Z ≤ 0 := by
      unfold windingRho
      rw [if_neg hw]
      have := Metric.infDist_nonneg (x := Z) (s := range γ)
      linarith
    refine winding_eq_zero_of_chi_at (α := L.α) (χ := L.χ)
      hcont hper hZ ?_ ?_
    · show Continuous (Function.uncurry L.χ ∘
        fun s : I => (Z, γ s))
      refine L.χcont.comp_continuous ?_ ?_
      · exact continuous_const.prodMk
          (hcont.comp continuous_subtype_val)
      · intro s
        exact ⟨hρ, ⟨s, rfl⟩, fun h => hZ ⟨s, h.symm⟩⟩
    · exact fun s hne => L.χlift Z hρ s hne

include hcont hper hinj in
/-- Assembling `ChartData` from the two lifts needs no
dichotomy: `ρ = windingRho` is continuous and vanishes
exactly on the curve under the curve hypotheses alone,
and both normalizations are redundant. -/
def chartData_of_twoLifts (L : TwoLifts γ) : ChartData γ :=
  let R := toRemainingLiftData L hcont hper hinj
  { cont := hcont
    periodic := hper
    inj := hinj
    ext := {Z | windingRho γ Z ≤ 0}
    ext_range := by
      rintro _ ⟨t, rfl⟩
      show windingRho γ (γ t) ≤ 0
      rw [windingRho_apply_curve]
    α := R.α
    param := R.param
    χ := R.χ
    χcont := R.χcont
    χlift := fun X hX s hne => R.χlift X hX s hne
    gap_norm := R.gap_norm
    ρ := windingRho γ
    ρcont := continuous_windingRho hcont hper hinj
    ρoutside := fun Z hZ => hZ
    ρboundary := windingRho_eq_zero_iff hcont hper hinj
    ψ := R.ψ
    ψcont := R.ψcont
    ψlift := R.ψlift
    agree_norm := R.agree_norm }

include hcont hper hinj in
/-- Given only the curve hypotheses, `ChartData` is exactly
the two lifts with no normalizations and no dichotomy
assumed.  The remaining Jordan input for the chart bundle
is therefore precisely lift existence: an `α` extension
(constructed in pass 43 from a winding-1 point) paired
with `χ` and `ψ` lifts for that same `α`. -/
theorem chartData_iff_twoLifts :
    Nonempty (ChartData γ) ↔ Nonempty (TwoLifts γ) := by
  constructor
  · intro hD
    obtain ⟨D⟩ := hD
    have hdich := windingDichotomy_of_chartData D
    obtain ⟨R⟩ := (chartData_iff_remainingLiftData
      hcont hper hinj hdich).mp ⟨D⟩
    exact ⟨toTwoLifts_of_remaining R⟩
  · rintro ⟨L⟩
    exact ⟨chartData_of_twoLifts hcont hper hinj L⟩

end DichotomyFromLifts

end SquarePeg.LiftRedundancy
end
