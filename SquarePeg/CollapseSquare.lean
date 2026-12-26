import SquarePeg.BoxPairing

/-!
# Square from collapse end plus package?

Twenty-first pass (December 24).  Pass 16 showed collapse
is compatible with `UnitPair + NoExtra + Only` (polygonal
construction, paper-level) and that excluding collapse
from package plus square exclusion is the same problem as
producing a square from collapse plus package.  Pass 18
classified component ends as collapse-only under square
exclusion.  This pass attacks the production direction
directly: blow-up at the pivot corner, local corner
geometry, and global height arguments.

Pass criteria, stated in advance.  Close: a collapse end
in the maximal component, plus the package, produces an
inscribed square.  Kill: the blow-up / local-corner
formalism is shown insufficient, by explicit limit model.
Conditional: an exact extra hypothesis named and shown
sufficient.

Verdict: conditional, with the blow-up and local-corner
routes killed as formalisms.  The blow-up limit of a
collapse sequence is a unit right-isosceles configuration
`0, u, i u, u + i u` (`blowup_limit_configuration`), but
the fourth corner is the prediction, which is interior,
not on the curve, and the package escapes to infinity
under the same rescaling (`blowup_package_escapes`): the
unit-scale wall parents have rescaled leg `1 / leg → ∞`.
The limit object the blow-up sees is two quarter-turn
rays, and two rays contain no centered square at all
(`no_square_quadrant_rays`), so no purely local corner
argument can produce the square; it must use the far arc.
Height-ratio control is not intrinsic to the package:
rescaling `ρ` by distance to the pivot gives another
valid `Sectors` bundle with the same parent locus but
height/leg ratio tending to zero along any collapse
sequence (`sectors_scale_height`,
`height_ratio_not_intrinsic`), so a ratio floor is an
extra normalization hypothesis on `ρ`, not a consequence
of collapse.  The exact conditional that does produce a
square is a height sign change along an equation family
with a leg floor (`square_of_height_sign_change`); a
collapse end supplies height tending to zero from above
with leg floor failing exactly at the end, which is
precisely the complementary, insufficient data.  Route
(2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.CollapseSquare
open Set Filter Topology SidePasting Transport Mirror Nested
  ParentPath WallSlice CollapseExclusion ComponentEnds

variable {γ : ℝ → ℂ} {a : Sectors γ} {d : ℝ}
variable {A : Reading} {k : Sectors A.γ} {b s : ℝ}
  {T : Set Triple}

/-- Blow-up limit configuration of a collapse sequence:
subsequentially the rescaled first leg, second leg, and
prediction converge to `u`, `i u`, and `u + i u` for a unit
vector `u`.  The limit is a unit square missing its fourth
corner: the prediction is interior at every finite stage,
and nothing in the rescaling puts the limit fourth corner
on a limit curve, because no limit curve is produced --
`γ` is merely continuous, so there is no equicontinuity
for a rescaled parametrization. -/
theorem blowup_limit_configuration (hcal : Calibrated a)
    {t : ℕ → Triple} (ht : ∀ n, t n ∈ wallLocus a d)
    (hleg : Tendsto (fun n => γ (t n).1) atTop (𝓝 (γ d))) :
    ∃ (φ : ℕ → ℕ) (u : ℂ), StrictMono φ ∧ ‖u‖ = 1 ∧
      Tendsto (fun n => legDir γ d (t (φ n))) atTop (𝓝 u) ∧
      Tendsto (fun n => ((‖γ (t (φ n)).1 - γ d‖ : ℝ) : ℂ)⁻¹ *
        (γ (t (φ n)).2.1 - γ d)) atTop (𝓝 (Complex.I * u)) ∧
      Tendsto (fun n => ((‖γ (t (φ n)).1 - γ d‖ : ℝ) : ℂ)⁻¹ *
        (γ (t (φ n)).1 + γ (t (φ n)).2.1 - γ d - γ d))
        atTop (𝓝 (u + Complex.I * u)) := by
  obtain ⟨φ, u, hφ, hu, h1, h2⟩ :=
    collapse_tangent_direction hcal ht hleg
  refine ⟨φ, u, hφ, hu, h1, h2, ?_⟩
  have heq : (fun n => ((‖γ (t (φ n)).1 - γ d‖ : ℝ) : ℂ)⁻¹ *
        (γ (t (φ n)).1 + γ (t (φ n)).2.1 - γ d - γ d)) =
      fun n => legDir γ d (t (φ n)) +
        ((‖γ (t (φ n)).1 - γ d‖ : ℝ) : ℂ)⁻¹ *
          (γ (t (φ n)).2.1 - γ d) := by
    funext n
    unfold legDir
    ring
  rw [heq]
  exact h1.add h2

/-- The package escapes under blow-up rescaling: the
rescaled leg of a unit wall parent is `1 / leg`, which
tends to infinity along a collapse sequence.  So the
blow-up limit and the package live at incompatible
scales; any argument producing a square must couple the
two scales, and the rescaling alone discards exactly the
global data. -/
theorem blowup_package_escapes (hcal : Calibrated a)
    {t : ℕ → Triple} (ht : ∀ n, t n ∈ wallLocus a d)
    (hleg : Tendsto (fun n => ‖γ (t n).1 - γ d‖)
      atTop (𝓝 0)) :
    Tendsto (fun n => (‖γ (t n).1 - γ d‖)⁻¹) atTop atTop := by
  have hpos : ∀ n, 0 < ‖γ (t n).1 - γ d‖ := by
    intro n
    obtain ⟨⟨⟨h1, h2, h3⟩, -, -⟩, hp⟩ := ht n
    rw [hp] at h1 h3
    exact norm_pos_iff.mpr (sub_ne_zero.mpr
      (hcal.ne (u := d) (v := (t n).1)
        (by linarith) (by linarith)).symm)
  have hwithin : Tendsto (fun n => ‖γ (t n).1 - γ d‖)
      atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hleg, Filter.Eventually.of_forall
        fun n => mem_Ioi.mpr (hpos n)⟩
  exact tendsto_inv_nhdsGT_zero.comp hwithin

/-- Two quarter-turn rays contain no centered square.
This is the blow-up limit object at a collapse corner:
even with exact tangent rays along the positive real and
imaginary axes, no square has all four corners on the
rays.  A local corner argument therefore cannot produce
the square; the far arc of the curve is essential.  The
same holds for any pair of rays by rotation and scaling,
which is why the statement is normalized. -/
theorem no_square_quadrant_rays :
    ¬ Exchange.HasCenteredSquare
      {z : ℂ | (z.im = 0 ∧ 0 ≤ z.re) ∨
        (z.re = 0 ∧ 0 ≤ z.im)} := by
  rintro ⟨o, v, hv, h1, h2, h3, h4⟩
  have hmem : ∀ z : ℂ, z ∈ {z : ℂ | (z.im = 0 ∧ 0 ≤ z.re) ∨
        (z.re = 0 ∧ 0 ≤ z.im)} →
      0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re * z.im = 0 := by
    intro z hz
    rcases hz with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨h', le_of_eq h.symm, by rw [h, mul_zero]⟩
    · exact ⟨le_of_eq h.symm, h', by rw [h, zero_mul]⟩
  obtain ⟨r1, i1, p1⟩ := hmem _ h1
  obtain ⟨r2, i2, p2⟩ := hmem _ h2
  obtain ⟨r3, i3, p3⟩ := hmem _ h3
  obtain ⟨r4, i4, p4⟩ := hmem _ h4
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im] at r1 i1 p1 r2 i2 p2 r3 i3 p3 r4 i4 p4
  simp only [zero_mul, mul_zero, one_mul, zero_sub, sub_zero,
    zero_add, add_zero] at r2 i2 p2 r4 i4 p4
  -- Opposite corners bound centre coordinates by the
  -- half-diagonal coordinates.
  have hac : -o.re ≤ v.re ∧ v.re ≤ o.re :=
    ⟨by linarith, by linarith⟩
  have hae : -o.re ≤ v.im ∧ v.im ≤ o.re :=
    ⟨by linarith, by linarith⟩
  have hbc : -o.im ≤ v.re ∧ v.re ≤ o.im :=
    ⟨by linarith, by linarith⟩
  have hbe : -o.im ≤ v.im ∧ v.im ≤ o.im :=
    ⟨by linarith, by linarith⟩
  have hce : v.re = 0 ∧ v.im = 0 := by
    rcases mul_eq_zero.mp p1 with h | h <;>
      rcases mul_eq_zero.mp p2 with h' | h' <;>
      rcases mul_eq_zero.mp p3 with h'' | h'' <;>
      rcases mul_eq_zero.mp p4 with h''' | h''' <;>
      constructor <;> linarith
  apply hv
  rw [Complex.ext_iff]
  simp [hce.1, hce.2]

/-- Rescaling the height function by distance to the pivot
gives another valid `Sectors` bundle.  The parent locus,
which only sees the sign of `ρ` at predictions different
from the pivot value, is unchanged; the height values are
not.  So height magnitude, and in particular any
height/leg ratio floor, is chart-dependent data that the
package as formalized does not normalize. -/
def sectorsScaleHeight (a : Sectors γ) (d : ℝ) : Sectors γ where
  k := a.k
  ρ := fun z => ‖z - γ d‖ * a.ρ z
  ψ := a.ψ
  cr := (continuous_norm.comp
    (continuous_id.sub continuous_const)).mul a.cr
  outside := by
    intro Z hZ
    by_cases hZd : Z = γ d
    · rw [hZd]; exact a.on_curve (mem_range_self d)
    · have hpos : 0 < ‖Z - γ d‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hZd)
      exact a.outside Z
        (nonpos_of_mul_nonpos_right hZ hpos)
  boundary := by
    intro Z
    constructor
    · intro hZ
      rcases mul_eq_zero.mp hZ with h | h
      · have : Z = γ d :=
          sub_eq_zero.mp (norm_eq_zero.mp h)
        rw [this]; exact mem_range_self d
      · exact (a.boundary Z).mp h
    · intro hZ
      rcases eq_or_ne Z (γ d) with rfl | hne
      · simp
      · rw [(a.boundary Z).mpr hZ, mul_zero]
  alpha := a.alpha
  positive := a.positive
  cont := by
    -- The continuity set is unchanged: scaled
    -- nonnegativity implies original nonnegativity away
    -- from the pivot value, and at the pivot value the
    -- original height is zero because `γ d` is on the
    -- curve.
    have hset : {u : ℂ × ℂ | u.1 ∈ range γ ∧
          0 ≤ ‖u.2 - γ d‖ * a.ρ u.2 ∧ u.1 ≠ u.2} =
        {u : ℂ × ℂ | u.1 ∈ range γ ∧
          0 ≤ a.ρ u.2 ∧ u.1 ≠ u.2} := by
      ext u
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        by_cases hZd : u.2 = γ d
        · rw [hZd, (a.boundary _).mpr (mem_range_self d)]
        · have hpos : 0 < ‖u.2 - γ d‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr hZd)
          exact (mul_nonneg_iff_of_pos_left hpos).mp h2
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, mul_nonneg (norm_nonneg _) h2, h3⟩
    rw [hset]
    exact a.cont
  lift := by
    intro X hX Z hZ hXZ
    by_cases hZd : Z = γ d
    · -- `γ d` is on the curve, so `a.ρ (γ d) = 0` and the
      -- original lift hypothesis applies directly.
      exact a.lift X hX Z
        (le_of_eq ((a.boundary Z).mpr
          (hZd ▸ mem_range_self d)).symm) hXZ
    · have hpos : 0 < ‖Z - γ d‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hZd)
      exact a.lift X hX Z
        ((mul_nonneg_iff_of_pos_left hpos).mp hZ) hXZ
  agree := a.agree

/-- The scaled bundle has the same parent locus: at a
parent triple the prediction differs from the pivot value
(its height is positive), so the scaling factor is
positive and the sign of the height is unchanged. -/
theorem parentLocus_sectorsScaleHeight :
    parentLocus (sectorsScaleHeight a d) = parentLocus a := by
  ext t
  have hρ : (sectorsScaleHeight a d).ρ =
      fun z => ‖z - γ d‖ * a.ρ z := rfl
  unfold parentLocus
  rw [hρ]
  dsimp only
  constructor
  · rintro ⟨horder, he, hpos⟩
    refine ⟨horder, he, ?_⟩
    by_cases hZd : γ t.1 + γ t.2.1 - γ t.2.2 = γ d
    · rw [hZd, sub_self, norm_zero, zero_mul] at hpos
      exact absurd hpos (lt_irrefl 0)
    · have hfactor : 0 < ‖γ t.1 + γ t.2.1 - γ t.2.2 - γ d‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hZd)
      exact pos_of_mul_pos_right hpos (le_of_lt hfactor)
  · rintro ⟨horder, he, hpos⟩
    refine ⟨horder, he, ?_⟩
    by_cases hZd : γ t.1 + γ t.2.1 - γ t.2.2 = γ d
    · rw [hZd, (a.boundary _).mpr (mem_range_self d)] at hpos
      exact absurd hpos (lt_irrefl 0)
    · have hfactor : 0 < ‖γ t.1 + γ t.2.1 - γ t.2.2 - γ d‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hZd)
      exact mul_pos hfactor hpos

/-- Height/leg ratio is not intrinsic: in the scaled
bundle the ratio along any collapse sequence tends to
zero, whatever it did in the original bundle, while the
parent locus and hence the collapse sequence itself are
unchanged.  A ratio floor therefore requires an extra
normalization of `ρ` (for example two-sided comparison
with distance to the curve near the pivot) that
`Sectors` does not contain. -/
theorem height_ratio_not_intrinsic (hcal : Calibrated a)
    {t : ℕ → Triple} (ht : ∀ n, t n ∈ wallLocus a d)
    (hleg : Tendsto (fun n => γ (t n).1) atTop (𝓝 (γ d))) :
    Tendsto (fun n =>
      height (sectorsScaleHeight a d) (t n) /
        ‖γ (t n).1 - γ d‖) atTop (𝓝 0) := by
  have hlegpos : ∀ n, 0 < ‖γ (t n).1 - γ d‖ := by
    intro n
    obtain ⟨⟨⟨h1, h2, h3⟩, -, -⟩, hp⟩ := ht n
    rw [hp] at h1 h3
    exact norm_pos_iff.mpr (sub_ne_zero.mpr
      (hcal.ne (u := d) (v := (t n).1)
        (by linarith) (by linarith)).symm)
  have hheight : Tendsto (fun n => height a (t n))
      atTop (𝓝 0) := by
    have hγy : Tendsto (fun n => γ (t n).2.1)
        atTop (𝓝 (γ d)) := by
      have heq : (fun n => γ (t n).2.1) =
          fun n => γ d + Complex.I * (γ (t n).1 - γ d) := by
        funext n
        obtain ⟨⟨-, he, -⟩, hp⟩ := ht n
        rw [hp] at he
        linear_combination he
      rw [heq]
      have : Tendsto (fun n => γ d +
          Complex.I * (γ (t n).1 - γ d)) atTop
          (𝓝 (γ d + Complex.I * (γ d - γ d))) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.mul (hleg.sub tendsto_const_nhds))
      simpa using this
    have hpred : Tendsto
        (fun n => γ (t n).1 + γ (t n).2.1 - γ (t n).2.2)
        atTop (𝓝 (γ d)) := by
      have hp : ∀ n, (t n).2.2 = d := fun n => (ht n).2
      simp only [hp]
      have hsum : Tendsto
          (fun n => γ (t n).1 + γ (t n).2.1 - γ d) atTop
          (𝓝 (γ d + γ d - γ d)) :=
        (hleg.add hγy).sub tendsto_const_nhds
      simpa using hsum
    have := (a.cr.tendsto (γ d)).comp hpred
    rwa [(a.boundary _).mpr (mem_range_self d)] at this
  have hratio : (fun n =>
        height (sectorsScaleHeight a d) (t n) /
          ‖γ (t n).1 - γ d‖) =
      fun n => ‖(1 + Complex.I : ℂ)‖ * height a (t n) := by
    funext n
    obtain ⟨⟨-, he, -⟩, hp⟩ := ht n
    rw [hp] at he
    have hnorm : ‖γ (t n).1 + γ (t n).2.1 - γ d - γ d‖ =
        ‖(1 + Complex.I : ℂ)‖ * ‖γ (t n).1 - γ d‖ := by
      have hfact : γ (t n).1 + γ (t n).2.1 - γ d - γ d =
          (1 + Complex.I) * (γ (t n).1 - γ d) := by
        linear_combination he
      rw [hfact, norm_mul]
    have hρ : (sectorsScaleHeight a d).ρ =
        fun z => ‖z - γ d‖ * a.ρ z := rfl
    unfold WallSlice.height
    rw [hρ, hp]
    show ‖γ (t n).1 + γ (t n).2.1 - γ d - γ d‖ *
          a.ρ (γ (t n).1 + γ (t n).2.1 - γ d) /
          ‖γ (t n).1 - γ d‖ =
        ‖(1 + Complex.I : ℂ)‖ *
          a.ρ (γ (t n).1 + γ (t n).2.1 - γ d)
    rw [hnorm]
    field_simp [(ne_of_gt (hlegpos n))]
    ring
  rw [hratio]
  have hmul : Tendsto
      (fun n => ‖(1 + Complex.I : ℂ)‖ * height a (t n))
      atTop (𝓝 (‖(1 + Complex.I : ℂ)‖ * 0)) :=
    tendsto_const_nhds.mul hheight
  rwa [mul_zero] at hmul

/-- The exact conditional that produces a square from
height data: a continuous equation family, in order,
whose height changes sign and whose leg never vanishes.
IVT gives a height-zero triple with nonzero leg, which
is a genuine square by the closed-locus classification.
A collapse end supplies the complementary data --
height tending to zero from above, leg tending to zero
-- so it does not meet this hypothesis, and no argument
from collapse alone can manufacture the sign change or
the leg nonvanishing at the limit. -/
theorem square_of_height_sign_change (hγ : Continuous γ)
    {f : ℝ → Triple} (hf : ContinuousOn f (Icc 0 1))
    (hdata : ∀ s ∈ Icc (0 : ℝ) 1,
      (f s).2.2 ≤ (f s).1 ∧ (f s).1 ≤ (f s).2.1 ∧
        (f s).2.1 ≤ (f s).2.2 + 1 ∧
        γ (f s).2.1 - γ (f s).2.2 =
          Complex.I * (γ (f s).1 - γ (f s).2.2))
    (hleg : ∀ s ∈ Icc (0 : ℝ) 1,
      γ (f s).1 ≠ γ (f s).2.2)
    (hpos : 0 < height a (f 0))
    (hneg : height a (f 1) < 0) :
    Exchange.HasCenteredSquare (range γ) := by
  have hcont : ContinuousOn (fun s => height a (f s))
      (Icc 0 1) :=
    (continuous_height hγ).comp_continuousOn hf
  obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc'
    (zero_le_one : (0 : ℝ) ≤ 1) hcont
    (show (0 : ℝ) ∈ Icc (height a (f 1)) (height a (f 0))
      from ⟨hneg.le, hpos.le⟩)
  obtain ⟨h1, h2, h3, he⟩ := hdata s hs
  exact square_of_closedLocus_height_eq_zero
    ⟨h1, h2, h3, he, le_of_eq hzero.symm⟩ hzero (hleg s hs)

end SquarePeg.CollapseSquare
end
