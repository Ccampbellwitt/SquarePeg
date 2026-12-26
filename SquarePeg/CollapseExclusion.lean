import SquarePeg.WallSlice
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Excluding collapse from global `UnitPair` topology

Sixteenth pass (December 24).  The fifteenth pass classified
wall-slice height-zero limits as square or leg collapse, and
left open whether collapse can coexist in one family `T`
with both `UnitPair` wall parents, square exclusion, and
the rest of the package.  This pass asks whether global
package topology excludes the collapse branch.

Pass criteria, stated in advance.  Close: a collapse
sequence in the wall slice of a genuine `UnitPair` family
(both wall parents, preconnected `T`, square exclusion, and
`NoExtra`/`Only` as applicable, with the exact package
stated per theorem) leads to contradiction or a square.
Kill: collapse is compatible with all package constraints
formalized so far, by explicit model or proof.  Conditional:
an exact extra hypothesis (maximality of `T`, regularity at
the pivot, leg floor) named and shown sufficient, with
sharpness discussion.

Verdict: conditional.  `Only` excludes collapse in `T`
outright, because both wall parents have unit leg
(`only_wall_leg_eq_one`), so a height-zero sequence in `T`
gives a square (`square_of_height_tendsto_zero_of_only`)
and a collapse sequence in `T` refutes `Only`
(`not_only_of_collapse_sequence`).  Collapse in the global
wall locus is a different statement: such a sequence
eventually leaves every `Only` family
(`collapse_eventually_not_mem_of_only`), so `Only` for `T`
does not by itself exclude global collapse.  Without
`Only`, global
topology does not exclude collapse: collapse parameters have
exactly three modes (`collapse_parameter_modes`), the wrap
mode eventually straddles the marks
(`wrap_collapse_eventually_straddling`), which is the region
compatible with `NoExtra`, and maximality of `T` in the
parent locus includes rather than excludes a collapse
sequence in the same component
(`maximal_family_contains_collapse`).  Collapse does force
a quarter-turn tangent direction at the pivot
(`collapse_tangent_direction`), so regularity at the pivot
is a sufficient extra hypothesis
(`no_collapse_of_hasDerivAt`); the square-corner model
(paper-level, sectors bundle not constructed) shows that
hypothesis is doing real work.  Whether collapse coexists
with both wall parents plus square exclusion for a genuine
curve remains open.  Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.CollapseExclusion
open Set Filter Topology SidePasting Transport Mirror Nested
  ParentPath WallSlice KiteParent

variable {γ : ℝ → ℂ} {a : Sectors γ} {d : ℝ}
variable {A : Reading} {k : Sectors A.γ} {b s : ℝ}
  {T : Set Triple}

/-- Both wall parents have unit leg: the left leg is
`γ b - γ d = 1`, the right leg is `γ A.r - γ d = A.R` with
`‖A.R‖ = 1`. -/
theorem wall_parent_leg_norm_left (u : UnitPair A k b s d T) :
    ‖A.γ b - A.γ d‖ = 1 := by
  rw [u.one, u.origin, sub_zero, norm_one]

theorem wall_parent_leg_norm_right (u : UnitPair A k b s d T) :
    ‖A.γ A.r - A.γ d‖ = 1 := by
  rw [A.data.atR, u.origin, sub_zero, A.unit]

/-- Under `Only`, every wall triple in `T` is a wall parent,
hence has leg exactly `1`.  This is a leg floor of the
strongest possible form, supplied by `Only` alone. -/
theorem only_wall_leg_eq_one (u : UnitPair A k b s d T)
    (w : Only T b A.r A.c s d) {t : Triple} (ht : t ∈ T)
    (hp : t.2.2 = d) : ‖A.γ t.1 - A.γ d‖ = 1 := by
  rcases w t ht hp with rfl | rfl
  · exact wall_parent_leg_norm_left u
  · exact wall_parent_leg_norm_right u

/-- A wall triple of `T` lies in the global wall locus. -/
theorem mem_wallLocus_of_mem (u : UnitPair A k b s d T)
    {t : Triple} (ht : t ∈ T) (hp : t.2.2 = d) :
    t ∈ wallLocus k d :=
  ⟨u.parents.2 t ht, hp⟩

/-- With `Only`, a height-zero sequence in the wall slice
of `T` gives a genuine square: the unit leg floor excludes
collapse.  No descent or maximality is needed; `Only` is
the exact hypothesis doing the work. -/
theorem square_of_height_tendsto_zero_of_only
    (u : UnitPair A k b s d T) (w : Only T b A.r A.c s d)
    {t : ℕ → Triple} (ht : ∀ n, t n ∈ T)
    (hp : ∀ n, (t n).2.2 = d)
    (hh : Tendsto (fun n => height k (t n)) atTop (𝓝 0)) :
    Exchange.HasCenteredSquare (range A.γ) :=
  square_of_height_tendsto_zero_of_leg_floor u.calibrated
    one_pos (fun n => mem_wallLocus_of_mem u (ht n) (hp n))
    (fun n => le_of_eq (only_wall_leg_eq_one u w (ht n) (hp n)).symm)
    hh

/-- Conversely, a collapse sequence in the wall slice of
`T` refutes `Only`: eventually the leg is below `1 / 2`,
while both wall parents have leg `1`.  So collapse in `T`
and `Only` are incompatible, with no other package input. -/
theorem not_only_of_collapse_sequence
    (u : UnitPair A k b s d T)
    {t : ℕ → Triple} (ht : ∀ n, t n ∈ T)
    (hp : ∀ n, (t n).2.2 = d)
    (hleg : Tendsto (fun n => ‖A.γ (t n).1 - A.γ d‖)
      atTop (𝓝 0)) :
    ¬ Only T b A.r A.c s d := by
  intro w
  have hev : ∀ᶠ n in atTop, ‖A.γ (t n).1 - A.γ d‖ < 1 / 2 :=
    hleg.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))
  obtain ⟨n, hn⟩ := hev.exists
  rw [only_wall_leg_eq_one u w (ht n) (hp n)] at hn
  norm_num at hn

/-- Parameter modes of a collapse sequence.  Subsequentially
the two marks converge in `[d, d+1]`, both curve values tend
to `γ d`, and calibration forces each limit parameter to be
an endpoint.  With `x ≤ y` there are exactly three modes:
left `(d, d)`, wrap `(d, d+1)`, and right `(d+1, d+1)`. -/
theorem collapse_parameter_modes (hcal : Calibrated a)
    {t : ℕ → Triple} (ht : ∀ n, t n ∈ wallLocus a d)
    (hleg : Tendsto (fun n => γ (t n).1) atTop (𝓝 (γ d))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((Tendsto (fun n => (t (φ n)).1) atTop (𝓝 d) ∧
        Tendsto (fun n => (t (φ n)).2.1) atTop (𝓝 d)) ∨
       (Tendsto (fun n => (t (φ n)).1) atTop (𝓝 d) ∧
        Tendsto (fun n => (t (φ n)).2.1) atTop (𝓝 (d + 1))) ∨
       (Tendsto (fun n => (t (φ n)).1) atTop (𝓝 (d + 1)) ∧
        Tendsto (fun n => (t (φ n)).2.1) atTop (𝓝 (d + 1)))) := by
  obtain ⟨u, hu, φ, hφ, hlim⟩ :=
    (isCompact_closure_wallLocus hcal.cont).tendsto_subseq
      (fun n => subset_closure (ht n))
  have hu' : u ∈ wallClosure a d :=
    closure_wallLocus_subset_wallClosure hcal.cont hu
  obtain ⟨hp, h1, h2, h3, he, -⟩ := hu'
  have hx : Tendsto (fun n => (t (φ n)).1) atTop (𝓝 u.1) :=
    (continuous_fst.tendsto u).comp hlim
  have hy : Tendsto (fun n => (t (φ n)).2.1) atTop (𝓝 u.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto u).comp hlim
  have hγx : γ u.1 = γ d := by
    have h1' : Tendsto (fun n => γ (t (φ n)).1) atTop
        (𝓝 (γ u.1)) := (hcal.cont.tendsto u.1).comp hx
    exact tendsto_nhds_unique h1' (hleg.comp hφ.tendsto_atTop)
  have hγy : γ u.2.1 = γ d := by
    rw [hp, hγx, sub_self, mul_zero] at he
    exact sub_eq_zero.mp he
  have hend : ∀ z : ℝ, d ≤ z → z ≤ d + 1 → γ z = γ d →
      z = d ∨ z = d + 1 := by
    intro z hz1 hz2 hz
    rcases eq_or_lt_of_le hz1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le hz2 with h' | h'
    · exact Or.inr h'
    · exact absurd hz.symm
        (hcal.ne (u := d) (v := z) (by linarith) (by linarith))
  refine ⟨φ, hφ, ?_⟩
  rcases hend u.1 h1 (by linarith) hγx with hx' | hx'
  · rcases hend u.2.1 (by linarith) h3 hγy with hy' | hy'
    · exact Or.inl ⟨hx' ▸ hx, hy' ▸ hy⟩
    · exact Or.inr (Or.inl ⟨hx' ▸ hx, hy' ▸ hy⟩)
  · have hy' : u.2.1 = d + 1 := by
      rcases hend u.2.1 (by linarith) h3 hγy with h | h
      · linarith
      · exact h
    exact Or.inr (Or.inr ⟨hx' ▸ hx, hy' ▸ hy⟩)

/-- In the wrap mode, collapse triples eventually straddle
the marks: `x < b` and `s < y`.  This is exactly the
straddling region that `NoExtra` does not forbid, so
`NoExtra` alone cannot exclude wrap collapse by parameter
order. -/
theorem wrap_collapse_eventually_straddling
    (u : UnitPair A k b s d T)
    {t : ℕ → Triple}
    (hx : Tendsto (fun n => (t n).1) atTop (𝓝 d))
    (hy : Tendsto (fun n => (t n).2.1) atTop (𝓝 (d + 1))) :
    ∀ᶠ n in atTop, (t n).1 < b ∧ s < (t n).2.1 := by
  obtain ⟨hdb, -, hs⟩ := u.axes
  exact (hx.eventually (Iio_mem_nhds hdb)).and
    (hy.eventually (Ioi_mem_nhds hs))

/-- Normalized first leg of a triple at pivot `d`. -/
def legDir (γ : ℝ → ℂ) (d : ℝ) (t : Triple) : ℂ :=
  ((‖γ t.1 - γ d‖ : ℝ) : ℂ)⁻¹ * (γ t.1 - γ d)

theorem norm_legDir_of_ne {t : Triple}
    (h : γ t.1 ≠ γ d) : ‖legDir γ d t‖ = 1 := by
  unfold legDir
  rw [norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

/-- The normalized second leg, with the same denominator,
is the quarter-turn of the normalized first leg.  This is
the parent equation read as a tangent-direction statement. -/
theorem normalized_second_leg {t : Triple}
    (ht : t ∈ wallLocus a d) :
    ((‖γ t.1 - γ d‖ : ℝ) : ℂ)⁻¹ * (γ t.2.1 - γ d) =
      Complex.I * legDir γ d t := by
  obtain ⟨⟨-, he, -⟩, hp⟩ := ht
  unfold legDir
  rw [hp] at he
  have : γ t.2.1 - γ d = Complex.I * (γ t.1 - γ d) := he
  rw [this]
  ring

/-- Collapse forces a quarter-turn tangent direction at the
pivot: subsequentially the normalized first leg converges
to a unit vector `u`, and the normalized second leg to
`i * u`.  So a collapse sequence sees two tangent
directions at `γ d` differing by a quarter-turn. -/
theorem collapse_tangent_direction (hcal : Calibrated a)
    {t : ℕ → Triple} (ht : ∀ n, t n ∈ wallLocus a d)
    (_hleg : Tendsto (fun n => γ (t n).1) atTop (𝓝 (γ d))) :
    ∃ (φ : ℕ → ℕ) (u : ℂ), StrictMono φ ∧ ‖u‖ = 1 ∧
      Tendsto (fun n => legDir γ d (t (φ n))) atTop (𝓝 u) ∧
      Tendsto (fun n => ((‖γ (t (φ n)).1 - γ d‖ : ℝ) : ℂ)⁻¹ *
        (γ (t (φ n)).2.1 - γ d)) atTop (𝓝 (Complex.I * u)) := by
  have hne : ∀ n, γ (t n).1 ≠ γ d := by
    intro n
    obtain ⟨⟨⟨h1, h2, h3⟩, -, -⟩, hp⟩ := ht n
    rw [hp] at h1 h3
    exact (hcal.ne (u := d) (v := (t n).1)
      (by linarith) (by linarith)).symm
  have hmem : ∀ n, legDir γ d (t n) ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun n => by
      rw [Metric.mem_closedBall, dist_zero_right,
        norm_legDir_of_ne (hne n)]
  obtain ⟨u, hu, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hmem
  have hnorm : ‖u‖ = 1 := by
    have h1 : Tendsto (fun n => ‖legDir γ d (t (φ n))‖)
        atTop (𝓝 ‖u‖) :=
      (continuous_norm.tendsto u).comp hlim
    have h2 : (fun n => ‖legDir γ d (t (φ n))‖) =
        fun _ => (1 : ℝ) :=
      funext fun n => norm_legDir_of_ne (hne (φ n))
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  refine ⟨φ, u, hφ, hnorm, hlim, ?_⟩
  have heq : (fun n => ((‖γ (t (φ n)).1 - γ d‖ : ℝ) : ℂ)⁻¹ *
        (γ (t (φ n)).2.1 - γ d)) =
      fun n => Complex.I * legDir γ d (t (φ n)) :=
    funext fun n => normalized_second_leg (ht (φ n))
  rw [heq]
  exact tendsto_const_nhds.mul hlim

/-- Maximality does not exclude collapse; it includes it.
The connected component of the parent locus containing the
left wall parent is a maximal preconnected parent family
carrying a `UnitPair` structure extending `T`, and any
collapse sequence inside it refutes `Only` for that maximal
family.  So maximality of `T`, without further geometry,
cannot be the hypothesis that excludes collapse. -/
theorem maximal_family_contains_collapse
    (u : UnitPair A k b s d T) :
    ∃ T' : Set Triple, UnitPair A k b s d T' ∧ T ⊆ T' ∧
      (∀ T'' : Set Triple, Parents k T'' →
        (b, A.c, d) ∈ T'' → T'' ⊆ T') ∧
      ∀ t : ℕ → Triple, (∀ n, t n ∈ T') →
        (∀ n, (t n).2.2 = d) →
        Tendsto (fun n => ‖A.γ (t n).1 - A.γ d‖) atTop (𝓝 0) →
        ¬ Only T' b A.r A.c s d := by
  set T' := connectedComponentIn (parentLocus k) (b, A.c, d)
    with hT'def
  have hTsub : T ⊆ T' :=
    u.parents.1.subset_connectedComponentIn u.left
      (fun t ht => u.parents.2 t ht)
  have hparents : Parents k T' :=
    ⟨isPreconnected_connectedComponentIn,
      fun t ht => connectedComponentIn_subset (parentLocus k) (b, A.c, d) (hT'def ▸ ht)⟩
  have hu' : UnitPair A k b s d T' :=
    ⟨u.calibrated, hparents,
      mem_connectedComponentIn (u.parents.2 _ u.left),
      hTsub u.right, u.origin, u.one, u.br, u.cs⟩
  refine ⟨T', hu', hTsub, ?_, ?_⟩
  · intro T'' hT'' hleft
    exact hT''.1.subset_connectedComponentIn hleft
      (fun t ht => hT''.2 t ht)
  · intro t ht hp hleg
    exact not_only_of_collapse_sequence hu' ht hp hleg

/-- Normalization of a complex vector, `0` at `0`. -/
def normDir (z : ℂ) : ℂ := ((‖z‖ : ℝ) : ℂ)⁻¹ * z

theorem norm_normDir_of_ne {z : ℂ} (hz : z ≠ 0) :
    ‖normDir z‖ = 1 := by
  unfold normDir
  rw [norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem normDir_ne_zero {z : ℂ} (hz : z ≠ 0) :
    normDir z ≠ 0 :=
  fun h => by
    have := norm_normDir_of_ne hz
    rw [h, norm_zero] at this
    exact one_ne_zero this.symm

theorem continuousAt_normDir {v : ℂ} (hv : v ≠ 0) :
    ContinuousAt normDir v := by
  unfold normDir
  apply ContinuousAt.mul _ continuousAt_id
  apply ContinuousAt.inv₀ _ _
  · exact (Complex.continuous_ofReal.tendsto _).comp
      (continuous_norm.tendsto v)
  · simp [hv]

theorem normDir_ofReal_mul_pos {c : ℝ} (hc : 0 < c) (w : ℂ) :
    normDir ((c : ℂ) * w) = normDir w := by
  unfold normDir
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  by_cases hw : w = 0
  · simp [hw]
  · push_cast
    field_simp [hc.ne', hw]
    ring

theorem normDir_neg (w : ℂ) : normDir (-w) = -normDir w := by
  unfold normDir
  rw [norm_neg]
  ring

theorem normDir_ofReal_mul_neg {c : ℝ} (hc : c < 0) (w : ℂ) :
    normDir ((c : ℂ) * w) = -normDir w := by
  have h : ((c : ℂ) * w) = (((-c : ℝ) : ℂ) * (-w)) := by
    push_cast
    ring
  rw [h, normDir_ofReal_mul_pos (by linarith), normDir_neg]

theorem normDir_I_mul (w : ℂ) :
    normDir (Complex.I * w) = Complex.I * normDir w := by
  unfold normDir
  rw [norm_mul, Complex.norm_I, one_mul]
  ring

/-- Slope form of the normalized leg.  For `z > d`,
`normDir (γ z - γ d)` is the normalization of the slope
at `d`; for `z < d + 1` it is minus the normalization of
the slope at `d + 1`, using periodicity. -/
theorem normDir_eq_normDir_slope {z : ℝ} (hz : d < z) :
    normDir (γ z - γ d) = normDir (slope γ d z) := by
  have hslope : slope γ d z =
      (((z - d)⁻¹ : ℝ) : ℂ) * (γ z - γ d) := by
    simp [slope, Complex.real_smul]
  rw [hslope, normDir_ofReal_mul_pos (inv_pos.mpr (sub_pos.mpr hz))]

theorem normDir_eq_neg_normDir_slope_period_end
    (hcal : Calibrated a) {z : ℝ} (hz : z < d + 1) :
    normDir (γ z - γ d) = -normDir (slope γ (d + 1) z) := by
  have hper : γ (d + 1) = γ d := hcal.periodic d
  have hslope : slope γ (d + 1) z =
      (((z - (d + 1))⁻¹ : ℝ) : ℂ) * (γ z - γ d) := by
    simp [slope, Complex.real_smul, hper]
  rw [hslope, normDir_ofReal_mul_neg
    (inv_neg''.mpr (show z - (d + 1) < 0 by linarith) : ((z - (d + 1))⁻¹ : ℝ) < 0),
    neg_neg]

/-- Direction of `γ z - γ d` as `z ↓ d` under a nonzero
derivative at `d`: it tends to the normalized derivative.
This is the regularity input that a corner pivot fails. -/
theorem normDir_tendsto_of_hasDerivAt_left
    {v : ℂ} (hv : v ≠ 0) (hder : HasDerivAt γ v d)
    {z : ℕ → ℝ} (hz : ∀ n, d < z n)
    (hlim : Tendsto z atTop (𝓝 d)) :
    Tendsto (fun n => normDir (γ (z n) - γ d)) atTop
      (𝓝 (normDir v)) := by
  have hslope : Tendsto (fun n => slope γ d (z n)) atTop
      (𝓝 v) :=
    (hasDerivAt_iff_tendsto_slope.mp hder).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        z hlim (Eventually.of_forall fun n =>
          ne_of_gt (hz n)))
  have heq : (fun n => normDir (γ (z n) - γ d)) =
      fun n => normDir (slope γ d (z n)) :=
    funext fun n => normDir_eq_normDir_slope (hz n)
  rw [heq]
  exact (continuousAt_normDir hv).tendsto.comp hslope

/-- Derivative at the period end, from periodicity. -/
theorem hasDerivAt_period_end (hcal : Calibrated a)
    {v : ℂ} (hder : HasDerivAt γ v d) :
    HasDerivAt γ v (d + 1) := by
  have hfun : γ = fun x => γ (x - 1) := by
    funext x
    have h := hcal.periodic (x - 1)
    rwa [sub_add_cancel] at h
  rw [hfun]
  have hder' : HasDerivAt γ v ((d + 1) - 1) := by
    simpa using hder
  have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 (d + 1) := by
    simpa using (hasDerivAt_id (d + 1)).sub
      (hasDerivAt_const (d + 1) (1 : ℝ))
  have h := hder'.scomp (d + 1) hsub
  simpa using h

/-- Direction of `γ z - γ d` as `z ↑ d + 1` under a nonzero
derivative at `d`: it tends to minus the normalized
derivative, since the approach is from the left at the
period end. -/
theorem normDir_tendsto_of_hasDerivAt_right
    (hcal : Calibrated a) {v : ℂ} (hv : v ≠ 0)
    (hder : HasDerivAt γ v d)
    {z : ℕ → ℝ} (hz : ∀ n, z n < d + 1)
    (hlim : Tendsto z atTop (𝓝 (d + 1))) :
    Tendsto (fun n => normDir (γ (z n) - γ d)) atTop
      (𝓝 (-normDir v)) := by
  have hslope : Tendsto (fun n => slope γ (d + 1) (z n))
      atTop (𝓝 v) :=
    (hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_period_end hcal hder)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        z hlim (Eventually.of_forall fun n =>
          ne_of_lt (hz n)))
  have heq : (fun n => normDir (γ (z n) - γ d)) =
      fun n => -normDir (slope γ (d + 1) (z n)) :=
    funext fun n =>
      normDir_eq_neg_normDir_slope_period_end hcal (hz n)
  rw [heq]
  exact ((continuousAt_normDir hv).tendsto.comp hslope).neg

/-- Regularity at the pivot excludes collapse.  Under a
nonzero derivative at `d`, the normalized first and second
legs would both have to tend to `±normDir v` according to
their parameter modes, but they differ by a quarter-turn;
`i * w ≠ ±w` for `w ≠ 0`.  The square-corner collapse
model fails exactly this hypothesis. -/
theorem no_collapse_of_hasDerivAt (hcal : Calibrated a)
    {v : ℂ} (hv : v ≠ 0) (hder : HasDerivAt γ v d)
    {t : ℕ → Triple} (ht : ∀ n, t n ∈ wallLocus a d)
    (hleg : Tendsto (fun n => γ (t n).1) atTop (𝓝 (γ d))) :
    False := by
  obtain ⟨φ, -, hmode⟩ := collapse_parameter_modes hcal ht hleg
  have hxmem : ∀ n, d < (t (φ n)).1 ∧ (t (φ n)).1 < d + 1 := by
    intro n
    obtain ⟨⟨⟨h1, h2, h3⟩, -, -⟩, hp⟩ := ht (φ n)
    rw [hp] at h1 h3
    constructor <;> linarith
  have hymem : ∀ n, d < (t (φ n)).2.1 ∧
      (t (φ n)).2.1 < d + 1 := by
    intro n
    obtain ⟨⟨⟨h1, h2, h3⟩, -, -⟩, hp⟩ := ht (φ n)
    rw [hp] at h1 h3
    constructor <;> linarith
  have hrel : (fun n => normDir (γ (t (φ n)).2.1 - γ d)) =
      fun n => Complex.I * normDir (γ (t (φ n)).1 - γ d) := by
    funext n
    obtain ⟨⟨-, he, -⟩, hp⟩ := ht (φ n)
    rw [hp] at he
    rw [show γ (t (φ n)).2.1 - γ d =
        Complex.I * (γ (t (φ n)).1 - γ d) from he,
      normDir_I_mul]
  have hw : normDir v ≠ 0 := normDir_ne_zero hv
  have key : ∀ (sx sy : ℂ), (sx = normDir v ∨ sx = -normDir v) →
      (sy = normDir v ∨ sy = -normDir v) →
      Tendsto (fun n => normDir (γ (t (φ n)).1 - γ d)) atTop
        (𝓝 sx) →
      Tendsto (fun n => normDir (γ (t (φ n)).2.1 - γ d)) atTop
        (𝓝 sy) → False := by
    intro sx sy hsx hsy hxl hyl
    have hI : Tendsto
        (fun n => Complex.I * normDir (γ (t (φ n)).1 - γ d))
        atTop (𝓝 (Complex.I * sx)) :=
      tendsto_const_nhds.mul hxl
    rw [← hrel] at hI
    have heq : Complex.I * sx = sy :=
      tendsto_nhds_unique hI hyl
    rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl
    · have : Complex.I = 1 := by
        have h := mul_right_cancel₀ hw
          (a := Complex.I) (b := normDir v) (c := 1)
          (by simpa using heq)
        exact h
      have hre := congrArg Complex.re this
      simp at hre
    · have : Complex.I = -1 := by
        have h := mul_right_cancel₀ hw
          (a := Complex.I) (b := normDir v) (c := -1)
          (by simpa using heq)
        exact h
      have him := congrArg Complex.im this
      simp at him
    · have : Complex.I = -1 := by
        have h : Complex.I * normDir v = -normDir v := by
          linear_combination -heq
        exact mul_right_cancel₀ hw
          (a := Complex.I) (b := normDir v) (c := -1)
          (by simpa using h)
      have him := congrArg Complex.im this
      simp at him
    · have h : Complex.I * normDir v = normDir v := by
        linear_combination -heq
      have h2 := mul_right_cancel₀ hw
        (a := Complex.I) (b := normDir v) (c := 1)
        (by simpa using h)
      have hre := congrArg Complex.re h2
      simp at hre
  rcases hmode with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact key _ _ (Or.inl rfl) (Or.inl rfl)
      (normDir_tendsto_of_hasDerivAt_left hv hder
        (fun n => (hxmem n).1) hx)
      (normDir_tendsto_of_hasDerivAt_left hv hder
        (fun n => (hymem n).1) hy)
  · exact key _ _ (Or.inl rfl) (Or.inr rfl)
      (normDir_tendsto_of_hasDerivAt_left hv hder
        (fun n => (hxmem n).1) hx)
      (normDir_tendsto_of_hasDerivAt_right hcal hv hder
        (fun n => (hymem n).2) hy)
  · exact key _ _ (Or.inr rfl) (Or.inr rfl)
      (normDir_tendsto_of_hasDerivAt_right hcal hv hder
        (fun n => (hxmem n).2) hx)
      (normDir_tendsto_of_hasDerivAt_right hcal hv hder
        (fun n => (hymem n).2) hy)


/-- Global collapse is compatible with `Only` for `T` only
by living outside `T`: a collapse sequence in the global
wall locus eventually leaves every `Only` family, since
wall triples of `T` have unit leg.  So `Only` excludes
collapse in `T`, not collapse in the wall locus. -/
theorem collapse_eventually_not_mem_of_only
    (u : UnitPair A k b s d T) (w : Only T b A.r A.c s d)
    {t : ℕ → Triple} (hp : ∀ n, (t n).2.2 = d)
    (hleg : Tendsto (fun n => ‖A.γ (t n).1 - A.γ d‖)
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop, t n ∉ T := by
  have hev : ∀ᶠ n in atTop, ‖A.γ (t n).1 - A.γ d‖ < 1 / 2 :=
    hleg.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))
  filter_upwards [hev] with n hn ht
  rw [only_wall_leg_eq_one u w ht (hp n)] at hn
  norm_num at hn


end SquarePeg.CollapseExclusion
end
