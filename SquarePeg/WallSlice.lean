import SquarePeg.ParentPath

/-!
# Wall-slice compactness and prediction-height limits

Fifteenth pass (December 24).  The wall slice at pivot `d` is
the set of genuine parent triples `(x, y, d)`.  This pass asks
whether closedness/compactness of the wall slice turns a
prediction-height infimum of `0` into a limiting square,
bypassing descent and `Only`.

Pass criteria, stated in advance.  Close: the wall slice (or
its closure in the equation set) is compact enough that a
sequence of wall triples with prediction height tending to `0`
subsequentially converges to a genuine nondegenerate square,
and height infimum `0` is forced by the package.  Kill: limits
can degenerate (colliding parameters, leg tending to `0`), or
height infimum `0` is not forced.  Conditional: exact extra
hypotheses (leg floor, parameter separation) named and shown
sufficient.

Verdict: conditional, with the infimum-forcing hope killed as
a formalism.  The closure of the wall locus is compact and
every limit point is classified exactly
(`wallClosure_classification`): a parent triple (positive
height), a genuine square (height `0`, nonzero leg), or total
collapse `γ x = γ y = γ d` (height `0`, zero leg).  Hence a
height-`0` sequence subsequentially converges to a square or
to collapse (`square_or_collapse_of_height_tendsto_zero`), and
a leg floor — or parameter separation from the pivot and the
period end, via calibration — excludes collapse and gives the
square (`square_of_height_tendsto_zero_of_leg_floor`,
`square_of_height_tendsto_zero_of_separation`).  But nothing
in the wall-slice formalism forces height infimum `0`: a
finite wall locus has a positive height floor
(`exists_height_floor_of_finite`), and height positivity on
the whole closure is equivalent to a positive floor
(`exists_height_floor_of_height_pos_on_closure`).  Whether
the full `UnitPair` package plus square exclusion forces
height infimum `0`, and whether collapse sequences occur for
genuine Jordan curves in the package, remain open.  Route
(2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.WallSlice
open Set Filter Topology SidePasting Transport ParentPath KiteParent

variable {γ : ℝ → ℂ} {a : Sectors γ} {d : ℝ} {T : Set Triple}

/-- Prediction height of a triple: signed test of the fourth
corner `γ x + γ y - γ p`. -/
def height (a : Sectors γ) (t : Triple) : ℝ :=
  a.ρ (γ t.1 + γ t.2.1 - γ t.2.2)

theorem continuous_height (hγ : Continuous γ) :
    Continuous (height a) := by
  unfold height
  exact a.cr.comp
    (((hγ.comp continuous_fst).add
      (hγ.comp (continuous_fst.comp continuous_snd))).sub
      (hγ.comp (continuous_snd.comp continuous_snd)))

/-- The wall locus at pivot `d`: genuine parent triples with
pivot exactly `d`. -/
def wallLocus (a : Sectors γ) (d : ℝ) : Set Triple :=
  {t ∈ parentLocus a | t.2.2 = d}

/-- The closed wall set: non-strict order, pivot `d`, parent
equation, nonnegative height.  This is where wall-locus limit
points live. -/
def wallClosure (a : Sectors γ) (d : ℝ) : Set Triple :=
  {t | t.2.2 = d ∧ d ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ d + 1 ∧
    γ t.2.1 - γ t.2.2 = Complex.I * (γ t.1 - γ t.2.2) ∧
    0 ≤ height a t}

/-- Parameter box containing the wall locus and its closure. -/
def wallBox (d : ℝ) : Set Triple :=
  Icc d (d + 1) ×ˢ (Icc d (d + 1) ×ˢ {d})

theorem isCompact_wallBox : IsCompact (wallBox d) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)

theorem isClosed_wallBox : IsClosed (wallBox d) :=
  isClosed_Icc.prod (isClosed_Icc.prod isClosed_singleton)

theorem wallLocus_subset_wallBox :
    wallLocus a d ⊆ wallBox d := by
  rintro t ⟨⟨⟨h1, h2, h3⟩, -, -⟩, hp⟩
  rw [hp] at h1 h3
  exact ⟨⟨le_of_lt h1, by linarith⟩,
    ⟨by linarith, le_of_lt h3⟩, hp⟩

theorem wallClosure_subset_wallBox :
    wallClosure a d ⊆ wallBox d := by
  rintro t ⟨hp, h1, h2, h3, -, -⟩
  exact ⟨⟨h1, by linarith⟩, ⟨by linarith, h3⟩, hp⟩

theorem isClosed_wallClosure (hγ : Continuous γ) :
    IsClosed (wallClosure a d) := by
  have hc1 : Continuous fun t : Triple => t.1 := continuous_fst
  have hc2 : Continuous fun t : Triple => t.2.1 :=
    continuous_fst.comp continuous_snd
  have hc3 : Continuous fun t : Triple => t.2.2 :=
    continuous_snd.comp continuous_snd
  have heq : IsClosed {t : Triple |
      γ t.2.1 - γ t.2.2 =
        Complex.I * (γ t.1 - γ t.2.2)} :=
    isClosed_eq
      ((hγ.comp hc2).sub (hγ.comp hc3))
      (continuous_const.mul ((hγ.comp hc1).sub (hγ.comp hc3)))
  have hh : IsClosed {t : Triple | 0 ≤ height a t} :=
    isClosed_le continuous_const (continuous_height hγ)
  unfold wallClosure
  simp only [setOf_and]
  exact (isClosed_eq hc3 continuous_const).inter
    ((isClosed_le continuous_const hc1).inter
      ((isClosed_le hc1 hc2).inter
        ((isClosed_le hc2
          (continuous_const.add continuous_const)).inter
          (heq.inter hh))))

theorem isCompact_wallClosure (hγ : Continuous γ) :
    IsCompact (wallClosure a d) :=
  isCompact_wallBox.of_isClosed_subset
    (isClosed_wallClosure hγ) wallClosure_subset_wallBox

theorem wallLocus_subset_wallClosure :
    wallLocus a d ⊆ wallClosure a d := by
  rintro t ⟨⟨⟨h1, h2, h3⟩, he, hh⟩, hp⟩
  rw [hp] at h1 h3
  exact ⟨hp, le_of_lt h1, le_of_lt h2, le_of_lt h3, he,
    le_of_lt hh⟩

theorem closure_wallLocus_subset_wallClosure
    (hγ : Continuous γ) :
    closure (wallLocus a d) ⊆ wallClosure a d :=
  closure_minimal wallLocus_subset_wallClosure
    (isClosed_wallClosure hγ)

theorem isCompact_closure_wallLocus (_hγ : Continuous γ) :
    IsCompact (closure (wallLocus a d)) :=
  isCompact_wallBox.of_isClosed_subset isClosed_closure
    (closure_minimal wallLocus_subset_wallBox isClosed_wallBox)

/-- Height zero with nonzero leg is a genuine square: the
prediction lies on the curve and completes
`γ d, γ x, γ y, pred`.  Order plays no role. -/
theorem square_of_wallClosure_height_eq_zero
    {t : Triple} (ht : t ∈ wallClosure a d)
    (h0 : height a t = 0) (hleg : γ t.1 ≠ γ d) :
    Exchange.HasCenteredSquare (range γ) := by
  obtain ⟨hp, -, -, -, he, -⟩ := ht
  have hpred : γ t.1 + γ t.2.1 - γ t.2.2 ∈ range γ :=
    (a.boundary _).mp h0
  have hu : γ t.1 - γ d ≠ 0 := sub_ne_zero.mpr hleg
  refine ⟨γ d + (1 + Complex.I) * (γ t.1 - γ d) / 2,
    (1 - Complex.I) * (γ t.1 - γ d) / 2,
    div_ne_zero (mul_ne_zero (by
      intro h
      have hre := congrArg Complex.re h
      simp at hre) hu) (by norm_num), ?_, ?_, ?_, ?_⟩
  · have h : γ d + (1 + Complex.I) * (γ t.1 - γ d) / 2 +
        (1 - Complex.I) * (γ t.1 - γ d) / 2 = γ t.1 := by ring
    rw [h]; exact mem_range_self _
  · have h : γ d + (1 + Complex.I) * (γ t.1 - γ d) / 2 +
        Complex.I * ((1 - Complex.I) * (γ t.1 - γ d) / 2) =
        γ t.1 + γ t.2.1 - γ t.2.2 := by
      rw [hp] at he ⊢
      linear_combination -he - (γ t.1 - γ d) / 2 * Complex.I_mul_I
    rw [h]; exact hpred
  · have h : γ d + (1 + Complex.I) * (γ t.1 - γ d) / 2 -
        (1 - Complex.I) * (γ t.1 - γ d) / 2 = γ t.2.1 := by
      rw [hp] at he
      linear_combination -he
    rw [h]; exact mem_range_self _
  · have h : γ d + (1 + Complex.I) * (γ t.1 - γ d) / 2 -
        Complex.I * ((1 - Complex.I) * (γ t.1 - γ d) / 2) =
        γ d := by
      linear_combination (γ t.1 - γ d) / 2 * Complex.I_mul_I
    rw [h]; exact mem_range_self _

/-- Zero leg collapses everything: both marks and the
prediction equal the pivot point, so height is zero. -/
theorem collapse_of_wallClosure_leg_eq_zero
    {t : Triple} (ht : t ∈ wallClosure a d)
    (hleg : γ t.1 = γ d) :
    γ t.2.1 = γ d ∧ height a t = 0 := by
  obtain ⟨hp, -, -, -, he, -⟩ := ht
  have hy : γ t.2.1 = γ d := by
    have : γ t.2.1 - γ d = 0 := by
      rw [hp] at he
      rw [hleg, sub_self, mul_zero] at he
      exact he
    exact sub_eq_zero.mp this
  refine ⟨hy, ?_⟩
  unfold height
  rw [hp, hleg, hy]
  have : γ d + γ d - γ d = γ d := by ring
  rw [this]
  exact (a.boundary _).mpr (mem_range_self d)

/-- Positive height at a closed-wall point forces strict
order (calibration excludes the boundary identifications),
so the point is a genuine parent triple. -/
theorem parentTriple_of_wallClosure_height_pos
    (hcal : Calibrated a) {t : Triple}
    (ht : t ∈ wallClosure a d) (hpos : 0 < height a t) :
    ParentTriple a t := by
  obtain ⟨hp, h1, h2, h3, he, -⟩ := ht
  have hleg : γ t.1 ≠ γ d := by
    intro hleg
    exact absurd (collapse_of_wallClosure_leg_eq_zero
      ⟨hp, h1, h2, h3, he, le_of_lt hpos⟩ hleg).2
      (ne_of_gt hpos)
  have hdx : d < t.1 := by
    rcases eq_or_lt_of_le h1 with h | h
    · exact absurd (h ▸ rfl : γ t.1 = γ d) hleg
    · exact h
  have hxy : t.1 < t.2.1 := by
    rcases eq_or_lt_of_le h2 with h | h
    · exfalso
      apply hleg
      have he' : γ t.1 - γ d = Complex.I * (γ t.1 - γ d) := by
        rw [hp] at he
        rw [← h] at he
        exact he
      have : (1 - Complex.I) * (γ t.1 - γ d) = 0 := by
        linear_combination he'
      have hne : (1 - Complex.I) ≠ 0 := by
        intro hh
        have hre := congrArg Complex.re hh
        simp at hre
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp this).resolve_left hne)
    · exact h
  have hyd : t.2.1 < d + 1 := by
    rcases eq_or_lt_of_le h3 with h | h
    · exfalso
      apply hleg
      have hy : γ t.2.1 = γ d := by
        rw [h]
        exact hcal.periodic d
      rw [hp] at he
      rw [hy, sub_self] at he
      have : Complex.I * (γ t.1 - γ d) = 0 := he.symm
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp this).resolve_left Complex.I_ne_zero)
    · exact h
  exact ⟨⟨hp ▸ hdx, hxy, hp ▸ hyd⟩, he, hpos⟩

/-- Exact classification of closed-wall limit points:
collapse, genuine square, or genuine parent triple. -/
theorem wallClosure_classification (hcal : Calibrated a)
    {t : Triple} (ht : t ∈ wallClosure a d) :
    (γ t.1 = γ d ∧ γ t.2.1 = γ d ∧ height a t = 0) ∨
    Exchange.HasCenteredSquare (range γ) ∨
    ParentTriple a t := by
  rcases eq_or_lt_of_le ht.2.2.2.2.2 with h0 | hpos
  · by_cases hleg : γ t.1 = γ d
    · obtain ⟨hy, hh⟩ :=
        collapse_of_wallClosure_leg_eq_zero ht hleg
      exact Or.inl ⟨hleg, hy, hh⟩
    · exact Or.inr (Or.inl
        (square_of_wallClosure_height_eq_zero ht h0.symm hleg))
  · exact Or.inr (Or.inr
      (parentTriple_of_wallClosure_height_pos hcal ht hpos))

/-- A wall-locus sequence with height tending to zero
subsequentially converges to a square or to total collapse.
Compactness gives the subsequence; classification does the
rest.  Collapse is the only escape. -/
theorem square_or_collapse_of_height_tendsto_zero
    (hcal : Calibrated a) {t : ℕ → Triple}
    (ht : ∀ n, t n ∈ wallLocus a d)
    (hh : Tendsto (fun n => height a (t n)) atTop (𝓝 0)) :
    Exchange.HasCenteredSquare (range γ) ∨
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => γ (t (φ n)).1) atTop (𝓝 (γ d)) := by
  obtain ⟨u, hu, φ, hφ, hlim⟩ :=
    (isCompact_closure_wallLocus hcal.cont).tendsto_subseq
      (fun n => subset_closure (ht n))
  have hu' : u ∈ wallClosure a d :=
    closure_wallLocus_subset_wallClosure hcal.cont hu
  have hheight : Tendsto (fun n => height a (t (φ n)))
      atTop (𝓝 (height a u)) :=
    ((continuous_height hcal.cont).tendsto u).comp hlim
  have hheight0 : height a u = 0 :=
    tendsto_nhds_unique hheight (hh.comp hφ.tendsto_atTop)
  rcases wallClosure_classification hcal hu' with
    ⟨hleg, -, -⟩ | hsq | hpar
  · right
    refine ⟨φ, hφ, ?_⟩
    have hx : Tendsto (fun n => (t (φ n)).1) atTop (𝓝 u.1) :=
      (continuous_fst.tendsto u).comp hlim
    have := (hcal.cont.tendsto u.1).comp hx
    rwa [hleg] at this
  · exact Or.inl hsq
  · exact absurd hheight0 (ne_of_gt hpar.2.2)

/-- A leg floor excludes collapse: height tending to zero
along wall triples with legs bounded below gives a genuine
square.  The leg floor is the exact extra hypothesis. -/
theorem square_of_height_tendsto_zero_of_leg_floor
    (hcal : Calibrated a) {t : ℕ → Triple} {ε : ℝ}
    (hε : 0 < ε) (ht : ∀ n, t n ∈ wallLocus a d)
    (hfloor : ∀ n, ε ≤ ‖γ (t n).1 - γ d‖)
    (hh : Tendsto (fun n => height a (t n)) atTop (𝓝 0)) :
    Exchange.HasCenteredSquare (range γ) := by
  rcases square_or_collapse_of_height_tendsto_zero hcal ht hh with
    hsq | ⟨φ, -, hlim⟩
  · exact hsq
  · exfalso
    have hnorm : Tendsto (fun n => ‖γ (t (φ n)).1 - γ d‖)
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun n => γ (t (φ n)).1 - γ d)
          atTop (𝓝 0) := by
        simpa using hlim.sub (tendsto_const_nhds (x := γ d))
      simpa using (continuous_norm.tendsto 0).comp hsub
    have hle : ε ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hnorm
        (Eventually.of_forall fun n => hfloor (φ n))
    linarith

/-- Parameter separation from the pivot and the period end
gives a leg floor, by calibration and compactness.  Hence
height tending to zero along separated wall triples gives a
genuine square. -/
theorem square_of_height_tendsto_zero_of_separation
    (hcal : Calibrated a) {t : ℕ → Triple} {ε : ℝ}
    (hε : 0 < ε) (ht : ∀ n, t n ∈ wallLocus a d)
    (hsep : ∀ n, d + ε ≤ (t n).1 ∧ (t n).1 ≤ d + 1 - ε)
    (hh : Tendsto (fun n => height a (t n)) atTop (𝓝 0)) :
    Exchange.HasCenteredSquare (range γ) := by
  have hε2 : ε ≤ 1 / 2 := by
    have h := (hsep 0).1
    have h' := (hsep 0).2
    linarith
  obtain ⟨x₀, hx₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn
      (s := Icc (d + ε) (d + 1 - ε))
      (f := fun x => ‖γ x - γ d‖)
      ⟨d + ε, left_mem_Icc.mpr (by linarith)⟩
      ((hcal.cont.sub continuous_const).norm.continuousOn)
  have hpos : 0 < ‖γ x₀ - γ d‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    exact (hcal.ne (u := d) (v := x₀)
      (by linarith [hx₀.1]) (by linarith [hx₀.2])).symm
  apply square_of_height_tendsto_zero_of_leg_floor hcal hpos ht
    _ hh
  intro n
  exact hmin ⟨(hsep n).1, (hsep n).2⟩

/-- Height positivity on the whole closure is equivalent
to a positive height floor on the wall locus: compactness
attains the minimum.  So height infimum zero holds exactly
when the closure meets the height-zero set, i.e. (by
classification) a square limit or a collapse point. -/
theorem exists_height_floor_of_height_pos_on_closure
    (hγ : Continuous γ)
    (hpos : ∀ t ∈ closure (wallLocus a d), 0 < height a t) :
    ∃ ε > 0, ∀ t ∈ wallLocus a d, ε ≤ height a t := by
  by_cases hne : (closure (wallLocus a d)).Nonempty
  · obtain ⟨u, hu, hmin⟩ :=
      (isCompact_closure_wallLocus hγ).exists_isMinOn hne
        (continuous_height hγ).continuousOn
    exact ⟨height a u, hpos u hu,
      fun t ht => hmin (subset_closure ht)⟩
  · exact ⟨1, one_pos, fun t ht =>
      absurd ⟨t, subset_closure ht⟩ hne⟩

/-- A finite wall locus has a positive height floor.  In
particular height infimum zero is not forced by the
wall-slice formalism alone: finiteness is consistent with
everything proved here, and any forcing argument must use
genuine package geometry beyond compactness. -/
theorem exists_height_floor_of_finite
    (hfin : (wallLocus a d).Finite) :
    ∃ ε > 0, ∀ t ∈ wallLocus a d, ε ≤ height a t := by
  by_cases hne : (wallLocus a d).Nonempty
  · obtain ⟨u, hu, hmin⟩ :=
      hfin.exists_minimalFor (height a) _ hne
    refine ⟨height a u, hu.1.2.2, fun t ht => ?_⟩
    rcases le_total (height a u) (height a t) with h | h
    · exact h
    · exact hmin ht h
  · exact ⟨1, one_pos, fun t ht => absurd ⟨t, ht⟩ hne⟩

/-- Dichotomy for the wall locus: either height has a
positive floor, or there is a height-zero sequence, which
then yields a square or a collapse subsequence.  Nothing in
compactness alone decides which branch holds. -/
theorem height_floor_or_square_or_collapse
    (hcal : Calibrated a) :
    (∃ ε > 0, ∀ t ∈ wallLocus a d, ε ≤ height a t) ∨
    Exchange.HasCenteredSquare (range γ) ∨
    ∃ (t : ℕ → Triple) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, t n ∈ wallLocus a d) ∧
      Tendsto (fun n => height a (t n)) atTop (𝓝 0) ∧
      Tendsto (fun n => γ (t (φ n)).1) atTop (𝓝 (γ d)) := by
  by_cases hfloor :
      ∃ ε > 0, ∀ t ∈ wallLocus a d, ε ≤ height a t
  · exact Or.inl hfloor
  · right
    have hseq : ∀ n : ℕ, ∃ t ∈ wallLocus a d,
        height a t < 1 / (n + 1 : ℝ) := by
      intro n
      by_contra hcon
      push_neg at hcon
      exact hfloor ⟨1 / (n + 1 : ℝ), by positivity,
        fun t ht => hcon t ht⟩
    choose t ht hlt using hseq
    have hh : Tendsto (fun n => height a (t n)) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => le_of_lt (ht n).1.2.2)
      · intro n
        exact le_of_lt (hlt n)
      · exact tendsto_one_div_add_atTop_nhds_zero_nat
    rcases square_or_collapse_of_height_tendsto_zero hcal ht hh with
      hsq | ⟨φ, hφ, hlim⟩
    · exact Or.inl hsq
    · exact Or.inr ⟨t, φ, hφ, ht, hh, hlim⟩

/-- A positive height floor gives a leg floor: on the
compact closure height stays above the floor, so the leg
norm, which vanishes only at collapse points of height
zero, attains a positive minimum.  The positive-infimum
branch is therefore a protected slice, not merely a
numerical accident. -/
theorem exists_leg_floor_of_height_floor
    (hcal : Calibrated a) {ε : ℝ} (hε : 0 < ε)
    (hfloor : ∀ t ∈ wallLocus a d, ε ≤ height a t) :
    ∃ δ > 0, ∀ t ∈ wallLocus a d, δ ≤ ‖γ t.1 - γ d‖ := by
  have hclosed : ∀ t ∈ closure (wallLocus a d),
      ε ≤ height a t := by
    have hsub : wallLocus a d ⊆ {t | ε ≤ height a t} :=
      fun t ht => hfloor t ht
    exact closure_minimal hsub
      (isClosed_le continuous_const
        (continuous_height hcal.cont))
  by_cases hne : (closure (wallLocus a d)).Nonempty
  · obtain ⟨u, hu, hmin⟩ :=
      (isCompact_closure_wallLocus hcal.cont).exists_isMinOn hne
        (f := fun t : Triple => ‖γ t.1 - γ d‖)
        (((hcal.cont.comp continuous_fst).sub
          continuous_const).norm.continuousOn)
    have hpos : 0 < ‖γ u.1 - γ d‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro hleg
      have hu' : u ∈ wallClosure a d :=
        closure_wallLocus_subset_wallClosure hcal.cont hu
      have h0 := (collapse_of_wallClosure_leg_eq_zero hu' hleg).2
      have := hclosed u hu
      linarith
    exact ⟨‖γ u.1 - γ d‖, hpos,
      fun t ht => hmin (subset_closure ht)⟩
  · exact ⟨1, one_pos, fun t ht =>
      absurd ⟨t, subset_closure ht⟩ hne⟩

/-- Conversely, a leg floor on the wall locus gives a
height floor or a square: otherwise the height-zero
sequence from the dichotomy collapses, contradicting the
floor.  Under square exclusion, height infimum zero on the
wall locus is therefore exactly leg collapse. -/
theorem height_floor_or_square_of_leg_floor
    (hcal : Calibrated a) {δ : ℝ} (hδ : 0 < δ)
    (hfloor : ∀ t ∈ wallLocus a d, δ ≤ ‖γ t.1 - γ d‖) :
    (∃ ε > 0, ∀ t ∈ wallLocus a d, ε ≤ height a t) ∨
    Exchange.HasCenteredSquare (range γ) := by
  rcases height_floor_or_square_or_collapse hcal with
    h | h | ⟨t, φ, -, ht, -, hlim⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have hnorm : Tendsto (fun n => ‖γ (t (φ n)).1 - γ d‖)
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun n => γ (t (φ n)).1 - γ d)
          atTop (𝓝 0) := by
        simpa using hlim.sub (tendsto_const_nhds (x := γ d))
      simpa using (continuous_norm.tendsto 0).comp hsub
    have hle : δ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hnorm
        (Eventually.of_forall fun n => hfloor _ (ht (φ n)))
    linarith


end SquarePeg.WallSlice
end
