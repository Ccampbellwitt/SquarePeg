import SquarePeg.SignCoherence

/-!
# Component-end dichotomy for the maximal parent component

Eighteenth pass (December 24).  The maximal parent family is
the connected component `C` of the parent locus at the left
wall parent.  Earlier passes showed maximality includes the
collapse end rather than excluding it (pass 16), and that
sign coherence is the exact weakening of `Only` the common
conclusion consumes but is not produced by package formalism
(pass 17).  This pass asks whether classifying the ends of
`C` -- the points of `closure C` outside `C`, modulo period
translation -- and using square exclusion essentially,
produces sign coherence, an `Only` subfamily, or the common
half.

Pass criteria, stated in advance.  Close: the maximal
component is compact/closed with controlled ends, or an
escaping sequence yields a square or leg collapse, and under
square exclusion the end classification yields sign
coherence / `Only` subfamily / common half or a
contradiction.  Kill: ends can be wild, or end control is
compatible with sign incoherence, by formalized model.
Conditional: exact extra hypotheses named and shown
sufficient.

Verdict: conditional, with the payoff killed as a formalism.
The end classification itself is exact and clean
(`closedLocus_classification`, `end_classification`): a
component is closed in the locus
(`closure_component_inter_parentLocus`), so every end is
outside the locus and is collapse or square; under square
exclusion ends are collapse-only
(`end_collapse_of_no_square`), and square exclusion plus no
collapse points in the closure gives a closed component
(`component_isClosed_of_no_square_no_collapse`).  Bounded-pivot
sequences subsequentially converge in the component or to a
classified end (`exists_subseq_tendsto_component_or_end`);
the only other escape is pivot drift, and pivot wrapping
produces only an extra wall triple in the locus, with no
payoff (`exists_wall_triple_of_pivot_wrap`).  But end control
does not buy coherence: the sine arc is compact, hence has
no ends at all, yet is sign-incoherent with no `Only`
subfamily (`signFamily_compact_no_ends_not_signCoherent`).
The dichotomy is therefore nearly tautological as a route to
the common half: it classifies how the maximal component can
fail to be closed, and square exclusion restricts that to
collapse, but neither closedness nor collapse-only ends
implies sign coherence.  Whether a genuine maximal component
with square exclusion (and `NoExtra`) must be sign-coherent
is the same open problem as pass 17.  Route (2), C4, and
ROOT remain open.
-/

noncomputable section
namespace SquarePeg.ComponentEnds
open Set Filter Topology SidePasting Transport Mirror Nested
  ParentPath WallSlice SignCoherence FailureDescent

variable {γ : ℝ → ℂ} {a : Sectors γ}
variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- The closed parent locus: non-strict order, parent
equation, nonnegative prediction height, at a varying pivot.
This is where limit points of the parent locus live; the
wall closure of pass 15 is its pivot-`d` slice. -/
def closedLocus (a : Sectors γ) : Set Triple :=
  {t | t.2.2 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 + 1 ∧
    γ t.2.1 - γ t.2.2 = Complex.I * (γ t.1 - γ t.2.2) ∧
    0 ≤ height a t}

/-- A collapse point: both marks have the pivot value, so
calibration forces each mark parameter to a period endpoint
relative to the pivot.  The three modes are left, wrap, and
right, as in `collapse_parameter_modes`. -/
def IsCollapsePoint (γ : ℝ → ℂ) (t : Triple) : Prop :=
  γ t.1 = γ t.2.2 ∧ γ t.2.1 = γ t.2.2 ∧
    (t.1 = t.2.2 ∨ t.1 = t.2.2 + 1) ∧
    (t.2.1 = t.2.2 ∨ t.2.1 = t.2.2 + 1)

theorem parentLocus_subset_closedLocus :
    parentLocus a ⊆ closedLocus a := by
  rintro t ⟨⟨h1, h2, h3⟩, he, hh⟩
  exact ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3, he,
    le_of_lt hh⟩

theorem isClosed_closedLocus (hγ : Continuous γ) :
    IsClosed (closedLocus a) := by
  have hc1 : Continuous fun t : Triple => t.1 :=
    continuous_fst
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
  unfold closedLocus
  simp only [setOf_and]
  exact (isClosed_le hc3 hc1).inter
    ((isClosed_le hc1 hc2).inter
      ((isClosed_le hc2 (hc3.add continuous_const)).inter
        (heq.inter hh)))

theorem closure_parentLocus_subset_closedLocus
    (hγ : Continuous γ) :
    closure (parentLocus a) ⊆ closedLocus a :=
  closure_minimal parentLocus_subset_closedLocus
    (isClosed_closedLocus hγ)

/-- Height zero with nonzero leg is a genuine square, at a
varying pivot: the prediction lies on the curve and completes
`γ p, γ x, γ y, pred`.  This generalizes
`square_of_wallClosure_height_eq_zero` off the wall. -/
theorem square_of_closedLocus_height_eq_zero
    {t : Triple} (ht : t ∈ closedLocus a)
    (h0 : height a t = 0) (hleg : γ t.1 ≠ γ t.2.2) :
    Exchange.HasCenteredSquare (range γ) := by
  obtain ⟨-, -, -, he, -⟩ := ht
  have hpred : γ t.1 + γ t.2.1 - γ t.2.2 ∈ range γ :=
    (a.boundary _).mp h0
  have hu : γ t.1 - γ t.2.2 ≠ 0 := sub_ne_zero.mpr hleg
  refine ⟨γ t.2.2 + (1 + Complex.I) * (γ t.1 - γ t.2.2) / 2,
    (1 - Complex.I) * (γ t.1 - γ t.2.2) / 2,
    div_ne_zero (mul_ne_zero (by
      intro h
      have hre := congrArg Complex.re h
      simp at hre) hu) (by norm_num), ?_, ?_, ?_, ?_⟩
  · have h : γ t.2.2 + (1 + Complex.I) * (γ t.1 - γ t.2.2) / 2 +
        (1 - Complex.I) * (γ t.1 - γ t.2.2) / 2 = γ t.1 := by
      ring
    rw [h]; exact mem_range_self _
  · have h : γ t.2.2 + (1 + Complex.I) * (γ t.1 - γ t.2.2) / 2 +
        Complex.I * ((1 - Complex.I) * (γ t.1 - γ t.2.2) / 2) =
        γ t.1 + γ t.2.1 - γ t.2.2 := by
      linear_combination -he - (γ t.1 - γ t.2.2) / 2 *
        Complex.I_mul_I
    rw [h]; exact hpred
  · have h : γ t.2.2 + (1 + Complex.I) * (γ t.1 - γ t.2.2) / 2 -
        (1 - Complex.I) * (γ t.1 - γ t.2.2) / 2 = γ t.2.1 := by
      linear_combination -he
    rw [h]; exact mem_range_self _
  · have h : γ t.2.2 + (1 + Complex.I) * (γ t.1 - γ t.2.2) / 2 -
        Complex.I * ((1 - Complex.I) * (γ t.1 - γ t.2.2) / 2) =
        γ t.2.2 := by
      linear_combination (γ t.1 - γ t.2.2) / 2 *
        Complex.I_mul_I
    rw [h]; exact mem_range_self _

/-- Zero leg collapses everything: both marks and the
prediction equal the pivot point, so height is zero. -/
theorem collapse_of_closedLocus_leg_eq_zero
    {t : Triple} (ht : t ∈ closedLocus a)
    (hleg : γ t.1 = γ t.2.2) :
    γ t.2.1 = γ t.2.2 ∧ height a t = 0 := by
  obtain ⟨-, -, -, he, -⟩ := ht
  have hy : γ t.2.1 = γ t.2.2 := by
    have : γ t.2.1 - γ t.2.2 = 0 := by
      rw [hleg, sub_self, mul_zero] at he
      exact he
    exact sub_eq_zero.mp this
  refine ⟨hy, ?_⟩
  unfold WallSlice.height
  rw [hleg, hy]
  have : γ t.2.2 + γ t.2.2 - γ t.2.2 = γ t.2.2 := by ring
  rw [this]
  exact (a.boundary _).mpr (mem_range_self _)

/-- Positive height at a closed-locus point forces strict
order (calibration excludes the boundary identifications),
so the point is a genuine parent triple.  Order-boundary
limits with positive height do not exist. -/
theorem parentLocus_of_closedLocus_height_pos
    (hcal : Calibrated a) {t : Triple}
    (ht : t ∈ closedLocus a) (hpos : 0 < height a t) :
    t ∈ parentLocus a := by
  obtain ⟨h1, h2, h3, he, -⟩ := ht
  have hleg : γ t.1 ≠ γ t.2.2 := by
    intro hleg
    exact absurd (collapse_of_closedLocus_leg_eq_zero
      ⟨h1, h2, h3, he, le_of_lt hpos⟩ hleg).2
      (ne_of_gt hpos)
  have hpx : t.2.2 < t.1 := by
    rcases eq_or_lt_of_le h1 with h | h
    · exact absurd (h ▸ rfl : γ t.1 = γ t.2.2) hleg
    · exact h
  have hxy : t.1 < t.2.1 := by
    rcases eq_or_lt_of_le h2 with h | h
    · exfalso
      apply hleg
      have he' : γ t.1 - γ t.2.2 =
          Complex.I * (γ t.1 - γ t.2.2) := by
        rw [← h] at he
        exact he
      have hzero : (1 - Complex.I) * (γ t.1 - γ t.2.2) = 0 := by
        linear_combination he'
      have hne : (1 - Complex.I) ≠ 0 := by
        intro hh
        have hre := congrArg Complex.re hh
        simp at hre
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp hzero).resolve_left hne)
    · exact h
  have hyp : t.2.1 < t.2.2 + 1 := by
    rcases eq_or_lt_of_le h3 with h | h
    · exfalso
      apply hleg
      have hy : γ t.2.1 = γ t.2.2 := by
        rw [h]
        exact hcal.periodic t.2.2
      rw [hy, sub_self] at he
      have hzero : Complex.I * (γ t.1 - γ t.2.2) = 0 :=
        he.symm
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero)
    · exact h
  exact ⟨⟨hpx, hxy, hyp⟩, he, hpos⟩

/-- Exact classification of closed-locus points, at a varying
pivot: collapse (with endpoint parameter modes), a genuine
square, or a genuine parent triple.  There is no fourth
end type: order-boundary and height-zero are the same
phenomenon, and both are collapse or square. -/
theorem closedLocus_classification (hcal : Calibrated a)
    {t : Triple} (ht : t ∈ closedLocus a) :
    (IsCollapsePoint γ t ∧ height a t = 0) ∨
    Exchange.HasCenteredSquare (range γ) ∨
    t ∈ parentLocus a := by
  rcases eq_or_lt_of_le ht.2.2.2.2 with h0 | hpos
  · by_cases hleg : γ t.1 = γ t.2.2
    · obtain ⟨hy, hh⟩ :=
        collapse_of_closedLocus_leg_eq_zero ht hleg
      obtain ⟨h1, h2, h3, -, -⟩ := ht
      have hend : ∀ z : ℝ, t.2.2 ≤ z → z ≤ t.2.2 + 1 →
          γ z = γ t.2.2 → z = t.2.2 ∨ z = t.2.2 + 1 := by
        intro z hz1 hz2 hz
        rcases eq_or_lt_of_le hz1 with h | h
        · exact Or.inl h.symm
        rcases eq_or_lt_of_le hz2 with h' | h'
        · exact Or.inr h'
        · exact absurd hz.symm
            (hcal.ne (u := t.2.2) (v := z) (by linarith)
              (by linarith))
      exact Or.inl ⟨⟨hleg, hy,
        hend t.1 h1 (by linarith) hleg,
        hend t.2.1 (by linarith) h3 hy⟩, hh⟩
    · exact Or.inr (Or.inl
        (square_of_closedLocus_height_eq_zero ht h0.symm hleg))
  · exact Or.inr (Or.inr
      (parentLocus_of_closedLocus_height_pos hcal ht hpos))

/-- The maximal parent component at a `UnitPair`: the
connected component of the parent locus at the left wall
parent.  This is the family `maximal_family_contains_collapse`
produced existentially in pass 16. -/
def maximalComponent (A : Reading) (k : Sectors A.γ)
    (b d : ℝ) : Set Triple :=
  connectedComponentIn (parentLocus k) (b, A.c, d)

theorem maximalComponent_unitPair (u : UnitPair A k b s d T) :
    UnitPair A k b s d (maximalComponent A k b d) := by
  have hsub : T ⊆ maximalComponent A k b d :=
    u.parents.1.subset_connectedComponentIn u.left
      (fun t ht => u.parents.2 t ht)
  exact ⟨u.calibrated,
    ⟨isPreconnected_connectedComponentIn,
      fun t ht => connectedComponentIn_subset (parentLocus k)
        (b, A.c, d) ht⟩,
    mem_connectedComponentIn (u.parents.2 _ u.left),
    hsub u.right, u.origin, u.one, u.br, u.cs⟩

theorem subset_maximalComponent (u : UnitPair A k b s d T) :
    T ⊆ maximalComponent A k b d :=
  u.parents.1.subset_connectedComponentIn u.left
    (fun t ht => u.parents.2 t ht)

theorem maximalComponent_maximal (_u : UnitPair A k b s d T)
    {T'' : Set Triple} (hT'' : Parents k T'')
    (hleft : (b, A.c, d) ∈ T'') :
    T'' ⊆ maximalComponent A k b d :=
  hT''.1.subset_connectedComponentIn hleft
    (fun t ht => hT''.2 t ht)

/-- A component of the parent locus is closed in the locus:
a limit point of the component that is itself a parent
triple already lies in the component, since adjoining it
keeps the set preconnected.  Ends are therefore genuinely
outside the locus, never another component. -/
theorem closure_component_inter_parentLocus
    {t₀ : Triple} (ht₀ : t₀ ∈ parentLocus a) :
    closure (connectedComponentIn (parentLocus a) t₀) ∩
        parentLocus a =
      connectedComponentIn (parentLocus a) t₀ := by
  apply Subset.antisymm
  · rintro q ⟨hqclosure, hqL⟩
    have hpre : IsPreconnected
        (insert q (connectedComponentIn (parentLocus a) t₀)) :=
      isPreconnected_connectedComponentIn.subset_closure
        (subset_insert _ _)
        (insert_subset hqclosure subset_closure)
    have hsub := hpre.subset_connectedComponentIn
      (mem_insert_of_mem _ (mem_connectedComponentIn ht₀))
      (insert_subset hqL (connectedComponentIn_subset _ _))
    exact hsub (mem_insert q _)
  · intro q hq
    exact ⟨subset_closure hq,
      connectedComponentIn_subset _ _ hq⟩

/-- End classification: every end point of a locus component
-- a closure point outside the component -- is a collapse
point or witnesses a genuine square.  Under square
exclusion, ends are collapse-only.  This is the full
content of the dichotomy at the level of the locus; whether
it buys coherence is a separate question, answered below. -/
theorem end_classification (hcal : Calibrated a)
    {t₀ q : Triple} (ht₀ : t₀ ∈ parentLocus a)
    (hq : q ∈ closure (connectedComponentIn (parentLocus a) t₀))
    (hqC : q ∉ connectedComponentIn (parentLocus a) t₀) :
    (IsCollapsePoint γ q ∧ height a q = 0) ∨
    Exchange.HasCenteredSquare (range γ) := by
  have hqclosed : q ∈ closedLocus a :=
    closure_parentLocus_subset_closedLocus hcal.cont
      (closure_mono (connectedComponentIn_subset _ _) hq)
  rcases closedLocus_classification hcal hqclosed with
    hcol | hsq | hpar
  · exact Or.inl hcol
  · exact Or.inr hsq
  · exfalso
    apply hqC
    have : q ∈ closure (connectedComponentIn (parentLocus a) t₀) ∩
        parentLocus a := ⟨hq, hpar⟩
    rwa [closure_component_inter_parentLocus ht₀] at this

theorem end_collapse_of_no_square (hcal : Calibrated a)
    (hnosq : ¬ Exchange.HasCenteredSquare (range γ))
    {t₀ q : Triple} (ht₀ : t₀ ∈ parentLocus a)
    (hq : q ∈ closure (connectedComponentIn (parentLocus a) t₀))
    (hqC : q ∉ connectedComponentIn (parentLocus a) t₀) :
    IsCollapsePoint γ q ∧ height a q = 0 :=
  (end_classification hcal ht₀ hq hqC).resolve_right hnosq

/-- The component-end dichotomy, packaged: either the
component is closed, or it has an end, which is collapse or
square.  Note what this does not say: closedness of the
component is not sign coherence, as the arc model below
shows. -/
theorem component_closed_or_end (hcal : Calibrated a)
    {t₀ : Triple} (ht₀ : t₀ ∈ parentLocus a) :
    IsClosed (connectedComponentIn (parentLocus a) t₀) ∨
    ∃ q ∈ closure (connectedComponentIn (parentLocus a) t₀),
      q ∉ connectedComponentIn (parentLocus a) t₀ ∧
      ((IsCollapsePoint γ q ∧ height a q = 0) ∨
        Exchange.HasCenteredSquare (range γ)) := by
  by_cases hclosed :
      IsClosed (connectedComponentIn (parentLocus a) t₀)
  · exact Or.inl hclosed
  · right
    obtain ⟨q, hq, hqC⟩ : ∃ q ∈
        closure (connectedComponentIn (parentLocus a) t₀),
        q ∉ connectedComponentIn (parentLocus a) t₀ := by
      by_contra hcon
      push_neg at hcon
      exact hclosed (closure_subset_iff_isClosed.mp hcon)
    exact ⟨q, hq, hqC, end_classification hcal ht₀ hq hqC⟩

/-- Conditional closedness: square exclusion plus absence of
collapse points in the closure makes the component closed.
The collapse-absence hypothesis is exactly what regularity
at every pivot would supply (pass 16, wall version); mere
continuity does not, by the polygonal construction. -/
theorem component_isClosed_of_no_square_no_collapse
    (hcal : Calibrated a)
    (hnosq : ¬ Exchange.HasCenteredSquare (range γ))
    {t₀ : Triple} (ht₀ : t₀ ∈ parentLocus a)
    (hnocol : ∀ q ∈
      closure (connectedComponentIn (parentLocus a) t₀),
      ¬ IsCollapsePoint γ q) :
    IsClosed (connectedComponentIn (parentLocus a) t₀) := by
  rcases component_closed_or_end hcal ht₀ with h | ⟨q, hq, hqC, hend⟩
  · exact h
  · rcases hend with ⟨hcol, -⟩ | hsq
    · exact absurd hcol (hnocol q hq)
    · exact absurd hsq hnosq

/-- Bounded-pivot sequences in the component subsequentially
converge, and the limit is in the component or is a
classified end.  Escaping a compact subset of the locus
with bounded pivot is exactly convergence to an end; the
only unbounded escape is pivot drift, handled by translation
below. -/
theorem exists_subseq_tendsto_component_or_end
    (hcal : Calibrated a)
    {t₀ : Triple} (ht₀ : t₀ ∈ parentLocus a)
    {t : ℕ → Triple} {m M : ℝ}
    (ht : ∀ n, t n ∈ connectedComponentIn (parentLocus a) t₀)
    (hpiv : ∀ n, m ≤ (t n).2.2 ∧ (t n).2.2 ≤ M) :
    ∃ (φ : ℕ → ℕ) (q : Triple), StrictMono φ ∧
      q ∈ closure (connectedComponentIn (parentLocus a) t₀) ∧
      Tendsto (fun n => t (φ n)) atTop (𝓝 q) ∧
      (q ∈ connectedComponentIn (parentLocus a) t₀ ∨
        ((IsCollapsePoint γ q ∧ height a q = 0) ∨
          Exchange.HasCenteredSquare (range γ))) := by
  have hbox : IsCompact
      (Icc m (M + 1) ×ˢ (Icc m (M + 1) ×ˢ Icc m M)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hmem : ∀ n, t n ∈
      Icc m (M + 1) ×ˢ (Icc m (M + 1) ×ˢ Icc m M) := by
    intro n
    have hL := connectedComponentIn_subset _ _ (ht n)
    obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := hL
    obtain ⟨hm, hM⟩ := hpiv n
    exact ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨hm, hM⟩⟩
  obtain ⟨q, -, φ, hφ, hlim⟩ := hbox.tendsto_subseq hmem
  have hqclosure : q ∈
      closure (connectedComponentIn (parentLocus a) t₀) :=
    mem_closure_of_tendsto hlim
      (Eventually.of_forall fun n => ht (φ n))
  refine ⟨φ, q, hφ, hqclosure, hlim, ?_⟩
  by_cases hqC : q ∈ connectedComponentIn (parentLocus a) t₀
  · exact Or.inl hqC
  · exact Or.inr (end_classification hcal ht₀ hqclosure hqC)

/-- Period translation of triples. -/
def shift (t : Triple) : Triple :=
  (t.1 + 1, t.2.1 + 1, t.2.2 + 1)

/-- The parent locus is invariant under period translation:
`γ` is periodic and the order conditions are translation
invariant.  The component need not be: `shift '' C` is the
component at the shifted wall parent, possibly a different
component. -/
theorem shift_mem_parentLocus (hcal : Calibrated a)
    {t : Triple} : shift t ∈ parentLocus a ↔
      t ∈ parentLocus a := by
  have hper : ∀ z : ℝ, γ (z + 1) = γ z := hcal.periodic
  show ((t.2.2 + 1 < t.1 + 1 ∧ t.1 + 1 < t.2.1 + 1 ∧
      t.2.1 + 1 < t.2.2 + 1 + 1) ∧
    γ (t.2.1 + 1) - γ (t.2.2 + 1) =
      Complex.I * (γ (t.1 + 1) - γ (t.2.2 + 1)) ∧
    0 < a.ρ (γ (t.1 + 1) + γ (t.2.1 + 1) - γ (t.2.2 + 1))) ↔
    t ∈ parentLocus a
  simp only [hper]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, he, hh⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩, he, hh⟩
  · rintro ⟨⟨h1, h2, h3⟩, he, hh⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩, he, hh⟩

/-- Pivot wrapping: if the maximal component reaches pivot
`d + 1`, it meets every intermediate wall slice, and the
triple at pivot `d + 1` translates down to a wall triple at
pivot `d` in the locus.  That translated triple is an extra
wall triple in the locus, but it need not lie in the maximal
component, need not have unit leg, and contradicts neither
`Only` for a subfamily nor `NoExtra`: pivot wrapping alone
has no payoff. -/
theorem exists_wall_triple_of_pivot_wrap
    (u : UnitPair A k b s d T)
    {w : Triple} (hw : w ∈ maximalComponent A k b d)
    (hwrap : d + 1 ≤ w.2.2) :
    ∃ v ∈ maximalComponent A k b d, v.2.2 = d + 1 ∧
      (v.1 - 1, v.2.1 - 1, d) ∈ wallLocus k d := by
  have hpivcont : Continuous fun t : Triple => t.2.2 :=
    continuous_snd.comp continuous_snd
  have hpre : IsPreconnected
      ((fun t : Triple => t.2.2) '' maximalComponent A k b d) :=
    isPreconnected_connectedComponentIn.image _
      hpivcont.continuousOn
  have hleft : d ∈
      (fun t : Triple => t.2.2) '' maximalComponent A k b d :=
    ⟨(b, A.c, d),
      mem_connectedComponentIn (u.parents.2 _ u.left), rfl⟩
  have hw' : w.2.2 ∈
      (fun t : Triple => t.2.2) '' maximalComponent A k b d :=
    ⟨w, hw, rfl⟩
  have hmem : d + 1 ∈
      (fun t : Triple => t.2.2) '' maximalComponent A k b d :=
    hpre.Icc_subset hleft hw' ⟨by linarith, hwrap⟩
  obtain ⟨v, hv, hvpiv⟩ := hmem
  refine ⟨v, hv, hvpiv, ?_, ?_⟩
  · have hvL := connectedComponentIn_subset _ _ hv
    have hshift : shift (v.1 - 1, v.2.1 - 1, d) = v := by
      unfold shift
      simp only [sub_add_cancel]
      rw [← hvpiv]
    have hcal : Calibrated k := u.calibrated
    have := (shift_mem_parentLocus (a := k) hcal
      (t := (v.1 - 1, v.2.1 - 1, d))).mp
    rw [hshift] at this
    exact this hvL
  · rfl

/-- The sine arc of pass 17 is compact, hence closed, hence
has no ends at all -- yet it is sign-incoherent and has no
`Only` subfamily.  So end control, even in the strongest
form (compactness, no ends), does not imply sign coherence
or wall-deletion connectivity as a formalism over the
constraints on a family `T`.  The arc is abstract, not a
genuine maximal component; whether maximality plus genuine
`γ` plus square exclusion forces coherence remains open, and
is the same open problem as pass 17, not a new one. -/
theorem signFamily_compact_no_ends_not_signCoherent :
    IsCompact signFamily ∧
    closure signFamily = signFamily ∧
    ¬ SignCoherent signFamily 0 ∧
    ∀ Q : Set Triple, Q ⊆ signFamily → IsPreconnected Q →
      (7 / 20, 11 / 20, 0) ∈ Q → (9 / 20, 13 / 20, 0) ∈ Q →
      ¬ Only Q (7 / 20) (9 / 20) (11 / 20) (13 / 20) 0 := by
  have hcompact : IsCompact signFamily :=
    isCompact_Icc.image
      (arcOf_continuous signProfile_continuous)
  exact ⟨hcompact, hcompact.isClosed.closure_eq,
    signFamily_not_signCoherent,
    fun Q hQ hc hl hr =>
      signFamily_no_only_subfamily hQ hc hl hr⟩

/-- Conditional protection: a closed component with bounded
pivot is compact and carries a positive height floor.  This
is the protected-slice branch of pass 15 at component level.
It still does not give coherence: the arc model above is
compact with height and leg floors in its paper realization
and is incoherent. -/
theorem exists_height_floor_of_isClosed_bounded_pivot
    (hcal : Calibrated a)
    {t₀ : Triple} (ht₀ : t₀ ∈ parentLocus a)
    (hclosed : IsClosed (connectedComponentIn (parentLocus a) t₀))
    {m M : ℝ}
    (hpiv : ∀ t ∈ connectedComponentIn (parentLocus a) t₀,
      m ≤ t.2.2 ∧ t.2.2 ≤ M) :
    ∃ ε > 0, ∀ t ∈ connectedComponentIn (parentLocus a) t₀,
      ε ≤ height a t := by
  have hbox : IsCompact
      (Icc m (M + 1) ×ˢ (Icc m (M + 1) ×ˢ Icc m M)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : connectedComponentIn (parentLocus a) t₀ ⊆
      Icc m (M + 1) ×ˢ (Icc m (M + 1) ×ˢ Icc m M) := by
    intro t ht
    have hL := connectedComponentIn_subset _ _ ht
    obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := hL
    obtain ⟨hm, hM⟩ := hpiv t ht
    exact ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨hm, hM⟩⟩
  have hcompact : IsCompact
      (connectedComponentIn (parentLocus a) t₀) :=
    hbox.of_isClosed_subset hclosed hsub
  obtain ⟨q, hq, hmin⟩ := hcompact.exists_isMinOn
    ⟨t₀, mem_connectedComponentIn ht₀⟩
    (continuous_height hcal.cont).continuousOn
  have hqL := connectedComponentIn_subset _ _ hq
  exact ⟨height a q, hqL.2.2,
    fun t ht => hmin ht⟩


/-- The locus is invariant as a set under period translation. -/
theorem shift_image_parentLocus (hcal : Calibrated a) :
    shift '' parentLocus a = parentLocus a := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact (shift_mem_parentLocus hcal).mpr ht
  · intro t ht
    refine ⟨(t.1 - 1, t.2.1 - 1, t.2.2 - 1), ?_, ?_⟩
    · have hshift : shift (t.1 - 1, t.2.1 - 1, t.2.2 - 1) = t := by
        unfold shift
        simp
      have := (shift_mem_parentLocus hcal
        (t := (t.1 - 1, t.2.1 - 1, t.2.2 - 1))).mp
      rw [hshift] at this
      exact this ht
    · unfold shift
      simp

/-- Translation sends a component into the component at the
translated point: either the maximal component is
translation-invariant, or its translates are disjoint
components.  There is no third option, and neither gives
coherence (a drifting periodic profile is translation
invariant and sign-incoherent, abstractly). -/
theorem shift_image_component_subset (hcal : Calibrated a)
    {t₀ : Triple} (ht₀ : t₀ ∈ parentLocus a) :
    shift '' connectedComponentIn (parentLocus a) t₀ ⊆
      connectedComponentIn (parentLocus a) (shift t₀) := by
  have hcont : Continuous shift := by
    unfold shift
    fun_prop
  have h := hcont.image_connectedComponentIn_subset ht₀
  rwa [shift_image_parentLocus hcal] at h

/-- If the translated wall parent already lies in the maximal
component, the component is translation-invariant and its
pivot is unbounded above: every integer translate of the wall
parent lies in it.  This is the invariant branch of the
wrapping dichotomy; the other branch is an outer-fold wall
triple in a translate. -/
theorem pivot_unbounded_of_shift_mem (hcal : Calibrated a)
    {t₀ : Triple} (ht₀ : t₀ ∈ parentLocus a)
    (hshift : shift t₀ ∈
      connectedComponentIn (parentLocus a) t₀) :
    ∀ n : ℕ, ∃ t ∈ connectedComponentIn (parentLocus a) t₀,
      t.2.2 = t₀.2.2 + n := by
  have hinv : shift '' connectedComponentIn (parentLocus a) t₀ ⊆
      connectedComponentIn (parentLocus a) t₀ := by
    have h := shift_image_component_subset hcal ht₀
    rwa [← connectedComponentIn_eq hshift] at h
  intro n
  induction n with
  | zero =>
    exact ⟨t₀, mem_connectedComponentIn ht₀, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht, hpiv⟩ := ih
    refine ⟨shift t, hinv ⟨t, ht, rfl⟩, ?_⟩
    show t.2.2 + 1 = t₀.2.2 + (n + 1 : ℕ)
    rw [hpiv]
    push_cast
    ring

/-- The sharp obstruction, relocated to the maximal
component: if it is sign-incoherent, it contains an extra
wall triple, and under `NoExtra` that triple is outer-fold
-- first coordinate outside `[b, A.r]`, second outside
`[A.c, s]`, in one of the four regions of pass 12.  Ends,
maximality, and wrapping do not touch this obstruction,
because incoherence lives at positive height; excluding an
outer-fold crossing with opposite excursions, or proving a
half-subfamily directly, is the remaining step. -/
theorem maximalComponent_incoherent_outer_fold
    (u : UnitPair A k b s d T) (n : NoExtra A b s)
    (hinc : ¬ SignCoherent (maximalComponent A k b d) d) :
    ∃ x y : ℝ, (x, y, d) ∈ maximalComponent A k b d ∧
      (x, y, d) ≠ (b, A.c, d) ∧ (x, y, d) ≠ (A.r, s, d) ∧
      ((x < b ∧ y < A.c) ∨ (x < b ∧ s < y) ∨
        (A.r < x ∧ y < A.c) ∨ (A.r < x ∧ s < y)) := by
  have u' := maximalComponent_unitPair u
  obtain ⟨t, ht, hpiv, h1, h2⟩ :=
    exists_extra_wall_of_not_signCoherent u' hinc
  obtain ⟨x, y, p⟩ := t
  simp only [Nested.pivot] at hpiv
  subst hpiv
  exact ⟨x, y, ht, h1, h2,
    extra_triple_cases_of_noExtra u' n ht h1 h2⟩

end SquarePeg.ComponentEnds
end
