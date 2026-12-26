import SquarePeg.ExtremalContact

/-!
# Path/arc structure on the parent family `T`

Fourteenth pass (December 24).  `Parents a T` asks only that
`T ⊆ Triple = ℝ × ℝ × ℝ` be preconnected and pointwise
genuine, and `Nested.Only` is consumed (via
`Nested.half_connected` / `Nested.common`) to select one
connected half.  The twelfth pass showed `Only` cannot be
obtained by shrinking an abstract preconnected family
(`only_not_by_shrinking`); that argument is topological only.
This pass asks whether path/arc structure on `T` does better.

Pass criteria, stated in advance.  Close: enough path/arc
structure on genuine `Parents` families (or the wall slice)
that adjacent wall crossings yield an `Only` subfamily, or
shrinking genuine `Parents` to an `Only` subfamily is
possible.  Kill: a path-connected (even arc) family with
finite wall slice and no `Only` subfamily containing both
wall parents, formalized; or path structure that exists but
does not yield `Only`.  Conditional: the exact extra
hypothesis named and shown sufficient.

Verdict: conditional, with path/arc structure alone killed.
An arc with a three-point wall slice already defeats every
shrinking argument based on path-connectedness, local path
structure, finiteness of the wall slice, or finiteness of
wall crossings (`arcFamily_no_only_subfamily`).  What does
suffice is an *adjacent* pair of wall crossings: a path in
`T` from the left wall parent to the right one whose
interior never returns to the wall (`only_of_clean_path`,
`common_of_clean_path`).  Genuine `Parents` structure adds
two facts, neither of which excludes a separating extra wall
triple: the parent locus is relatively open in the closed
equation set (`parentLocus_eq_open_inter_closed`), and the
wall slice is the graph of an injective partial function in
both coordinates (`wall_eq_of_fst_eq`, `wall_eq_of_snd_eq`),
so an extra wall triple has both coordinates distinct from
both wall parents.  Whether a genuine `Parents` family can
realize the separating-arc pattern remains open; `γ` is only
continuous, so no implicit-function / manifold path structure
is available at singular points.  Route (2), C4, and ROOT
remain open.
-/

noncomputable section
namespace SquarePeg.ParentPath
open Set Real SidePasting Transport Mirror Nested
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {T : Set Triple}
variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}

/-- The genuine parent locus: order, parent equation, and
strict interiority of the prediction.  `Parents a T` is
preconnectedness plus containment in this locus. -/
def parentLocus (a : Sectors γ) : Set Triple :=
  {t | (t.2.2 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 + 1) ∧
    γ t.2.1 - γ t.2.2 = Complex.I * (γ t.1 - γ t.2.2) ∧
    0 < a.ρ (γ t.1 + γ t.2.1 - γ t.2.2)}

theorem parents_iff_subset_parentLocus :
    Parents a T ↔ IsPreconnected T ∧ T ⊆ parentLocus a :=
  Iff.rfl

/-- The order conditions cut out an open set of triples. -/
theorem isOpen_orderSet :
    IsOpen {t : Triple | t.2.2 < t.1 ∧ t.1 < t.2.1 ∧
      t.2.1 < t.2.2 + 1} := by
  have h1 : Continuous fun t : Triple => t.2.2 :=
    continuous_snd.comp continuous_snd
  have h2 : Continuous fun t : Triple => t.2.1 :=
    continuous_fst.comp continuous_snd
  have h3 : Continuous fun t : Triple => t.2.2 + 1 :=
    h1.add continuous_const
  simpa only [setOf_and, inter_assoc] using
    ((isOpen_lt h1 continuous_fst).inter
      (isOpen_lt continuous_fst h2)).inter
      (isOpen_lt h2 h3)

/-- The strict-interiority condition is open, for continuous
`γ` (continuity of `ρ` is part of `Sectors`). -/
theorem isOpen_heightSet (hγ : Continuous γ) :
    IsOpen {t : Triple |
      0 < a.ρ (γ t.1 + γ t.2.1 - γ t.2.2)} := by
  have h1 : Continuous fun t : Triple => t.2.2 :=
    continuous_snd.comp continuous_snd
  have h2 : Continuous fun t : Triple => t.2.1 :=
    continuous_fst.comp continuous_snd
  have hpred : Continuous fun t : Triple =>
      γ t.1 + γ t.2.1 - γ t.2.2 :=
    ((hγ.comp continuous_fst).add (hγ.comp h2)).sub
      (hγ.comp h1)
  exact isOpen_lt continuous_const (a.cr.comp hpred)

/-- The parent equation cuts out a closed set of triples,
for continuous `γ`. -/
theorem isClosed_equationSet (hγ : Continuous γ) :
    IsClosed {t : Triple |
      γ t.2.1 - γ t.2.2 =
        Complex.I * (γ t.1 - γ t.2.2)} := by
  have h1 : Continuous fun t : Triple => t.2.2 :=
    continuous_snd.comp continuous_snd
  have h2 : Continuous fun t : Triple => t.2.1 :=
    continuous_fst.comp continuous_snd
  exact isClosed_eq
    ((hγ.comp h2).sub (hγ.comp h1))
    (continuous_const.mul ((hγ.comp continuous_fst).sub
      (hγ.comp h1)))

/-- The parent locus is relatively open in the closed
equation set: order and interiority are open conditions,
the equation is the only closed one.  In particular no
manifold or local path structure comes for free: `γ` is
only continuous, and the equation set is an arbitrary
closed subset cut out by a continuous equation. -/
theorem parentLocus_eq_open_inter_closed (hγ : Continuous γ) :
    ∃ U : Set Triple, IsOpen U ∧
      parentLocus a = U ∩ {t : Triple |
        γ t.2.1 - γ t.2.2 =
          Complex.I * (γ t.1 - γ t.2.2)} := by
  refine ⟨{t : Triple | t.2.2 < t.1 ∧ t.1 < t.2.1 ∧
      t.2.1 < t.2.2 + 1} ∩
      {t : Triple | 0 < a.ρ (γ t.1 + γ t.2.1 - γ t.2.2)},
    isOpen_orderSet.inter (isOpen_heightSet hγ), ?_⟩
  ext t
  simp only [parentLocus, mem_setOf_eq, mem_inter_iff]
  tauto

/-- Wall-slice graph property, first coordinate: two wall
triples in a genuine family with the same first coordinate
are equal.  The equation determines `γ y`, and calibration
makes the parameter unique in one period. -/
theorem wall_eq_of_fst_eq (h : Calibrated a) (hp : Parents a T)
    {x y y' : ℝ} (h1 : (x, y, d) ∈ T) (h2 : (x, y', d) ∈ T) :
    y = y' := by
  obtain ⟨⟨ho1, ho2, ho3⟩, he1, -⟩ := hp.2 _ h1
  obtain ⟨⟨ho1', ho2', ho3'⟩, he2, -⟩ := hp.2 _ h2
  have hγy : γ y = γ y' := by
    have := congrArg (· + γ d) (he1.trans he2.symm)
    simpa using this
  rcases lt_trichotomy y y' with hlt | heq | hgt
  · exact absurd hγy (h.ne (by linarith) (by linarith))
  · exact heq
  · exact absurd hγy.symm (h.ne (by linarith) (by linarith))

/-- Wall-slice graph property, second coordinate: two wall
triples in a genuine family with the same second coordinate
are equal. -/
theorem wall_eq_of_snd_eq (h : Calibrated a) (hp : Parents a T)
    {x x' y : ℝ} (h1 : (x, y, d) ∈ T) (h2 : (x', y, d) ∈ T) :
    x = x' := by
  obtain ⟨⟨ho1, ho2, ho3⟩, he1, -⟩ := hp.2 _ h1
  obtain ⟨⟨ho1', ho2', ho3'⟩, he2, -⟩ := hp.2 _ h2
  have hγx : γ x = γ x' := by
    have hI : Complex.I * (γ x - γ d) =
        Complex.I * (γ x' - γ d) := by
      rw [← he1, ← he2]
    have := mul_left_cancel₀ Complex.I_ne_zero hI
    have := congrArg (· + γ d) this
    simpa using this
  rcases lt_trichotomy x x' with hlt | heq | hgt
  · exact absurd hγx (h.ne (by linarith) (by linarith))
  · exact heq
  · exact absurd hγx.symm (h.ne (by linarith) (by linarith))

/-- An extra wall triple in a genuine family has both
coordinates distinct from both wall parents.  The wall
slice is an injective graph; it can still contain extra
points, which is exactly the failure of `Only`. -/
theorem extra_wall_coords_ne (u : UnitPair A k b s d T)
    {x y : ℝ} (h : (x, y, d) ∈ T)
    (hne : (x, y, d) ≠ (b, A.c, d) ∧ (x, y, d) ≠ (A.r, s, d)) :
    x ≠ b ∧ x ≠ A.r ∧ y ≠ A.c ∧ y ≠ s := by
  refine ⟨fun hx => hne.1 ?_, fun hx => hne.2 ?_,
    fun hy => hne.1 ?_, fun hy => hne.2 ?_⟩
  · subst hx
    have := wall_eq_of_fst_eq u.calibrated u.parents h u.left
    simp [this]
  · subst hx
    have := wall_eq_of_fst_eq u.calibrated u.parents h u.right
    simp [this]
  · subst hy
    have := wall_eq_of_snd_eq u.calibrated u.parents h u.left
    simp [this]
  · subst hy
    have := wall_eq_of_snd_eq u.calibrated u.parents h u.right
    simp [this]


/-- All two-coordinate projections are injective on the
parent locus.  First: `(x, p)` determines the triple. -/
theorem locus_eq_of_fst_pivot_eq (h : Calibrated a)
    {t t' : Triple} (ht : t ∈ parentLocus a)
    (ht' : t' ∈ parentLocus a) (hx : t.1 = t'.1)
    (hp : t.2.2 = t'.2.2) : t = t' := by
  obtain ⟨x, y, p⟩ := t
  obtain ⟨x', y', p'⟩ := t'
  simp only at hx hp
  subst hx; subst hp
  have hy : y = y' := by
    have hγy : γ y = γ y' := by
      have := congrArg (· + γ p) (ht.2.1.trans ht'.2.1.symm)
      simpa using this
    rcases lt_trichotomy y y' with hlt | heq | hgt
    · exact absurd hγy (h.ne (by linarith [ht.1.1, ht.1.2.1, ht.1.2.2, ht'.1.1, ht'.1.2.1, ht'.1.2.2])
        (by linarith [ht.1.1, ht.1.2.1, ht.1.2.2, ht'.1.1, ht'.1.2.1, ht'.1.2.2]))
    · exact heq
    · exact absurd hγy.symm
        (h.ne (by linarith [ht.1.1, ht.1.2.1, ht.1.2.2, ht'.1.1, ht'.1.2.1, ht'.1.2.2])
          (by linarith [ht.1.1, ht.1.2.1, ht.1.2.2, ht'.1.1, ht'.1.2.1, ht'.1.2.2]))
  simp [hy]

/-- `(y, p)` determines the triple. -/
theorem locus_eq_of_snd_pivot_eq (h : Calibrated a)
    {t t' : Triple} (ht : t ∈ parentLocus a)
    (ht' : t' ∈ parentLocus a) (hy : t.2.1 = t'.2.1)
    (hp : t.2.2 = t'.2.2) : t = t' := by
  obtain ⟨x, y, p⟩ := t
  obtain ⟨x', y', p'⟩ := t'
  simp only at hy hp
  subst hy; subst hp
  have hx : x = x' := by
    have hγx : γ x = γ x' := by
      have hI : Complex.I * (γ x - γ p) =
          Complex.I * (γ x' - γ p) := by
        rw [← ht.2.1, ← ht'.2.1]
      have := mul_left_cancel₀ Complex.I_ne_zero hI
      have := congrArg (· + γ p) this
      simpa using this
    rcases lt_trichotomy x x' with hlt | heq | hgt
    · exact absurd hγx (h.ne (by linarith [ht.1.1, ht.1.2.1, ht.1.2.2, ht'.1.1, ht'.1.2.1, ht'.1.2.2])
        (by linarith [ht.1.1, ht.1.2.1, ht.1.2.2, ht'.1.1, ht'.1.2.1, ht'.1.2.2]))
    · exact heq
    · exact absurd hγx.symm
        (h.ne (by linarith [ht.1.1, ht.1.2.1, ht.1.2.2, ht'.1.1, ht'.1.2.1, ht'.1.2.2])
          (by linarith [ht.1.1, ht.1.2.1, ht.1.2.2, ht'.1.1, ht'.1.2.1, ht'.1.2.2]))
  simp [hx]

/-- `(x, y)` determines the triple: the equation rearranges
to `(1 - i) * γ p = γ y - i * γ x`, and `p` lies in an
interval of length `< 1`. -/
theorem locus_eq_of_fst_snd_eq (h : Calibrated a)
    {t t' : Triple} (ht : t ∈ parentLocus a)
    (ht' : t' ∈ parentLocus a) (hx : t.1 = t'.1)
    (hy : t.2.1 = t'.2.1) : t = t' := by
  obtain ⟨x, y, p⟩ := t
  obtain ⟨x', y', p'⟩ := t'
  simp only at hx hy
  subst hx; subst hy
  have hp : p = p' := by
    have hγp : γ p = γ p' := by
      have key : ∀ q : ℂ, γ y - q = Complex.I * (γ x - q) →
          (1 - Complex.I) * q = γ y - Complex.I * γ x := by
        intro q hq
        linear_combination -hq
      have h1 := key (γ p) ht.2.1
      have h2 := key (γ p') ht'.2.1
      have hne : (1 - Complex.I : ℂ) ≠ 0 := by
        intro hc
        have := congrArg Complex.re hc
        simp at this
      exact mul_left_cancel₀ hne (h1.trans h2.symm)
    rcases lt_trichotomy p p' with hlt | heq | hgt
    · exact absurd hγp (h.ne (by linarith)
        (by linarith [ht.1.1, ht.1.2.1, ht.1.2.2, ht'.1.1, ht'.1.2.1, ht'.1.2.2]))
    · exact heq
    · exact absurd hγp.symm
        (h.ne (by linarith)
          (by linarith [ht.1.1, ht.1.2.1, ht.1.2.2, ht'.1.1, ht'.1.2.1, ht'.1.2.2]))
  simp [hp]

/-- Adjacent wall crossings suffice: a path in `T` from the
left wall parent to the right one whose interior never
returns to the wall has range satisfying `Only`.  This is
the exact extra input path structure must supply; mere
existence of a path does not (see the arc countermodel
below). -/
theorem only_of_clean_path
    (p : Path (b, A.c, d) (A.r, s, d))
    (hclean : ∀ τ : I, τ ≠ 0 → τ ≠ 1 → pivot (p τ) ≠ d) :
    Only (Set.range p) b A.r A.c s d := by
  rintro t ⟨τ, rfl⟩ hp
  by_cases h0 : τ = 0
  · exact Or.inl (by rw [h0]; exact p.source)
  by_cases h1 : τ = 1
  · exact Or.inr (by rw [h1]; exact p.target)
  exact absurd hp (hclean τ h0 h1)

/-- The range of a clean path is a genuine parent family
satisfying `Only`, inside `T`. -/
theorem parents_range_of_clean_path (u : UnitPair A k b s d T)
    (p : Path (b, A.c, d) (A.r, s, d))
    (hT : Set.range p ⊆ T) :
    Parents k (Set.range p) ∧ (b, A.c, d) ∈ Set.range p ∧
      (A.r, s, d) ∈ Set.range p := by
  refine ⟨⟨isPreconnected_range p.continuous,
    fun t ht => u.parents.2 t (hT ht)⟩, ⟨0, p.source⟩,
    ⟨1, p.target⟩⟩

/-- A clean path gives the common leaning half without
assuming `Only` for the original family: shrink to the
path range, where `Only` holds, and apply `Nested.common`. -/
theorem common_of_clean_path (u : UnitPair A k b s d T)
    (p : Path (b, A.c, d) (A.r, s, d))
    (hT : Set.range p ⊆ T)
    (hclean : ∀ τ : I, τ ≠ 0 → τ ≠ 1 → pivot (p τ) ≠ d) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∃ Q ⊆ T, UnitPair A k b s d Q ∧ Q ⊆ half pivot d e ∧
        Leaning Test.F (upper '' Q) d e ∧
        Leaning Test.E (lower '' Q) d e := by
  obtain ⟨hpar, hleft, hright⟩ :=
    parents_range_of_clean_path u p hT
  let u' : UnitPair A k b s d (Set.range p) :=
    ⟨u.calibrated, hpar, hleft, hright, u.origin, u.one,
      u.br, u.cs⟩
  obtain ⟨e, he, Q, hQ, huQ, hhalf, hF, hE⟩ :=
    Nested.common u' (only_of_clean_path p hclean)
  exact ⟨e, he, Q, hQ.trans hT, huQ, hhalf, hF, hE⟩


/-- Adjacent-crossing form: a continuous path in `T` need
only contain one pair of adjacent wall crossings at the two
wall parents.  The subpath image between them satisfies
`Only`, so the common leaning half follows without assuming
`Only` for `T`.  The arc countermodel below shows the
adjacency hypothesis cannot be dropped: there every
left-to-right path crosses the wall at the extra triple. -/
theorem common_of_adjacent_crossings
    (u : UnitPair A k b s d T) {p : I → Triple}
    (hp : Continuous p) (hT : Set.range p ⊆ T)
    {τ₁ τ₂ : I} (hτ : τ₁ < τ₂)
    (hleft : p τ₁ = (b, A.c, d))
    (hright : p τ₂ = (A.r, s, d))
    (hclean : ∀ τ : I, τ₁ < τ → τ < τ₂ → pivot (p τ) ≠ d) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∃ Q ⊆ T, UnitPair A k b s d Q ∧ Q ⊆ half pivot d e ∧
        Leaning Test.F (upper '' Q) d e ∧
        Leaning Test.E (lower '' Q) d e := by
  let Q := p '' Icc τ₁ τ₂
  have hQT : Q ⊆ T := by
    rintro t ⟨τ, -, rfl⟩
    exact hT ⟨τ, rfl⟩
  have hpar : Parents k Q :=
    ⟨isPreconnected_Icc.image p hp.continuousOn,
      fun t ht => u.parents.2 t (hQT ht)⟩
  have hleftQ : (b, A.c, d) ∈ Q :=
    ⟨τ₁, ⟨le_rfl, hτ.le⟩, hleft⟩
  have hrightQ : (A.r, s, d) ∈ Q :=
    ⟨τ₂, ⟨hτ.le, le_rfl⟩, hright⟩
  have honly : Only Q b A.r A.c s d := by
    rintro t ⟨τ, hτI, rfl⟩ hpiv
    rcases eq_or_lt_of_le hτI.1 with h1 | h1
    · exact Or.inl (by rw [← h1]; exact hleft)
    rcases eq_or_lt_of_le hτI.2 with h2 | h2
    · exact Or.inr (by rw [h2]; exact hright)
    exact absurd hpiv (hclean τ h1 h2)
  let u' : UnitPair A k b s d Q :=
    ⟨u.calibrated, hpar, hleftQ, hrightQ, u.origin, u.one,
      u.br, u.cs⟩
  obtain ⟨e, he, Q', hQ', huQ', hhalf, hF, hE⟩ :=
    Nested.common u' honly
  exact ⟨e, he, Q', hQ'.trans hQT, huQ', hhalf, hF, hE⟩


/-- `UnitPair` transfers to any preconnected subfamily
containing both wall parents; all other fields are copied.
The whole shrinking question is therefore about
`(T, pivot, left, right)` alone. -/
theorem unitPair_of_subset (u : UnitPair A k b s d T)
    {Q : Set Triple} (hQ : Q ⊆ T) (hpre : IsPreconnected Q)
    (hL : (b, A.c, d) ∈ Q) (hR : (A.r, s, d) ∈ Q) :
    UnitPair A k b s d Q :=
  ⟨u.calibrated, ⟨hpre, fun t ht => u.parents.2 t (hQ ht)⟩,
    hL, hR, u.origin, u.one, u.br, u.cs⟩

/-- Sharp characterization of shrinking: an `Only`
subfamily containing both wall parents exists iff the two
wall parents remain connected after deleting every other
wall point.  This is the exact connectivity statement any
geometric argument must prove; topology of `T` alone cannot
supply it (arc countermodel below). -/
theorem exists_only_iff_connectedComponent
    (u : UnitPair A k b s d T) :
    (∃ Q ⊆ T, UnitPair A k b s d Q ∧ Only Q b A.r A.c s d) ↔
      (A.r, s, d) ∈ connectedComponentIn
        ({t ∈ T | pivot t ≠ d} ∪ {(b, A.c, d), (A.r, s, d)})
        (b, A.c, d) := by
  constructor
  · rintro ⟨Q, hQ, huQ, honly⟩
    apply huQ.parents.1.subset_connectedComponentIn huQ.left _ huQ.right
    intro t ht
    by_cases hp : pivot t = d
    · rcases honly t ht hp with rfl | rfl <;> simp
    · exact Or.inl ⟨hQ ht, hp⟩
  · intro hR
    let Q := connectedComponentIn
      ({t ∈ T | pivot t ≠ d} ∪ {(b, A.c, d), (A.r, s, d)})
      (b, A.c, d)
    have hQsub : Q ⊆ {t ∈ T | pivot t ≠ d} ∪
        {(b, A.c, d), (A.r, s, d)} :=
      connectedComponentIn_subset _ _
    have hQT : Q ⊆ T := by
      intro t ht
      rcases hQsub ht with ⟨htT, -⟩ | ht2
      · exact htT
      · simp only [mem_insert_iff, mem_singleton_iff] at ht2
        rcases ht2 with rfl | rfl
        · exact u.left
        · exact u.right
    have hL : (b, A.c, d) ∈ Q :=
      mem_connectedComponentIn (Or.inr (by simp))
    refine ⟨Q, hQT,
      unitPair_of_subset u hQT
        isPreconnected_connectedComponentIn hL hR, ?_⟩
    intro t ht hp
    rcases hQsub ht with ⟨-, hne⟩ | ht2
    · exact absurd hp hne
    · simp only [mem_insert_iff, mem_singleton_iff] at ht2
      exact ht2

/-- Component-of-off-wall version, strictly more general
than a clean path: if one connected component of the
off-wall part of `T` has both wall parents in its closure,
adjoining them gives an `Only` subfamily.  No path is
needed. -/
theorem exists_only_of_component_closure
    (u : UnitPair A k b s d T) {x : Triple}
    (hL : (b, A.c, d) ∈
      closure (connectedComponentIn {t ∈ T | pivot t ≠ d} x))
    (hR : (A.r, s, d) ∈
      closure (connectedComponentIn {t ∈ T | pivot t ≠ d} x)) :
    ∃ Q ⊆ T, UnitPair A k b s d Q ∧ Only Q b A.r A.c s d := by
  let C := connectedComponentIn {t ∈ T | pivot t ≠ d} x
  let Q := insert (b, A.c, d) (insert (A.r, s, d) C)
  have hCsub : C ⊆ {t ∈ T | pivot t ≠ d} :=
    connectedComponentIn_subset _ _
  have hQT : Q ⊆ T := by
    intro t ht
    simp only [Q, mem_insert_iff] at ht
    rcases ht with rfl | rfl | htC
    · exact u.left
    · exact u.right
    · exact (hCsub htC).1
  have hpre : IsPreconnected Q := by
    apply IsPreconnected.subset_closure
      isPreconnected_connectedComponentIn
    · intro t ht
      show t ∈ Q
      simp only [Q, mem_insert_iff]
      exact Or.inr (Or.inr ht)
    · intro t ht
      simp only [Q, mem_insert_iff] at ht
      rcases ht with rfl | rfl | htC
      · exact hL
      · exact hR
      · exact subset_closure htC
  refine ⟨Q, hQT, unitPair_of_subset u hQT hpre
    (by simp [Q]) (by simp [Q]), ?_⟩
  intro t ht hp
  simp only [Q, mem_insert_iff] at ht
  rcases ht with rfl | rfl | htC
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hp (hCsub htC).2

/-- The abstract arc countermodel: a sine arc in triple
space whose wall slice is exactly three points, the two
wall parents and one extra triple separating them. -/
def arcTriple (t : ℝ) : Triple := (t, 0, Real.sin (π * t))

def arcFamily : Set Triple := arcTriple '' Icc 0 2

theorem arcTriple_injective : Function.Injective arcTriple := by
  intro x y h
  have := congrArg Prod.fst h
  simpa [arcTriple] using this

theorem arcFamily_pathConnected : IsPathConnected arcFamily := by
  refine ((convex_Icc (0 : ℝ) 2).isPathConnected
    ⟨0, by norm_num⟩).image ?_
  have hc : Continuous arcTriple := by
    unfold arcTriple
    fun_prop
  exact hc

/-- The wall slice of the arc is exactly the two wall
parents and the separating extra triple: finite, discrete,
and crossed only finitely many times by the arc itself. -/
theorem arcFamily_wall {t : Triple} (ht : t ∈ arcFamily)
    (hp : pivot t = 0) :
    t = (0, 0, 0) ∨ t = (1, 0, 0) ∨ t = (2, 0, 0) := by
  obtain ⟨u, hu, rfl⟩ := ht
  simp only [arcTriple, pivot] at hp ⊢
  rcases hu with ⟨hu0, hu2⟩
  have hsin : Real.sin (π * u) = 0 := hp
  rcases eq_or_lt_of_le hu0 with rfl | hu0'
  · exact Or.inl (by simp)
  rcases eq_or_lt_of_le hu2 with rfl | hu2'
  · exact Or.inr (Or.inr (by
      have h2π : π * (2 : ℝ) = 2 * π := by ring
      simp [h2π, Real.sin_two_pi]))
  by_cases h1 : u = 1
  · exact Or.inr (Or.inl (by simp [h1]))
  exfalso
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have hpos : 0 < Real.sin (π * u) :=
      Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos hu0')
        (by nlinarith [Real.pi_pos])
    rw [hsin] at hpos
    exact lt_irrefl 0 hpos
  · have h1' : Real.sin (π * u) =
        -Real.sin (π * (u - 1)) := by
      have : π * u = π * (u - 1) + π := by ring
      rw [this, Real.sin_add_pi]
    have hpos : 0 < Real.sin (π * (u - 1)) :=
      Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos (by linarith))
        (by nlinarith [Real.pi_pos])
    linarith


/-- The wall slice of the arc countermodel is finite. -/
theorem arcFamily_wall_finite :
    {t ∈ arcFamily | pivot t = 0}.Finite := by
  apply Set.Finite.subset
    (((Set.finite_singleton ((2, 0, 0) : Triple)).insert
      (1, 0, 0)).insert (0, 0, 0))
  rintro t ⟨ht, hp⟩
  rcases arcFamily_wall ht hp with rfl | rfl | rfl <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto

/-- Path/arc structure alone does not yield an `Only`
subfamily: the arc is path-connected (indeed the injective
image of an interval), its wall slice has three points, and
every preconnected subfamily containing both wall parents
contains the extra triple, so `Only` fails for it.  Any
shrinking argument must therefore use genuine `Parents`
geometry beyond path structure, finiteness of the wall
slice, and finiteness of wall crossings. -/
theorem arcFamily_no_only_subfamily {Q : Set Triple}
    (hQ : Q ⊆ arcFamily) (hc : IsPreconnected Q)
    (hleft : (0, 0, 0) ∈ Q) (hright : (2, 0, 0) ∈ Q) :
    ¬ Only Q 0 2 0 0 0 := by
  intro honly
  have hproj : IsPreconnected (Prod.fst '' Q) :=
    hc.image _ continuous_fst.continuousOn
  have h1 : (1 : ℝ) ∈ Prod.fst '' Q :=
    hproj.Icc_subset ⟨(0, 0, 0), hleft, rfl⟩
      ⟨(2, 0, 0), hright, rfl⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨q, hqQ, hq1⟩ := h1
  obtain ⟨u, hu, hqu⟩ := hQ hqQ
  have hu1 : u = 1 := by
    have := congrArg Prod.fst hqu
    simp [arcTriple] at this
    exact this.trans hq1
  have hq : q = (1, 0, 0) := by
    rw [← hqu, hu1]
    simp [arcTriple]
  rcases honly q hqQ (by rw [hq]; rfl) with h | h <;>
    rw [hq] at h <;> simp at h

end SquarePeg.ParentPath
end
