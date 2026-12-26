import SquarePeg.LinkingInvariant

/-!
# Triple-space separation of halves

Fortieth pass (December 25).  Pass 39 killed plane-linking
invariants of the prediction image: closing arcs hit the
segment contacts, `ψ` has no values along the prediction
path, and the surviving invariant `Φ` is pivot-blind.  The
remaining suggestion was to work in triple space directly:
a separation statement for the two pivot halves
`T ∩ {p ≤ d}`, `T ∩ {p ≥ d}` of a parent family, from the
parent equation, `NoExtra`, and the gap, bypassing plane
invariants.  Pass criteria, stated in advance.  Close: a
separation statement in triple space (halves' closures meet
only in the wall slice, components of the off-wall part,
extra-triple structure) forcing a half-subfamily or a
square.  Kill: separation holds in a model with no
half-subfamily, or the separation statement is equivalent
to `¬ HalfSubfamily` itself.  Conditional: the exact extra
hypothesis named and shown sufficient, with its strength
identified.

Verdict: conditional, with separation killed as a closer.
The triple-space separation statements are all true and
exact, and none of them pays.  The halves are relatively
closed in `T` and their closures meet inside `T` exactly in
the wall slice (`closure_halves_inter_inter`); the off-wall
part splits into the two open halves with constant pivot
sign on preconnected subsets (`sign_constant_offWall`);
half-subfamily existence is exactly the wall parents lying
in one connected component of one closed half
(`halfSubfamily_iff_connectedComponent`), so "the halves
separate the wall parents" is a restatement of
`¬ HalfSubfamily`, not a step toward excluding it; and on
the maximal component the closures of the halves meet only
in the wall slice, a collapse point, or a square
(`closure_halves_inter_maximalComponent`), so under square
exclusion the halves are separated modulo collapse ends.
But the sine arc of pass 17 satisfies the strongest form
of all of this -- compact, halves closed, closures meeting
exactly in a three-point wall slice, parent order,
injective projections -- with no half-subfamily at all
(`signFamily_separation_no_halfSubfamily`).  Separation in
triple space is therefore compatible with protected
incoherence as a formalism over `T`; what it cannot see,
exactly as in the plane, is the `γ`-linkage that would
force one half to join.  The conditional inputs that do
pay are the ones already isolated: an off-wall component
whose closure meets both wall parents
(`halfSubfamily_of_offWall_component_closure`, via `Only`),
or `Only` itself (`halfSubfamily_of_only`).  Route (2),
C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.TripleSeparation
open Set Real SidePasting Transport Mirror Nested ParentPath
  SignCoherence ComponentEnds WallSlice
open scoped unitInterval

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- The wall slice of a family at pivot `d`: its triples on
the wall between the two closed halves. -/
def wallSlice (T : Set Triple) (d : ℝ) : Set Triple :=
  {t ∈ T | pivot t = d}

theorem continuous_pivot : Continuous pivot :=
  continuous_snd.comp continuous_snd

/-- Each closed half is a closed set of triples, for every
sign `e`: it is cut out by the continuous inequality
`0 ≤ e * (pivot t - d)`. -/
theorem isClosed_half (e : ℝ) : IsClosed (half pivot d e) :=
  isClosed_le continuous_const
    (continuous_const.mul
      (continuous_pivot.sub continuous_const))

/-- The closure of a half of `T` stays in the half: a limit
of triples with `e * (pivot - d) ≥ 0` still satisfies the
inequality.  In particular no sequence in one open half
converges inside `T` to a point of the other open half. -/
theorem closure_half_subset_half (e : ℝ) :
    closure (T ∩ half pivot d e) ⊆ half pivot d e :=
  closure_minimal inter_subset_right (isClosed_half e)

/-- The two closed halves meet exactly in the wall slice:
a triple in both has `pivot = d`. -/
theorem half_inter_half :
    (T ∩ half pivot d 1) ∩ (T ∩ half pivot d (-1)) =
      wallSlice T d := by
  ext t
  simp only [mem_inter_iff, half, mem_setOf_eq, wallSlice]
  constructor
  · rintro ⟨⟨ht, h1⟩, -, h2⟩
    exact ⟨ht, by linarith⟩
  · rintro ⟨ht, hp⟩
    refine ⟨⟨ht, ?_⟩, ht, ?_⟩ <;> simp [hp]

/-- Exact separation of the halves inside `T`: the closures
of the two closed halves meet inside `T` exactly in the
wall slice.  This is continuity of the pivot alone; it
holds for every family `T`, coherent or not, so it cannot
by itself force a half-subfamily. -/
theorem closure_halves_inter_inter :
    closure (T ∩ half pivot d 1) ∩
        closure (T ∩ half pivot d (-1)) ∩ T =
      wallSlice T d := by
  apply Subset.antisymm
  · rintro q ⟨⟨hq1, hq2⟩, hqT⟩
    have h1 := closure_half_subset_half (T := T) (d := d) 1 hq1
    have h2 := closure_half_subset_half (T := T) (d := d) (-1) hq2
    simp only [half, mem_setOf_eq] at h1 h2
    exact ⟨hqT, by linarith⟩
  · rintro q ⟨hqT, hp⟩
    have hmem : ∀ e : ℝ, q ∈ T ∩ half pivot d e := by
      intro e
      exact ⟨hqT, by simp [half, hp]⟩
    exact ⟨⟨subset_closure (hmem 1),
      subset_closure (hmem (-1))⟩, hqT⟩

/-- The off-wall part of `T` is the disjoint union of the
two open halves. -/
theorem offWall_eq_union :
    {t ∈ T | pivot t ≠ d} =
      (T ∩ {t | d < pivot t}) ∪ (T ∩ {t | pivot t < d}) := by
  ext t
  simp only [mem_setOf_eq, mem_inter_iff, mem_union]
  constructor
  · rintro ⟨ht, hp⟩
    rcases lt_or_gt_of_ne hp with h | h
    · exact Or.inr ⟨ht, h⟩
    · exact Or.inl ⟨ht, h⟩
  · rintro (⟨ht, h⟩ | ⟨ht, h⟩)
    · exact ⟨ht, ne_of_gt h⟩
    · exact ⟨ht, ne_of_lt h⟩

/-- Pivot sign is constant on every preconnected subset of
the off-wall part: a sign change would force a wall point
by intermediate value.  So every connected component of
`T` minus its wall slice lies in one open half. -/
theorem sign_constant_offWall {Q : Set Triple}
    (hQ : Q ⊆ {t ∈ T | pivot t ≠ d})
    (hpre : IsPreconnected Q) :
    (∀ t ∈ Q, d < pivot t) ∨ (∀ t ∈ Q, pivot t < d) := by
  by_cases hpos : ∃ t ∈ Q, d < pivot t
  · refine Or.inl ?_
    intro t ht
    rcases lt_trichotomy (pivot t) d with h | h | h
    · obtain ⟨u, huQ, hu⟩ := hpos
      have hproj : IsPreconnected (pivot '' Q) :=
        hpre.image _ continuous_pivot.continuousOn
      have hmid : d ∈ pivot '' Q :=
        hproj.Icc_subset ⟨t, ht, rfl⟩ ⟨u, huQ, rfl⟩
          ⟨le_of_lt h, le_of_lt hu⟩
      obtain ⟨v, hvQ, hv⟩ := hmid
      exact absurd hv (hQ hvQ).2
    · exact absurd h (hQ ht).2
    · exact h
  · refine Or.inr ?_
    intro t ht
    rcases lt_trichotomy (pivot t) d with h | h | h
    · exact h
    · exact absurd h (hQ ht).2
    · exact absurd ⟨t, ht, h⟩ hpos

/-- Exact triple-space characterization of half-subfamily
existence: it holds iff the wall parents lie in one
connected component of one closed half.  "The halves
separate the wall parents" is therefore a restatement of
`¬ HalfSubfamily`, not a hypothesis that could exclude it;
any proof must come from the `γ`-linkage, not from the
topology of `(T, pivot)`. -/
theorem halfSubfamily_iff_connectedComponent
    (u : UnitPair A k b s d T) :
    HalfSubfamily A k b s d T ↔
      ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
        (A.r, s, d) ∈ connectedComponentIn
          (T ∩ half pivot d e) (b, A.c, d) := by
  constructor
  · rintro ⟨e, he, Q, hQ, huQ, hhalf⟩
    have hsub : Q ⊆ T ∩ half pivot d e :=
      fun t ht => ⟨hQ ht, hhalf ht⟩
    exact ⟨e, he,
      (huQ.parents.1.subset_connectedComponentIn huQ.left
        hsub) huQ.right⟩
  · rintro ⟨e, he, hR⟩
    let Q := connectedComponentIn (T ∩ half pivot d e)
      (b, A.c, d)
    have hQsub : Q ⊆ T ∩ half pivot d e :=
      connectedComponentIn_subset _ _
    have hQT : Q ⊆ T := fun t ht => (hQsub ht).1
    have hL : (b, A.c, d) ∈ Q :=
      mem_connectedComponentIn ⟨u.left, by simp [half, pivot]⟩
    exact ⟨e, he, Q, hQT,
      unitPair_of_subset u hQT
        isPreconnected_connectedComponentIn hL hR,
      fun t ht => (hQsub ht).2⟩

/-- Failure of half-subfamily existence is exactly
separation of the wall parents in both halves. -/
theorem not_halfSubfamily_separates
    (u : UnitPair A k b s d T)
    (h : ¬ HalfSubfamily A k b s d T) :
    (A.r, s, d) ∉ connectedComponentIn
        (T ∩ half pivot d 1) (b, A.c, d) ∧
      (A.r, s, d) ∉ connectedComponentIn
        (T ∩ half pivot d (-1)) (b, A.c, d) := by
  constructor
  · intro hR
    exact h ((halfSubfamily_iff_connectedComponent u).2
      ⟨1, Or.inl rfl, hR⟩)
  · intro hR
    exact h ((halfSubfamily_iff_connectedComponent u).2
      ⟨-1, Or.inr rfl, hR⟩)

/-- Failure of half-subfamily existence forces an extra
wall triple, since it implies failure of sign coherence.
The extra triple is a genuine parent triple of positive
height; separation of the halves is mediated by such
triples, not by height-zero points. -/
theorem exists_extra_wall_of_not_halfSubfamily
    (u : UnitPair A k b s d T)
    (h : ¬ HalfSubfamily A k b s d T) :
    ∃ t ∈ T, pivot t = d ∧ t ≠ (b, A.c, d) ∧
      t ≠ (A.r, s, d) :=
  exists_extra_wall_of_not_signCoherent u
    (fun hc => h (halfSubfamily_of_signCoherent u hc))

/-- Failure of half-subfamily existence forces both pivot
signs on `T`. -/
theorem exists_pivot_signs_of_not_halfSubfamily
    (u : UnitPair A k b s d T)
    (h : ¬ HalfSubfamily A k b s d T) :
    (∃ t ∈ T, d < pivot t) ∧ (∃ t ∈ T, pivot t < d) :=
  exists_pivot_signs_of_not_signCoherent u.parents.1
    (fun hc => h (halfSubfamily_of_signCoherent u hc))

/-- Every joining family in the protected branch meets
both open halves and contains an extra wall triple: if it
missed one open half it would itself be a half-subfamily,
and if it had no extra wall triple it would be an `Only`
subfamily.  So separation of the halves is not a property
of one chosen family; every route between the wall parents
crosses the wall at an extra triple and excursions to both
sides.  This sharpens the protected branch, but the
excursions are exactly what incoherence permits. -/
theorem joining_meets_both_open_halves
    (u : UnitPair A k b s d T)
    (h : ¬ HalfSubfamily A k b s d T)
    {Q : Set Triple} (hQ : Q ⊆ T) (hpre : IsPreconnected Q)
    (hL : (b, A.c, d) ∈ Q) (hR : (A.r, s, d) ∈ Q) :
    (∃ t ∈ Q, d < pivot t) ∧ (∃ t ∈ Q, pivot t < d) ∧
      ∃ t ∈ Q, pivot t = d ∧ t ≠ (b, A.c, d) ∧
        t ≠ (A.r, s, d) := by
  have huQ : UnitPair A k b s d Q :=
    unitPair_of_subset u hQ hpre hL hR
  refine ⟨?_, ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    exact h ⟨-1, Or.inr rfl, Q, hQ, huQ, fun t ht => by
      have := hcon t ht
      simp only [half, mem_setOf_eq]
      linarith⟩
  · by_contra hcon
    push_neg at hcon
    exact h ⟨1, Or.inl rfl, Q, hQ, huQ, fun t ht => by
      have := hcon t ht
      simp only [half, mem_setOf_eq]
      linarith⟩
  · by_contra hcon
    push_neg at hcon
    exact h (halfSubfamily_of_onlySubfamily
      ⟨Q, hQ, huQ, fun t ht hp => by
        by_cases h1 : t = (b, A.c, d)
        · exact Or.inl h1
        · exact Or.inr (hcon t ht hp h1)⟩)

/-- Separation of the halves on the maximal component,
modulo ends: a common closure point of the two halves is
a wall point of the component, a collapse point, or
witnesses a square.  The pivot of such a point is `d` by
continuity; if it is a genuine parent triple it lies in
the component, since the component is closed in the
locus; otherwise the closed-locus classification applies.
Under square exclusion the halves of the maximal component
are therefore separated modulo collapse ends -- and this
still does not join either half, as the arc model below
shows separation is compatible with incoherence. -/
theorem closure_halves_inter_maximalComponent
    (u : UnitPair A k b s d T) {q : Triple}
    (hq1 : q ∈ closure
      (maximalComponent A k b d ∩ half pivot d 1))
    (hq2 : q ∈ closure
      (maximalComponent A k b d ∩ half pivot d (-1))) :
    (q ∈ maximalComponent A k b d ∧ pivot q = d) ∨
      (IsCollapsePoint A.γ q ∧ height k q = 0) ∨
      Exchange.HasCenteredSquare (range A.γ) := by
  have h1 := closure_half_subset_half
    (T := maximalComponent A k b d) (d := d) 1 hq1
  have h2 := closure_half_subset_half
    (T := maximalComponent A k b d) (d := d) (-1) hq2
  simp only [half, mem_setOf_eq] at h1 h2
  have hpiv : pivot q = d := by linarith
  have hqM : q ∈ closure (maximalComponent A k b d) :=
    closure_mono inter_subset_left hq1
  have hqclosed : q ∈ closedLocus k :=
    closure_parentLocus_subset_closedLocus u.calibrated.cont
      (closure_mono (connectedComponentIn_subset _ _) hqM)
  rcases closedLocus_classification u.calibrated hqclosed with
    hcol | hsq | hpar
  · exact Or.inr (Or.inl hcol)
  · exact Or.inr (Or.inr hsq)
  · refine Or.inl ⟨?_, hpiv⟩
    have hmem : q ∈ closure (connectedComponentIn
          (parentLocus k) (b, A.c, d)) ∩ parentLocus k :=
      ⟨hqM, hpar⟩
    rwa [closure_component_inter_parentLocus
      (u.parents.2 _ u.left)] at hmem

/-- Under square exclusion, the halves of the maximal
component meet in closure only in its wall slice or at
collapse points. -/
theorem closure_halves_inter_maximalComponent_of_no_square
    (u : UnitPair A k b s d T)
    (hnosq : ¬ Exchange.HasCenteredSquare (range A.γ))
    {q : Triple}
    (hq1 : q ∈ closure
      (maximalComponent A k b d ∩ half pivot d 1))
    (hq2 : q ∈ closure
      (maximalComponent A k b d ∩ half pivot d (-1))) :
    q ∈ wallSlice (maximalComponent A k b d) d ∨
      (IsCollapsePoint A.γ q ∧ height k q = 0) := by
  rcases closure_halves_inter_maximalComponent u hq1 hq2 with
    ⟨hqM, hpiv⟩ | hcol | hsq
  · exact Or.inl ⟨hqM, hpiv⟩
  · exact Or.inr hcol
  · exact absurd hsq hnosq

/-- Conditional input that does pay, first form: `Only`
for `T` itself gives a half-subfamily, via sign coherence.
Separation of the halves is excluded exactly when the
wall slice has no extra triple to mediate it. -/
theorem halfSubfamily_of_only (u : UnitPair A k b s d T)
    (w : Only T b A.r A.c s d) :
    HalfSubfamily A k b s d T :=
  halfSubfamily_of_signCoherent u (signCoherent_of_only u w)

/-- Conditional input that does pay, second form: one
connected component of the off-wall part whose closure
meets both wall parents gives an `Only` subfamily, hence a
half-subfamily.  In triple-space language, a single
off-wall sheet adjacent to both wall parents joins a half;
separation of the halves is the absence of such a sheet
in either sign, which no separation statement supplies. -/
theorem halfSubfamily_of_offWall_component_closure
    (u : UnitPair A k b s d T) {x : Triple}
    (hL : (b, A.c, d) ∈
      closure (connectedComponentIn {t ∈ T | pivot t ≠ d} x))
    (hR : (A.r, s, d) ∈
      closure (connectedComponentIn {t ∈ T | pivot t ≠ d} x)) :
    HalfSubfamily A k b s d T :=
  halfSubfamily_of_onlySubfamily
    (exists_only_of_component_closure u hL hR)

/-- The sine arc is compact, hence closed. -/
theorem isCompact_signFamily : IsCompact signFamily :=
  isCompact_Icc.image (arcOf_continuous signProfile_continuous)

/-- The wall slice of the sine arc is exactly three
points: the two wall parents and the separating extra
triple. -/
theorem wallSlice_signFamily :
    wallSlice signFamily 0 =
      {(7 / 20, 11 / 20, 0), (2 / 5, 3 / 5, 0),
        (9 / 20, 13 / 20, 0)} := by
  ext t
  simp only [wallSlice, mem_setOf_eq, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨ht, hp⟩
    exact signFamily_wall ht hp
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩, rfl⟩
      simp [arcOf, signProfile]
    · refine ⟨⟨1, by norm_num, ?_⟩, rfl⟩
      simp only [arcOf, signProfile, Real.sin_pi]
      norm_num [Prod.ext_iff]
    · refine ⟨⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩, rfl⟩
      have h2π : π * (2 : ℝ) = 2 * π := by ring
      simp [arcOf, signProfile, h2π, Real.sin_two_pi]
      norm_num

/-- No half-subfamily of the sine arc, in the abstract
sense: no preconnected subfamily containing both wall
parents lies in either closed half.  First-coordinate IVT
forces the subfamily through parameters `1 / 2` and
`3 / 2`, whose pivots have opposite signs. -/
theorem signFamily_no_half_subfamily {Q : Set Triple}
    (hQ : Q ⊆ signFamily) (hc : IsPreconnected Q)
    (hleft : (7 / 20, 11 / 20, 0) ∈ Q)
    (hright : (9 / 20, 13 / 20, 0) ∈ Q) :
    ¬ (Q ⊆ half pivot 0 1 ∨ Q ⊆ half pivot 0 (-1)) := by
  have hproj : IsPreconnected (Prod.fst '' Q) :=
    hc.image _ continuous_fst.continuousOn
  rintro (hhalf | hhalf)
  · have hmid : (17 / 40 : ℝ) ∈ Prod.fst '' Q :=
      hproj.Icc_subset ⟨_, hleft, rfl⟩ ⟨_, hright, rfl⟩
        ⟨by norm_num, by norm_num⟩
    obtain ⟨a, haQ, ha1⟩ := hmid
    obtain ⟨t, -, hat⟩ := hQ haQ
    have ht : t = 3 / 2 := by
      have := congrArg Prod.fst hat
      simp only [arcOf] at this
      rw [ha1] at this
      linarith
    have hpiv : pivot a = -1 / 4 := by
      rw [← hat, ht]
      have hsin : Real.sin (π * (3 / 2 : ℝ)) = -1 := by
        have h32 : π * (3 / 2 : ℝ) = π / 2 + π := by ring
        rw [h32, Real.sin_add_pi, Real.sin_pi_div_two]
      show signProfile (3 / 2 : ℝ) = -1 / 4
      unfold signProfile
      rw [hsin]
    have := hhalf haQ
    simp only [half, mem_setOf_eq] at this
    rw [hpiv] at this
    norm_num at this
  · have hmid : (3 / 8 : ℝ) ∈ Prod.fst '' Q :=
      hproj.Icc_subset ⟨_, hleft, rfl⟩ ⟨_, hright, rfl⟩
        ⟨by norm_num, by norm_num⟩
    obtain ⟨a, haQ, ha1⟩ := hmid
    obtain ⟨t, -, hat⟩ := hQ haQ
    have ht : t = 1 / 2 := by
      have := congrArg Prod.fst hat
      simp only [arcOf] at this
      rw [ha1] at this
      linarith
    have hpiv : pivot a = 1 / 4 := by
      rw [← hat, ht]
      have hsin : Real.sin (π * (1 / 2 : ℝ)) = 1 := by
        have h12 : π * (1 / 2 : ℝ) = π / 2 := by ring
        rw [h12, Real.sin_pi_div_two]
      show signProfile (1 / 2 : ℝ) = 1 / 4
      unfold signProfile
      rw [hsin]
    have := hhalf haQ
    simp only [half, mem_setOf_eq] at this
    rw [hpiv] at this
    norm_num at this

/-- Sharpness: triple-space separation in its strongest
form is compatible with no half-subfamily.  The sine arc
is compact, its halves are closed, their closures meet
exactly in the three-point wall slice, it satisfies the
parent order and injective projections -- and no
preconnected subfamily containing both wall parents lies
in either half.  Separation of the halves therefore cannot
close the protected incoherent branch as a formalism over
`T`; the arc is abstract, and its paper-level genuine
realization violates `NoExtra`, so whether the genuine
`γ`-linkage forces a half to join remains the open core,
unchanged by separation language. -/
theorem signFamily_separation_no_halfSubfamily :
    IsCompact signFamily ∧
    closure (signFamily ∩ half pivot 0 1) ∩
        closure (signFamily ∩ half pivot 0 (-1)) =
      wallSlice signFamily 0 ∧
    wallSlice signFamily 0 =
      {(7 / 20, 11 / 20, 0), (2 / 5, 3 / 5, 0),
        (9 / 20, 13 / 20, 0)} ∧
    ∀ Q : Set Triple, Q ⊆ signFamily → IsPreconnected Q →
      (7 / 20, 11 / 20, 0) ∈ Q → (9 / 20, 13 / 20, 0) ∈ Q →
      ¬ (Q ⊆ half pivot 0 1 ∨ Q ⊆ half pivot 0 (-1)) := by
  have hclosed : IsClosed signFamily :=
    isCompact_signFamily.isClosed
  have hclosure : ∀ e : ℝ,
      closure (signFamily ∩ half pivot 0 e) =
        signFamily ∩ half pivot 0 e := fun e =>
    (hclosed.inter (isClosed_half e)).closure_eq
  refine ⟨isCompact_signFamily, ?_, wallSlice_signFamily,
    fun Q hQ hc hl hr =>
      signFamily_no_half_subfamily hQ hc hl hr⟩
  rw [hclosure 1, hclosure (-1)]
  exact half_inter_half

end SquarePeg.TripleSeparation
