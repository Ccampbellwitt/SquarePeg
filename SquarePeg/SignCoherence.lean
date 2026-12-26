import SquarePeg.CollapseExclusion

/-!
# Wall-deletion connectivity or sign coherence

Seventeenth pass (December 24).  `Nested.Only` is consumed
only through `Nested.half_connected` / `Nested.common`, to
select one preconnected half of the parent family `T` cut by
the wall `pivot = d`.  The fourteenth pass characterized the
shrinking route sharply: an `Only` subfamily exists iff the
wall parents remain connected after deleting every other
wall point (`exists_only_iff_connectedComponent`), and path
structure alone does not supply that connectivity.  This
pass attacks the two statements geometry would have to
supply directly: wall-deletion connectivity, or the weaker
sign coherence of one half.

Pass criteria, stated in advance.  Close: wall-deletion
connectivity, or sign coherence of one half sufficient for
the `Nested.common` conclusion, proved from the package
plus square exclusion / Jordan geometry.  Kill: a model
satisfying the package (and square exclusion as far as
realizable) where both fail, or a proof that both are
equivalent to the square / `Only` extraction itself.
Conditional: the exact extra hypothesis named and shown
sufficient.

Verdict: conditional, with sign coherence killed as a
formalism and the square-exclusion mechanism identified as
absent.  Sign coherence is exactly what `Nested.common`
consumes (`common_of_signCoherent`), and `Only` implies it
(`signCoherent_of_only`), strictly: the `sin²` arc below is
sign-coherent with no `Only` subfamily.  But sign coherence
does not follow from the formalized package constraints on
`T`: the sine arc below is path-connected, satisfies the
parent order `p < x < y < p + 1` throughout, has all
two-coordinate projections injective (the genuine-locus
graph properties of the fourteenth pass), a three-point
wall slice, and both halves disconnected
(`signFamily_not_signCoherent`), so it also has no `Only`
subfamily and wall-deletion connectivity fails.  The
mechanism that could have used square exclusion is absent:
a pivot sign change along `T` forces an extra wall triple
(`exists_extra_wall_of_not_signCoherent`,
`exists_pivot_signs_of_not_signCoherent`), which is a legal
parent triple of positive height, not a height-zero point.
Square exclusion controls height-zero wall points (the
fifteenth-pass classification), not pivot crossings; height
is positive on the whole parent locus by definition.  The
arc is abstract in Lean, but it has a credible paper-level
genuine realization (explicit `γ` on the three disjoint
parameter intervals, pass-sixteen-style bulge extension;
sectors bundle not constructed), with positive height and
leg floors, so smoothness, Jordan separation, finite wall
slice, and protected-slice floors do not force coherence
either.  That realization necessarily violates `NoExtra`:
the extra triple's coordinates lie in both testing wings.
Whether `NoExtra`, or square exclusion used at full
strength, forces sign coherence remains open; a
`NoExtra`-compatible extra triple forces both coordinates
to fold, and the resulting factoring constraints are the
sharp realizability obstacle.  The exact hypothesis the
common conclusion needs is weaker still, half-subfamily
existence (`common_of_halfSubfamily`), implied by both sign
coherence and `Only`-subfamily existence and implying
neither.  Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.SignCoherence
open Set Real SidePasting Transport Mirror Nested ParentPath
open scoped unitInterval

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple}
variable {b s d : ℝ}

/-- Sign coherence of one half: one of the two closed halves
of `T` cut by the wall `pivot = d` is preconnected.  Both
wall parents lie in both halves, so this is exactly the
input `Nested.half_connected` extracts from `Only`. -/
def SignCoherent (T : Set Triple) (d : ℝ) : Prop :=
  ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
    IsPreconnected (T ∩ half pivot d e)

/-- `Only` implies sign coherence, via
`Nested.half_connected`.  The converse is false
(`signFamilySq_signCoherent` with
`signFamilySq_not_only` below), so sign coherence is
strictly weaker than `Only` for `T` itself. -/
theorem signCoherent_of_only (u : UnitPair A k b s d T)
    (w : Only T b A.r A.c s d) : SignCoherent T d := by
  have c : Continuous pivot :=
    continuous_snd.comp continuous_snd
  obtain ⟨e, he, hpre⟩ :=
    half_connected u.parents.1 c w u.left u.right rfl rfl
  exact ⟨e, he, hpre⟩

/-- Sign coherence suffices for the full `Nested.common`
conclusion, bypassing `Only` entirely: shrink `T` to the
preconnected half.  This is the exact statement any
geometric argument must supply if it does not supply
wall-deletion connectivity. -/
theorem common_of_signCoherent (u : UnitPair A k b s d T)
    (h : SignCoherent T d) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∃ Q ⊆ T, UnitPair A k b s d Q ∧ Q ⊆ half pivot d e ∧
        Leaning Test.F (upper '' Q) d e ∧
        Leaning Test.E (lower '' Q) d e := by
  obtain ⟨e, he, hpre⟩ := h
  let Q := T ∩ half pivot d e
  refine ⟨e, he, Q, inter_subset_left,
    ⟨u.calibrated, ⟨hpre, fun x hx => u.parents.2 x hx.1⟩,
      ⟨u.left, by simp [half, pivot]⟩,
      ⟨u.right, by simp [half, pivot]⟩,
      u.origin, u.one, u.br, u.cs⟩, inter_subset_right, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    simpa [half, base, Test.sign, upper, pivot,
      show (-1 : ℝ) ≠ 1 by norm_num] using ht.2
  rintro _ ⟨t, ht, rfl⟩
  simpa [half, base, Test.sign, lower, pivot] using ht.2

/-- Half-subfamily existence: some preconnected subfamily
containing both wall parents lies in one closed half.  This
is the exact hypothesis the `Nested.common` conclusion
needs; sign coherence and `Only`-subfamily existence both
imply it, and it implies neither (the `sin²` arc below for
the first, a clean arc with a sign-changing spike, abstract,
for the second). -/
def HalfSubfamily (A : Reading) (k : Sectors A.γ)
    (b s d : ℝ) (T : Set Triple) : Prop :=
  ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
    ∃ Q ⊆ T, UnitPair A k b s d Q ∧ Q ⊆ half pivot d e

/-- Half-subfamily existence gives the full common
conclusion; the leaning conclusions are automatic from
`Q ⊆ half pivot d e`. -/
theorem common_of_halfSubfamily (_u : UnitPair A k b s d T)
    (h : HalfSubfamily A k b s d T) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∃ Q ⊆ T, UnitPair A k b s d Q ∧ Q ⊆ half pivot d e ∧
        Leaning Test.F (upper '' Q) d e ∧
        Leaning Test.E (lower '' Q) d e := by
  obtain ⟨e, he, Q, hQ, huQ, hhalf⟩ := h
  refine ⟨e, he, Q, hQ, huQ, hhalf, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have := hhalf ht
    simpa [half, base, Test.sign, upper, pivot,
      show (-1 : ℝ) ≠ 1 by norm_num] using this
  rintro _ ⟨t, ht, rfl⟩
  have := hhalf ht
  simpa [half, base, Test.sign, lower, pivot] using this

/-- Sign coherence implies half-subfamily existence, taking
`Q` to be the preconnected half itself. -/
theorem halfSubfamily_of_signCoherent
    (u : UnitPair A k b s d T) (h : SignCoherent T d) :
    HalfSubfamily A k b s d T := by
  obtain ⟨e, he, Q, hQ, huQ, hhalf, -, -⟩ :=
    common_of_signCoherent u h
  exact ⟨e, he, Q, hQ, huQ, hhalf⟩

/-- `Only`-subfamily existence (equivalently wall-deletion
connectivity, by `exists_only_iff_connectedComponent`)
implies half-subfamily existence, applying `Nested.common`
inside the subfamily.  Sign coherence and `Only`-subfamily
existence are therefore two incomparable sufficient
conditions for the common conclusion, both strictly weaker
than `Only` for `T` itself. -/
theorem halfSubfamily_of_onlySubfamily
    (h : ∃ Q ⊆ T, UnitPair A k b s d Q ∧
      Only Q b A.r A.c s d) :
    HalfSubfamily A k b s d T := by
  obtain ⟨Q, hQ, huQ, honly⟩ := h
  obtain ⟨e, he, Q', hQ', huQ', hhalf, -, -⟩ :=
    Nested.common huQ honly
  exact ⟨e, he, Q', hQ'.trans hQ, huQ', hhalf⟩

/-- Failure of sign coherence forces an extra wall triple:
if there were none, `Only` would hold and sign coherence
would follow.  The extra triple is a genuine parent triple
of positive height; square exclusion, which controls
height-zero wall points, does not forbid it. -/
theorem exists_extra_wall_of_not_signCoherent
    (u : UnitPair A k b s d T) (h : ¬ SignCoherent T d) :
    ∃ t ∈ T, pivot t = d ∧ t ≠ (b, A.c, d) ∧
      t ≠ (A.r, s, d) := by
  by_contra hcon
  push_neg at hcon
  apply h
  apply signCoherent_of_only u
  intro t ht hp
  by_cases h1 : t = (b, A.c, d)
  · exact Or.inl h1
  · exact Or.inr (hcon t ht hp h1)

/-- Failure of sign coherence forces the pivot to take both
signs on `T`: if the pivot stayed on one side of the wall,
that half would be all of `T`.  So sign incoherence is a
genuine pivot sign change plus separation of the halves,
not a height sign change. -/
theorem exists_pivot_signs_of_not_signCoherent
    (hpre : IsPreconnected T) (h : ¬ SignCoherent T d) :
    (∃ t ∈ T, d < pivot t) ∧ (∃ t ∈ T, pivot t < d) := by
  constructor
  · by_contra hcon
    push_neg at hcon
    apply h
    refine ⟨-1, Or.inr rfl, ?_⟩
    have : T ∩ half pivot d (-1) = T := by
      ext t
      simp only [mem_inter_iff, half, mem_setOf_eq,
        and_iff_left_iff_imp]
      intro ht
      have := hcon t ht
      linarith
    rw [this]
    exact hpre
  · by_contra hcon
    push_neg at hcon
    apply h
    refine ⟨1, Or.inl rfl, ?_⟩
    have : T ∩ half pivot d 1 = T := by
      ext t
      simp only [mem_inter_iff, half, mem_setOf_eq,
        and_iff_left_iff_imp]
      intro ht
      have := hcon t ht
      linarith
    rw [this]
    exact hpre

/-- Abstract arc family in triple space, parameterized by
the pivot profile `f`.  The first two coordinates increase
strictly, so every two-coordinate projection is injective,
as on the genuine parent locus. -/
def arcOf (f : ℝ → ℝ) (t : ℝ) : Triple :=
  (7 / 20 + t / 20, 11 / 20 + t / 20, f t)

theorem arcOf_injective (f : ℝ → ℝ) :
    Function.Injective (arcOf f) := by
  intro x y h
  have := congrArg Prod.fst h
  simp only [arcOf] at this
  linarith

theorem arcOf_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (arcOf f) := by
  unfold arcOf
  fun_prop (disch := assumption)

theorem arcOf_family_preconnected {f : ℝ → ℝ}
    (hf : Continuous f) :
    IsPreconnected (arcOf f '' Icc 0 2) :=
  isPreconnected_Icc.image _ (arcOf_continuous hf).continuousOn

/-- The arc satisfies the parent order `p < x < y < p + 1`
whenever the pivot profile is bounded by `1 / 4`, as both
profiles below are. -/
theorem arcOf_order {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (hf : |f t| ≤ 1 / 4) :
    (arcOf f t).2.2 < (arcOf f t).1 ∧
      (arcOf f t).1 < (arcOf f t).2.1 ∧
      (arcOf f t).2.1 < (arcOf f t).2.2 + 1 := by
  have h1 : -(1 / 4) ≤ f t := neg_le_of_abs_le hf
  have h2 : f t ≤ 1 / 4 := le_of_abs_le hf
  simp only [arcOf]
  constructor <;> [skip; constructor] <;> linarith [ht.1, ht.2]

/-- All two-coordinate projections are injective on the arc
family: the first or second coordinate already determines
the parameter.  These are the genuine-locus graph
properties (`locus_eq_of_fst_pivot_eq` and friends), so
they cannot exclude sign incoherence. -/
theorem arcOf_eq_of_fst_eq {f : ℝ → ℝ} {a b' : Triple}
    (ha : a ∈ arcOf f '' Icc 0 2)
    (hb : b' ∈ arcOf f '' Icc 0 2) (h : a.1 = b'.1) :
    a = b' := by
  obtain ⟨x, -, rfl⟩ := ha
  obtain ⟨y, -, rfl⟩ := hb
  have : x = y := by
    simp only [arcOf] at h
    linarith
  rw [this]

theorem arcOf_eq_of_snd_eq {f : ℝ → ℝ} {a b' : Triple}
    (ha : a ∈ arcOf f '' Icc 0 2)
    (hb : b' ∈ arcOf f '' Icc 0 2) (h : a.2.1 = b'.2.1) :
    a = b' := by
  obtain ⟨x, -, rfl⟩ := ha
  obtain ⟨y, -, rfl⟩ := hb
  have : x = y := by
    simp only [arcOf] at h
    linarith
  rw [this]

/-- No `Only` subfamily: any preconnected subfamily
containing both wall parents contains the extra wall triple
at parameter `1`, by first-coordinate IVT, whenever the
profile vanishes at `0`, `1`, and `2`.  Hence
wall-deletion connectivity fails for both profiles below. -/
theorem arcOf_no_only_subfamily {f : ℝ → ℝ}
    (_hf0 : f 0 = 0) (hf1 : f 1 = 0) (_hf2 : f 2 = 0)
    {Q : Set Triple} (hQ : Q ⊆ arcOf f '' Icc 0 2)
    (hc : IsPreconnected Q)
    (hleft : (7 / 20, 11 / 20, 0) ∈ Q)
    (hright : (9 / 20, 13 / 20, 0) ∈ Q) :
    ¬ Only Q (7 / 20) (9 / 20) (11 / 20) (13 / 20) 0 := by
  intro honly
  have hproj : IsPreconnected (Prod.fst '' Q) :=
    hc.image _ continuous_fst.continuousOn
  have hmid : (2 / 5 : ℝ) ∈ Prod.fst '' Q :=
    hproj.Icc_subset ⟨(7 / 20, 11 / 20, 0), hleft, rfl⟩
      ⟨(9 / 20, 13 / 20, 0), hright, rfl⟩
      ⟨by norm_num, by norm_num⟩
  obtain ⟨q, hqQ, hq1⟩ := hmid
  obtain ⟨u, -, hqu⟩ := hQ hqQ
  have hu1 : u = 1 := by
    have := congrArg Prod.fst hqu
    simp only [arcOf] at this
    rw [hq1] at this
    linarith
  have hq : q = (2 / 5, 3 / 5, 0) := by
    rw [← hqu, hu1]
    simp [arcOf, hf1]
    norm_num
  rcases honly q hqQ (by rw [hq]; rfl) with h | h <;>
    rw [hq] at h <;> simp at h <;> norm_num at h

/-- The sign-incoherent profile: pivot `sin (π t) / 4`,
positive on the first half of the arc, negative on the
second, vanishing exactly at the two wall parents and the
separating extra triple. -/
def signProfile (t : ℝ) : ℝ := Real.sin (π * t) / 4

def signFamily : Set Triple := arcOf signProfile '' Icc 0 2

theorem signProfile_continuous : Continuous signProfile := by
  unfold signProfile
  fun_prop

theorem signProfile_abs_le (t : ℝ) : |signProfile t| ≤ 1 / 4 := by
  unfold signProfile
  rw [abs_div]
  have h := Real.abs_sin_le_one (π * t)
  have : |(4 : ℝ)| = 4 := by norm_num
  rw [this]
  linarith

theorem signFamily_preconnected : IsPreconnected signFamily :=
  arcOf_family_preconnected signProfile_continuous

theorem signFamily_order {a : Triple} (ha : a ∈ signFamily) :
    a.2.2 < a.1 ∧ a.1 < a.2.1 ∧ a.2.1 < a.2.2 + 1 := by
  obtain ⟨t, ht, rfl⟩ := ha
  exact arcOf_order ht (signProfile_abs_le t)

theorem signFamily_wall {a : Triple} (ha : a ∈ signFamily)
    (hp : pivot a = 0) :
    a = (7 / 20, 11 / 20, 0) ∨ a = (2 / 5, 3 / 5, 0) ∨
      a = (9 / 20, 13 / 20, 0) := by
  obtain ⟨t, ht, rfl⟩ := ha
  have hsin : Real.sin (π * t) = 0 := by
    have : signProfile t = 0 := hp
    unfold signProfile at this
    linarith [this]
  have ht01 : t = 0 ∨ t = 1 ∨ t = 2 := by
    rcases ht with ⟨ht0, ht2⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · exact Or.inl rfl
    rcases eq_or_lt_of_le ht2 with rfl | ht2'
    · exact Or.inr (Or.inr rfl)
    by_cases h1 : t = 1
    · exact Or.inr (Or.inl h1)
    exfalso
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hpos : 0 < Real.sin (π * t) :=
        Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos ht0')
          (by nlinarith [Real.pi_pos])
      rw [hsin] at hpos
      exact lt_irrefl 0 hpos
    · have h1' : Real.sin (π * t) =
          -Real.sin (π * (t - 1)) := by
        have : π * t = π * (t - 1) + π := by ring
        rw [this, Real.sin_add_pi]
      have hpos : 0 < Real.sin (π * (t - 1)) :=
        Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos (by linarith))
          (by nlinarith [Real.pi_pos])
      linarith
  rcases ht01 with rfl | rfl | rfl
  · exact Or.inl (by simp [arcOf, signProfile])
  · exact Or.inr (Or.inl (by
      simp [arcOf, signProfile]
      norm_num))
  · refine Or.inr (Or.inr ?_)
    have h2π : π * (2 : ℝ) = 2 * π := by ring
    simp [arcOf, signProfile, h2π, Real.sin_two_pi]
    norm_num

theorem signFamily_no_only_subfamily {Q : Set Triple}
    (hQ : Q ⊆ signFamily) (hc : IsPreconnected Q)
    (hleft : (7 / 20, 11 / 20, 0) ∈ Q)
    (hright : (9 / 20, 13 / 20, 0) ∈ Q) :
    ¬ Only Q (7 / 20) (9 / 20) (11 / 20) (13 / 20) 0 := by
  apply arcOf_no_only_subfamily _ _ _ hQ hc hleft hright <;>
    simp [signProfile]
  have h2π : π * (2 : ℝ) = 2 * π := by ring
  simp [h2π, Real.sin_two_pi]

/-- Sign coherence fails for the sine arc: the upper half
misses the arc near parameter `3 / 2` (pivot `-1 / 4`) and
the lower half misses it near parameter `1 / 2` (pivot
`1 / 4`), so by first-coordinate IVT neither half is
preconnected.  Together with path-connectedness, parent
order, injective projections, and the three-point wall
slice, this kills sign coherence and wall-deletion
connectivity as formalisms over the constraints on `T`
alone. -/
theorem signFamily_not_signCoherent :
    ¬ SignCoherent signFamily 0 := by
  rintro ⟨e, he, hpre⟩
  have hleft : (7 / 20, 11 / 20, 0) ∈
      signFamily ∩ half pivot 0 e := by
    constructor
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, by
        simp [arcOf, signProfile]⟩
    · simp [half, pivot]
  have hright : (9 / 20, 13 / 20, 0) ∈
      signFamily ∩ half pivot 0 e := by
    constructor
    · refine ⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩
      have h2π : π * (2 : ℝ) = 2 * π := by ring
      simp [arcOf, signProfile, h2π, Real.sin_two_pi]
      norm_num
    · simp [half, pivot]
  have hproj : IsPreconnected
      (Prod.fst '' (signFamily ∩ half pivot 0 e)) :=
    hpre.image _ continuous_fst.continuousOn
  rcases he with rfl | rfl
  · have hmid : (17 / 40 : ℝ) ∈
        Prod.fst '' (signFamily ∩ half pivot 0 1) :=
      hproj.Icc_subset ⟨_, hleft, rfl⟩ ⟨_, hright, rfl⟩
        ⟨by norm_num, by norm_num⟩
    obtain ⟨a, ⟨haF, haH⟩, ha1⟩ := hmid
    obtain ⟨t, -, hat⟩ := haF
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
    simp only [half, mem_setOf_eq] at haH
    rw [hpiv] at haH
    norm_num at haH
  · have hmid : (3 / 8 : ℝ) ∈
        Prod.fst '' (signFamily ∩ half pivot 0 (-1)) :=
      hproj.Icc_subset ⟨_, hleft, rfl⟩ ⟨_, hright, rfl⟩
        ⟨by norm_num, by norm_num⟩
    obtain ⟨a, ⟨haF, haH⟩, ha1⟩ := hmid
    obtain ⟨t, -, hat⟩ := haF
    have ht : t = 1 / 2 := by
      have := congrArg Prod.fst hat
      simp only [arcOf] at this
      rw [ha1] at this
      linarith
    have hpiv : pivot a = 1 / 4 := by
      rw [← hat, ht]
      have hsin : Real.sin (π * (1 / 2 : ℝ)) = 1 := by
        have h12 : π * (1 / 2 : ℝ) = π / 2 := by ring
        rw [h12]
        exact Real.sin_pi_div_two
      show signProfile (1 / 2 : ℝ) = 1 / 4
      unfold signProfile
      rw [hsin]
    simp only [half, mem_setOf_eq] at haH
    rw [hpiv] at haH
    norm_num at haH

/-- The sign-coherent profile: pivot `sin² (π t) / 4`,
nonnegative throughout, still vanishing at the extra wall
triple. -/
def signProfileSq (t : ℝ) : ℝ := (Real.sin (π * t)) ^ 2 / 4

def signFamilySq : Set Triple :=
  arcOf signProfileSq '' Icc 0 2

theorem signProfileSq_continuous : Continuous signProfileSq := by
  unfold signProfileSq
  fun_prop

/-- The `sin²` arc is sign-coherent: its upper half is the
whole family. -/
theorem signFamilySq_signCoherent :
    SignCoherent signFamilySq 0 := by
  refine ⟨1, Or.inl rfl, ?_⟩
  have hEq : signFamilySq ∩ half pivot 0 1 = signFamilySq := by
    ext a
    simp only [mem_inter_iff, half, mem_setOf_eq,
      and_iff_left_iff_imp]
    intro ha
    obtain ⟨t, -, rfl⟩ := ha
    have hnn : 0 ≤ signProfileSq t := by
      unfold signProfileSq
      positivity
    show (0 : ℝ) ≤ 1 * (signProfileSq t - 0)
    linarith
  rw [hEq]
  exact arcOf_family_preconnected signProfileSq_continuous

/-- But `Only` fails for the `sin²` arc itself, and indeed
no `Only` subfamily exists: sign coherence is strictly
weaker than `Only`, and does not imply wall-deletion
connectivity. -/
theorem signFamilySq_not_only :
    ¬ Only signFamilySq (7 / 20) (9 / 20) (11 / 20)
      (13 / 20) 0 := by
  intro honly
  have hmem : (2 / 5, 3 / 5, 0) ∈ signFamilySq := by
    refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [arcOf, signProfileSq]
    norm_num
  rcases honly _ hmem rfl with h | h <;> simp at h <;> norm_num at h

theorem signFamilySq_no_only_subfamily {Q : Set Triple}
    (hQ : Q ⊆ signFamilySq) (hc : IsPreconnected Q)
    (hleft : (7 / 20, 11 / 20, 0) ∈ Q)
    (hright : (9 / 20, 13 / 20, 0) ∈ Q) :
    ¬ Only Q (7 / 20) (9 / 20) (11 / 20) (13 / 20) 0 := by
  apply arcOf_no_only_subfamily _ _ _ hQ hc hleft hright <;>
    simp [signProfileSq]
  have h2π : π * (2 : ℝ) = 2 * π := by ring
  simp [h2π, Real.sin_two_pi]

end SquarePeg.SignCoherence
end
