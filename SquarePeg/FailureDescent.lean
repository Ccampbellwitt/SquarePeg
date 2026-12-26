import SquarePeg.KiteParent
import SquarePeg.NestedSigned

/-!
# Feeding NoExtra/Only failure branches back as descent

Twelfth pass (December 24).  The Dec 19--20 transport package
consumes two selection hypotheses:

* `Transport.NoExtra A b s`: no extra quarter-turn contacts,
  `i * γ t ∉ range γ` for `t ∈ (b, A.r)` and
  `-i * γ t ∉ range γ` for `t ∈ (A.c, s)`;
* `Nested.Only T b A.r A.c s d`: the only triples in the
  preconnected parent family `T` at pivot `d` are the two wall
  parents `(b, A.c, d)` and `(A.r, s, d)`.

Both are false as stated in general, with structured failure
branches.  This pass asks whether failure can be fed back as
descent: a smaller parent, a new parent family, a quartet, or a
square, with a well-founded measure.

Pass criteria, stated in advance.  Close: a failure branch yields
a strictly smaller instance of the same package (or a quartet /
square) with a terminating measure.  Kill: failure branches are
consistent with no descent, formalized.  Conditional: the exact
extra hypothesis that would make descent work is named.

Verdict: conditional, with the naive forms killed.

1. **Failure is exactly extra contact / extra triple.**
   `noExtra_failure_iff` and `only_failure_iff` are the
   push-negation forms.  Under `NoExtra`, an extra pivot-`d`
   triple is forced into the side gaps or straddling:
   `extra_triple_location_of_noExtra` gives
   `(x < b ∨ A.r < x) ∧ (y < A.c ∨ s < y)`, and
   `extra_triple_cases_of_noExtra` enumerates the four regions
   (left cluster, straddling, middle gap `A.r < x < y < A.c`,
   right cluster).  In particular an extra triple with
   `x ∈ (b, A.r)` or `y ∈ (A.c, s)` *is* a `NoExtra` failure
   (`noExtra_failure_of_extra_triple_left/right`): the two
   failure branches overlap, they are not independent descent
   inputs.

2. **A failure contact is a parent triple only conditionally,
   and not a member of `T`.**
   `parentTriple_of_noExtra_failure_left/right`: a left contact
   `i * γ t = γ u` with parameter order `d < t < u < d + 1` and
   interior prediction `0 < ρ (γ t + γ u)` is a parent triple
   `(t, u, d)`.  Neither order nor interiority comes from the
   contact.  Interiority failing by equality is a square
   (`square_of_contact_prediction_mem`: prediction on the curve
   completes the square `0, γ t, i * γ t, γ t + i * γ t`), so
   under square exclusion the prediction height is nonzero and
   its sign is the missing input, as in the label-branch pass.
   Even granted a parent triple, enlarging `T` by it preserves
   `Parents` only under a closure condition
   (`parents_insert_of_mem_closure`), and that condition is
   necessary in general (`mem_closure_of_parents_insert`):
   failure does not manufacture preconnectedness.

3. **No clear-subinterval descent.**  On the unit circle
   `NoExtra` fails on *every* subinterval
   (`not_clear_unitCircle_left/right`): `i * γ t = γ (t + 1/4)`
   always.  So "shrink to a clear subinterval" has no floor;
   the contact set can be everything.  (The unit circle has no
   parent package — `Parents` is empty there — so this kills
   the descent *mechanism* from failure alone, not a package
   statement.)

4. **No forced leg descent.**  An extra triple has leg
   `‖γ x‖` with `‖γ y‖ = ‖γ x‖` and prediction norm
   `√2 * ‖γ x‖` (`extra_triple_leg_norms`).  Descent in leg
   scale is exactly the extra hypothesis `‖γ x‖ < 1`
   (the wall leg is `‖γ b‖ = 1`); nothing in failure forces
   it, and real-valued measures without a floor do not
   terminate (`exists_strictAnti_pos`).

What survives is a conditional: failure contact + parameter
order + interior prediction + closure in `T` gives an enlarged
parent family in which `Only` fails at a named triple, and
leg descent is exactly `‖γ x‖ < 1`.  Realizing those inputs,
or a measure with a floor, is the remaining core.  C4/ROOT
remain open.
-/

noncomputable section
namespace SquarePeg.FailureDescent
open Set Real SidePasting Transport Mirror Nested KiteParent
open scoped unitInterval

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s d : ℝ}

/-- Failure of `NoExtra` is exactly an extra quarter-turn
contact on one of the two wings. -/
theorem noExtra_failure_iff :
    ¬ NoExtra A b s ↔
      (∃ t ∈ Ioo b A.r, ∃ u, Complex.I * A.γ t = A.γ u) ∨
      (∃ t ∈ Ioo A.c s, ∃ u, -Complex.I * A.γ t = A.γ u) := by
  unfold NoExtra Transport.Clear
  simp only [not_and_or, not_forall, _root_.not_imp, not_not, mem_range]
  constructor
  · rintro (⟨t, ht, u, hu⟩ | ⟨t, ht, u, hu⟩)
    · exact Or.inl ⟨t, ht, u, hu.symm⟩
    · exact Or.inr ⟨t, ht, u, hu.symm⟩
  · rintro (⟨t, ht, u, hu⟩ | ⟨t, ht, u, hu⟩)
    · exact Or.inl ⟨t, ht, u, hu.symm⟩
    · exact Or.inr ⟨t, ht, u, hu.symm⟩

/-- Failure of `Only` is exactly an extra triple at pivot `d`. -/
theorem only_failure_iff :
    ¬ Only T b A.r A.c s d ↔
      ∃ t ∈ T, pivot t = d ∧ t ≠ (b, A.c, d) ∧ t ≠ (A.r, s, d) := by
  unfold Only
  simp only [not_forall, _root_.not_imp, not_or]
  constructor
  · rintro ⟨t, ht, hp, h1, h2⟩
    exact ⟨t, ht, hp, h1, h2⟩
  · rintro ⟨t, ht, hp, h1, h2⟩
    exact ⟨t, ht, hp, h1, h2⟩

/-- An extra pivot-`d` triple with first coordinate in the left
testing arc is exactly a left `NoExtra` failure. -/
theorem noExtra_failure_of_extra_triple_left (u : UnitPair A k b s d T)
    {x y : ℝ} (h : (x, y, d) ∈ T) (_hx : x ∈ Ioo b A.r) :
    ∃ u' , Complex.I * A.γ x = A.γ u' := by
  obtain ⟨-, heq, -⟩ := u.parents.2 _ h
  change A.γ y - A.γ d = Complex.I * (A.γ x - A.γ d) at heq
  refine ⟨y, ?_⟩
  rw [u.origin, sub_zero, sub_zero] at heq
  exact heq.symm

/-- An extra pivot-`d` triple with second coordinate in the
right testing arc is exactly a right `NoExtra` failure. -/
theorem noExtra_failure_of_extra_triple_right (u : UnitPair A k b s d T)
    {x y : ℝ} (h : (x, y, d) ∈ T) (_hy : y ∈ Ioo A.c s) :
    ∃ u' , -Complex.I * A.γ y = A.γ u' := by
  obtain ⟨-, heq, -⟩ := u.parents.2 _ h
  change A.γ y - A.γ d = Complex.I * (A.γ x - A.γ d) at heq
  refine ⟨x, ?_⟩
  rw [u.origin, sub_zero, sub_zero] at heq
  rw [heq, ← mul_assoc]
  simp

/-- Under `NoExtra`, an extra pivot-`d` triple is forced out of
both testing arcs and off their endpoints: first coordinate
strictly left of `b` or strictly right of `A.r`, second
coordinate strictly left of `A.c` or strictly right of `s`.
The endpoint exclusions use injectivity on one period: e.g.
`x = b` forces `γ y = i = γ A.c`, hence `y = A.c`, the left
wall parent itself. -/
theorem extra_triple_location_of_noExtra (u : UnitPair A k b s d T)
    (n : NoExtra A b s) {x y : ℝ} (h : (x, y, d) ∈ T)
    (h1 : (x, y, d) ≠ (b, A.c, d)) (h2 : (x, y, d) ≠ (A.r, s, d)) :
    (x < b ∨ A.r < x) ∧ (y < A.c ∨ s < y) := by
  obtain ⟨hord, heq, -⟩ := u.parents.2 _ h
  change d < x ∧ x < y ∧ y < d + 1 at hord
  obtain ⟨hdx, hxy, hyd⟩ := hord
  change A.γ y - A.γ d = Complex.I * (A.γ x - A.γ d) at heq
  rw [u.origin, sub_zero, sub_zero] at heq
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  have hbr : b < A.r := u.br
  have hcs : A.c < s := u.cs
  -- injectivity on the open period, from calibration
  have hinj : ∀ p q : ℝ, d < p → p < d + 1 → d < q → q < d + 1 →
      A.γ p = A.γ q → p = q := by
    intro p q hp hp1 hq hq1 hpq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact u.calibrated.ne (by linarith) (by linarith) hpq
    · exact u.calibrated.ne (by linarith) (by linarith) hpq.symm
  have hdc : d < A.c ∧ A.c < d + 1 := ⟨by linarith, by linarith⟩
  have hds : d < s ∧ s < d + 1 := ⟨by linarith, hsd⟩
  have hdb' : d < b ∧ b < d + 1 := ⟨hdb, by linarith⟩
  have hdr : d < A.r ∧ A.r < d + 1 := ⟨by linarith, by linarith⟩
  constructor
  · by_contra hcon
    have hxb : b ≤ x := le_of_not_gt (fun h => hcon (Or.inl h))
    have hxr : x ≤ A.r := le_of_not_gt (fun h => hcon (Or.inr h))
    rcases hxb.eq_or_lt with rfl | hxb'
    · -- x = b forces y = A.c, the left wall parent
      have : A.γ y = A.γ A.c := by
        rw [heq, u.one, mul_one, A.data.atC]
      have hy : y = A.c := hinj y A.c (by linarith) hyd hdc.1 hdc.2 this
      exact h1 (by rw [hy])
    · rcases hxr.eq_or_lt with rfl | hxr'
      · -- x = A.r forces y = s, the right wall parent
        have : A.γ y = A.γ s := by
          rw [heq, A.data.atR, u.last_mark]
        have hy : y = s := hinj y s (by linarith) hyd hds.1 hds.2 this
        exact h2 (by rw [hy])
      · exact n.1 x ⟨hxb', hxr'⟩ ⟨y, heq⟩
  · by_contra hcon
    have hyc : A.c ≤ y := le_of_not_gt (fun h => hcon (Or.inl h))
    have hys : y ≤ s := le_of_not_gt (fun h => hcon (Or.inr h))
    rcases hyc.eq_or_lt with rfl | hyc'
    · -- y = A.c forces x = b
      have : A.γ x = A.γ b := by
        have h3 : Complex.I * A.γ x = Complex.I := by
          rw [← heq, A.data.atC]
        rw [u.one]
        exact mul_left_cancel₀ Complex.I_ne_zero (by simpa using h3)
      have hx : x = b := hinj x b hdx (by linarith) hdb'.1 hdb'.2 this
      exact h1 (by rw [hx])
    · rcases hys.eq_or_lt with rfl | hys'
      · -- y = s forces x = A.r
        have : A.γ x = A.γ A.r := by
          have h3 : Complex.I * A.γ x = Complex.I * A.R := by
            rw [← heq, u.last_mark]
          rw [A.data.atR]
          exact mul_left_cancel₀ Complex.I_ne_zero h3
        have hx : x = A.r := hinj x A.r hdx (by linarith) hdr.1 hdr.2 this
        exact h2 (by rw [hx])
      · exact n.2 y ⟨hyc', hys'⟩ ⟨x, by
          rw [heq, ← mul_assoc]; simp⟩

/-- The four regions an extra triple can occupy under
`NoExtra`: left cluster, straddling, middle gap, right
cluster. -/
theorem extra_triple_cases_of_noExtra (u : UnitPair A k b s d T)
    (n : NoExtra A b s) {x y : ℝ} (h : (x, y, d) ∈ T)
    (h1 : (x, y, d) ≠ (b, A.c, d)) (h2 : (x, y, d) ≠ (A.r, s, d)) :
    (x < b ∧ y < A.c) ∨ (x < b ∧ s < y) ∨
    (A.r < x ∧ y < A.c) ∨ (A.r < x ∧ s < y) := by
  obtain ⟨hx | hx, hy | hy⟩ :=
    extra_triple_location_of_noExtra u n h h1 h2
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr (Or.inl ⟨hx, hy⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))

/-- Anti-descent in parameter interval: repackaging an extra
triple as a wall parent strictly expands the left testing
arc, in either role.  The extra triple's first coordinate is
outside `[b, A.r]` under `NoExtra`
(`extra_triple_location_of_noExtra`), so the new arc
`A.r - x` (extra as left parent) or `x - b` (extra as right
parent) exceeds `A.r - b`. -/
theorem extra_triple_interval_expands (u : UnitPair A k b s d T)
    (n : NoExtra A b s) {x y : ℝ} (h : (x, y, d) ∈ T)
    (h1 : (x, y, d) ≠ (b, A.c, d)) (h2 : (x, y, d) ≠ (A.r, s, d)) :
    A.r - b < A.r - x ∨ A.r - b < x - b := by
  obtain ⟨hx | hx, -⟩ := extra_triple_location_of_noExtra u n h h1 h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Leg norms of an extra triple: both legs equal `‖γ x‖`,
prediction norm `√2 * ‖γ x‖`.  Leg descent relative to the
unit wall legs is exactly the extra hypothesis `‖γ x‖ < 1`;
failure alone does not supply it. -/
theorem extra_triple_leg_norms (u : UnitPair A k b s d T)
    {x y : ℝ} (h : (x, y, d) ∈ T) :
    ‖A.γ y‖ = ‖A.γ x‖ ∧
    ‖A.γ x + A.γ y - A.γ d‖ = Real.sqrt 2 * ‖A.γ x‖ := by
  obtain ⟨-, heq, -⟩ := u.parents.2 _ h
  change A.γ y - A.γ d = Complex.I * (A.γ x - A.γ d) at heq
  rw [u.origin, sub_zero, sub_zero] at heq
  constructor
  · rw [heq]; simp
  · rw [heq, u.origin, sub_zero]
    have hfact : A.γ x + Complex.I * A.γ x
        = (1 + Complex.I) * A.γ x := by ring
    rw [hfact, norm_mul]
    congr 1
    rw [Complex.norm_def]
    simp [Complex.normSq]
    norm_num


/-- A left failure contact with parameter order and interior
prediction is a parent triple.  Order and interiority are
exact extra hypotheses: the contact alone supplies neither. -/
theorem parentTriple_of_noExtra_failure_left (u : UnitPair A k b s d T)
    {t v : ℝ} (hcontact : Complex.I * A.γ t = A.γ v)
    (hord : d < t ∧ t < v ∧ v < d + 1)
    (hint : 0 < k.ρ (A.γ t + A.γ v - A.γ d)) :
    ParentTriple k (t, v, d) := by
  refine ⟨hord, ?_, hint⟩
  show A.γ v - A.γ d = Complex.I * (A.γ t - A.γ d)
  rw [u.origin, sub_zero, sub_zero, ← hcontact]

/-- A right failure contact with parameter order and interior
prediction is a parent triple. -/
theorem parentTriple_of_noExtra_failure_right (u : UnitPair A k b s d T)
    {t v : ℝ} (hcontact : -Complex.I * A.γ t = A.γ v)
    (hord : d < v ∧ v < t ∧ t < d + 1)
    (hint : 0 < k.ρ (A.γ v + A.γ t - A.γ d)) :
    ParentTriple k (v, t, d) := by
  refine ⟨hord, ?_, hint⟩
  show A.γ t - A.γ d = Complex.I * (A.γ v - A.γ d)
  rw [u.origin, sub_zero, sub_zero, ← hcontact, ← mul_assoc]
  simp

/-- If the prediction of a failure contact lies on the curve,
the contact completes a square: vertices
`0, γ t, i * γ t, γ t + i * γ t`.  Hence under square
exclusion prediction height is nonzero, and its sign is the
missing input. -/
theorem square_of_contact_prediction_mem {γ : ℝ → ℂ} {t v : ℝ}
    (h0 : γ d = 0) (hcontact : Complex.I * γ t = γ v)
    (hne : γ t ≠ 0)
    (hpred : γ t + γ v - γ d ∈ range γ) :
    Exchange.HasCenteredSquare (range γ) := by
  refine ⟨(1 + Complex.I) * γ t / 2, (1 - Complex.I) * γ t / 2,
    div_ne_zero (mul_ne_zero (by
      intro h
      have hre := congrArg Complex.re h
      simp at hre) hne) (by norm_num), ?_, ?_, ?_, ?_⟩
  · have : (1 + Complex.I) * γ t / 2 + (1 - Complex.I) * γ t / 2
        = γ t := by ring
    rw [this]; exact mem_range_self t
  · have : (1 + Complex.I) * γ t / 2
        + Complex.I * ((1 - Complex.I) * γ t / 2)
        = γ t + γ v - γ d := by
      rw [h0, sub_zero, ← hcontact]
      linear_combination -(γ t / 2) * Complex.I_mul_I
    rw [this]; exact hpred
  · have : (1 + Complex.I) * γ t / 2 - (1 - Complex.I) * γ t / 2
        = γ v := by
      rw [← hcontact]; ring
    rw [this]; exact mem_range_self v
  · have : (1 + Complex.I) * γ t / 2
        - Complex.I * ((1 - Complex.I) * γ t / 2)
        = γ d := by
      rw [h0]
      linear_combination (γ t / 2) * Complex.I_mul_I
    rw [this]; exact mem_range_self d

/-- Enlarging a parent family by a new parent triple
preserves `Parents` under a closure condition. -/
theorem parents_insert_of_mem_closure {t : Triple}
    (hT : Parents k T) (ht : ParentTriple k t)
    (hcl : t ∈ closure T) :
    Parents k (insert t T) := by
  constructor
  · exact hT.1.subset_closure (subset_insert t T)
      (insert_subset hcl subset_closure)
  · intro s hs
    rcases mem_insert_iff.mp hs with rfl | hs
    · exact ht
    · exact hT.2 s hs

/-- The closure condition is necessary: if enlarging a
nonempty parent family by `t` is preconnected, then `t` is in
the closure.  Failure does not manufacture preconnectedness. -/
theorem mem_closure_of_parents_insert {t : Triple}
    (hne : T.Nonempty) (h : Parents k (insert t T)) :
    t ∈ closure T := by
  by_contra hcl
  obtain ⟨x, hx⟩ := hne
  have hsub : insert t T ⊆ closure T ∪ {t} :=
    insert_subset (mem_union_right _ rfl)
      (fun s hs => mem_union_left _ (subset_closure hs))
  obtain ⟨z, hz, hzcl, hzt⟩ :=
    (isPreconnected_closed_iff.mp h.1) (closure T) {t}
      isClosed_closure isClosed_singleton hsub
      ⟨x, mem_insert_of_mem t hx, subset_closure hx⟩
      ⟨t, mem_insert t T, rfl⟩
  exact hcl (hzt ▸ hzcl)

/-- The wall-triple loop: with an extra triple in `T`, `Only`
fails for the original wall pair, and also for either
repackaging that promotes the extra triple to a wall parent
(under `NoExtra`, so the extra first coordinate is off
`[b, A.r]` and the demoted wall parent is a genuine third
triple).  No choice of two wall parents from the three
satisfies `Only` in the full family `T`. -/
theorem only_failure_loop (u : UnitPair A k b s d T)
    (n : NoExtra A b s) {x y : ℝ} (h : (x, y, d) ∈ T)
    (h1 : (x, y, d) ≠ (b, A.c, d)) (h2 : (x, y, d) ≠ (A.r, s, d)) :
    ¬ Only T b A.r A.c s d ∧
    ¬ Only T x A.r y s d ∧
    ¬ Only T b x A.c y d := by
  obtain ⟨hx | hx, -⟩ := extra_triple_location_of_noExtra u n h h1 h2
  · refine ⟨fun w => ?_, fun w => ?_, fun w => ?_⟩
    · rcases w _ h rfl with e | e
      · exact h1 e
      · exact h2 e
    · rcases w _ u.left rfl with e | e
      · exact absurd (congrArg Prod.fst e) (by simp; linarith [u.br])
      · exact absurd (congrArg Prod.fst e) (by simp; linarith [u.br])
    · rcases w _ u.right rfl with e | e
      · exact absurd (congrArg Prod.fst e) (by simp; linarith [u.br])
      · exact absurd (congrArg Prod.fst e) (by simp; linarith [u.br])
  · refine ⟨fun w => ?_, fun w => ?_, fun w => ?_⟩
    · rcases w _ h rfl with e | e
      · exact h1 e
      · exact h2 e
    · rcases w _ u.left rfl with e | e
      · exact absurd (congrArg Prod.fst e) (by simp; linarith [u.br])
      · exact absurd (congrArg Prod.fst e) (by simp; linarith [u.br])
    · rcases w _ u.right rfl with e | e
      · exact absurd (congrArg Prod.fst e) (by simp; linarith [u.br])
      · exact absurd (congrArg Prod.fst e) (by simp; linarith [u.br])

/-- No clear-subinterval descent from failure alone: on the
unit circle, `Clear` fails on every interval, both wings,
since quarter-turns of curve points are curve points.  The
contact set can be everything; there is no floor to shrink
to.  (No parent package exists on the circle, so this kills
the mechanism from failure alone.) -/
theorem not_clear_unitCircle_left {p q : ℝ} (hpq : p < q) :
    ¬ Transport.Clear C4Realization.γc Complex.I p q := by
  intro hclear
  have ht : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  apply hclear _ ht
  rw [C4Realization.mem_range_γc_iff]
  simp [C4Realization.norm_γc]

theorem not_clear_unitCircle_right {p q : ℝ} (hpq : p < q) :
    ¬ Transport.Clear C4Realization.γc (-Complex.I) p q := by
  intro hclear
  have ht : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  apply hclear _ ht
  rw [C4Realization.mem_range_γc_iff]
  simp [C4Realization.norm_γc]

/-- Real-valued descent measures without a floor do not
terminate: there are strictly decreasing positive sequences
with no positive lower bound attained as a minimum step.
Any descent on interval length, leg scale, or prediction
height needs a floor the package does not supply. -/
theorem exists_strictAnti_pos :
    ∃ f : ℕ → ℝ, (∀ n, 0 < f n) ∧ StrictAnti f ∧
      ∀ ε > 0, ∃ n, f n < ε := by
  refine ⟨fun n => (1 / 2) ^ n, fun n => by positivity,
    strictAnti_nat_of_succ_lt (fun n => by
      rw [pow_succ]
      have : (0:ℝ) < (1 / 2) ^ n := by positivity
      linarith), fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1/2 : ℝ) < 1 by norm_num)
  exact ⟨n, hn⟩

end SquarePeg.FailureDescent
end
