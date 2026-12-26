import SquarePeg.FailureDescent

/-!
# Extremal-contact dichotomy

Thirteenth pass (December 24).  The twelfth pass
(`FailureDescent`) left one extremal choice standing: the
failure-contact set is closed, so minimizing the contact
scale `σ t = ‖γ t‖` over it is attained -- but if every
failure point has `σ ≥ 1` the minimizer is an endpoint and
descent evaporates.  The hoped-for missing lemma was an
extremal-contact dichotomy: a minimal-scale failure point
has correct parameter order, positive prediction height, and
`σ ≤ 1 - δ` (or `σ ≤ 1/√2`), or the complementary
order/height cases yield a smaller configuration via flanking
prediction contacts.

Pass criteria, stated in advance.  Close: the minimal-scale
failure point provably has correct order, positive height,
and a scale bound giving descent / parent / quartet / square,
with the bad cases yielding a smaller configuration.  Kill:
the extremal point can have wrong order, negative height, or
`σ ≥ 1` with no smaller configuration, formalized by example
or model.  Conditional: the exact extra hypothesis is named.

Verdict: conditional, with the uniform scale bound and the
positive-height hope killed at the level of contact data
alone, and the exact dichotomy that *does* hold formalized.

1. **The contact set is compact and the minimum is
   attained.**  `ContactSet γ w p q` is the set of parameters
   in `[p, q]` whose quarter-turn `w * γ t` lies on the
   curve.  For continuous `γ` with closed range it is compact
   (`isCompact_contactSet`); on either wing of a `UnitPair`
   the endpoints are contacts of scale exactly `1`, so a
   minimal-scale contact exists with `σ ≤ 1`
   (`exists_min_leftContact`, `exists_min_rightContact`).

2. **The dichotomy that holds.**  Either some interior
   contact has `σ < 1` -- the leg-descent scale the twelfth
   pass isolated as the exact extra hypothesis, now produced
   as one branch of an extremal alternative -- or every
   contact on the wing has `σ ≥ 1`
   (`leftContact_dichotomy`, `rightContact_dichotomy`).  In
   the first branch the minimal-scale contact itself is
   interior with `σ < 1`.  No uniform gap `σ ≤ 1 - δ` and
   no bound `σ ≤ 1/√2` is available: on the unit circle
   every parameter is a contact of scale exactly `1`
   (`contactSet_unitCircle`, `scale_unitCircle`), so the
   second branch is realized with equality throughout.  (The
   circle has no `UnitPair`, so this kills the uniform bound
   and positive height as consequences of contact data alone,
   not a package statement; whether the `σ ≥ 1` branch is
   consistent with a full `UnitPair` plus square exclusion
   remains open.)

3. **Order and height at an interior contact are not forced
   by extremality.**  A left contact `i * γ t = γ u` has a
   unique partner parameter `u` in the open period
   (`exists_unique_partner_left`), and `u ≠ t`, so the order
   is correct (`t < u`) or reversed (`u < t < A.r`, in
   particular the partner is not in the right testing arc).
   Prediction height at the contact is `ρ (P * γ t)` with
   `P = 1 + i`, since `γ t + γ u = P * γ t`
   (`prediction_eq_P_mul`).  The trichotomy is the twelfth
   pass's, now packaged at an extremal interior contact
   (`extremal_leftContact_trichotomy`): correct order plus
   positive height gives a parent triple of leg `σ < 1`;
   zero height gives a square; negative height gives
   flanking prediction contacts on both sides
   (`LabelBranches.prediction_contact_left`), with no scale
   comparison to `σ` -- the flanking contacts are prediction
   contacts, not quarter-turn contacts, and minimality over
   the quarter-turn contact set does not constrain their
   scale.  On the unit circle the height at every contact is
   `1 - √2 < 0` (`height_unitCircle`), so positive height
   at the extremal point is false from contact data alone.

What remains is exactly the `σ ≥ 1` branch under a full
package, order/height control at an interior minimizer, or a
scale comparison for flanking prediction contacts.  C4/ROOT
remain open.
-/

noncomputable section
namespace SquarePeg.ExtremalContact
open Set Real SidePasting Transport Mirror Nested KiteParent
  FailureDescent LabelBranches Encounter
open scoped unitInterval

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s d : ℝ}

/-- The quarter-turn contact set on a parameter interval:
parameters `t ∈ [p, q]` with `w * γ t` on the curve.  On the
left wing `w = i`, `p = b`, `q = A.r`; on the right wing
`w = -i`, `p = A.c`, `q = s`.  Endpoints are included: they
are the wall contacts, of scale `1` in unit normalization. -/
def ContactSet (γ : ℝ → ℂ) (w : ℂ) (p q : ℝ) : Set ℝ :=
  {t ∈ Icc p q | w * γ t ∈ range γ}

theorem mem_contactSet {γ : ℝ → ℂ} {w : ℂ} {p q t : ℝ} :
    t ∈ ContactSet γ w p q ↔ t ∈ Icc p q ∧ w * γ t ∈ range γ :=
  Iff.rfl

/-- The contact set is compact for a continuous curve with
closed range: it is a closed subset of a compact interval,
cut out by the continuous map `t ↦ w * γ t`. -/
theorem isCompact_contactSet {γ : ℝ → ℂ} {w : ℂ} {p q : ℝ}
    (hγ : Continuous γ) (hrange : IsClosed (range γ)) :
    IsCompact (ContactSet γ w p q) := by
  have hclosed : IsClosed (ContactSet γ w p q) := by
    apply IsClosed.inter isClosed_Icc
    exact hrange.preimage (continuous_const.mul hγ)
  exact IsCompact.of_isClosed_subset isCompact_Icc hclosed
    (fun t ht => ht.1)

/-- A nonempty compact contact set has a minimal-scale
contact, and the minimal scale is at most the scale of any
given contact -- in particular at most `1` when an endpoint
contact of unit scale is present. -/
theorem exists_min_contactSet {γ : ℝ → ℂ} {w : ℂ} {p q : ℝ}
    (hγ : Continuous γ) (hrange : IsClosed (range γ))
    (hne : (ContactSet γ w p q).Nonempty) :
    ∃ t₀ ∈ ContactSet γ w p q,
      ∀ t ∈ ContactSet γ w p q, ‖γ t₀‖ ≤ ‖γ t‖ := by
  obtain ⟨t₀, ht₀, hmin⟩ :=
    (isCompact_contactSet hγ hrange).exists_isMinOn hne
      (continuous_norm.comp hγ).continuousOn
  exact ⟨t₀, ht₀, fun t ht => hmin ht⟩

/-- The extremal dichotomy on one wing, in abstract form:
given endpoint contacts of unit scale, either the
minimal-scale contact is interior with scale `< 1`, or every
contact has scale `≥ 1`.  The first branch is exactly the
leg-descent scale hypothesis of the twelfth pass, produced
as an alternative; the second branch is realized with
equality on the unit circle, so no uniform gap is
available. -/
theorem contactSet_dichotomy {γ : ℝ → ℂ} {w : ℂ} {p q : ℝ}
    (hγ : Continuous γ) (hrange : IsClosed (range γ))
    (hp : p ∈ ContactSet γ w p q) (hpscale : ‖γ p‖ = 1)
    (hqscale : ‖γ q‖ = 1) :
    (∃ t₀ ∈ Ioo p q, t₀ ∈ ContactSet γ w p q ∧ ‖γ t₀‖ < 1 ∧
      ∀ t ∈ ContactSet γ w p q, ‖γ t₀‖ ≤ ‖γ t‖) ∨
    (∀ t ∈ ContactSet γ w p q, 1 ≤ ‖γ t‖) := by
  obtain ⟨t₀, ht₀, hmin⟩ :=
    exists_min_contactSet hγ hrange ⟨p, hp⟩
  rcases lt_or_ge ‖γ t₀‖ 1 with hlt | hge
  · refine Or.inl ⟨t₀, ⟨?_, ?_⟩, ht₀, hlt, hmin⟩
    · rcases ht₀.1.1.eq_or_lt with rfl | h
      · rw [hpscale] at hlt; exact absurd hlt (lt_irrefl 1)
      · exact h
    · rcases ht₀.1.2.eq_or_lt with h | h
      · rw [h, hqscale] at hlt; exact absurd hlt (lt_irrefl 1)
      · exact h
  · exact Or.inr (fun t ht => le_trans hge (hmin t ht))

/-- The left wing endpoints are contacts of unit scale:
`i * γ b = i = γ A.c` and `i * γ A.r = i * R = γ s`. -/
theorem left_endpoints_mem (u : UnitPair A k b s d T) :
    b ∈ ContactSet A.γ Complex.I b A.r ∧
    A.r ∈ ContactSet A.γ Complex.I b A.r ∧
    ‖A.γ b‖ = 1 ∧ ‖A.γ A.r‖ = 1 := by
  refine ⟨⟨⟨le_refl b, u.br.le⟩, A.c, ?_⟩,
    ⟨⟨u.br.le, le_refl A.r⟩, s, ?_⟩, by rw [u.one]; simp,
    by rw [A.data.atR]; exact A.unit⟩
  · rw [u.one, mul_one, A.data.atC]
  · rw [A.data.atR, u.last_mark]

/-- The right wing endpoints are contacts of unit scale:
`-i * γ A.c = 1 = γ b` and `-i * γ s = R = γ A.r`. -/
theorem right_endpoints_mem (u : UnitPair A k b s d T) :
    A.c ∈ ContactSet A.γ (-Complex.I) A.c s ∧
    s ∈ ContactSet A.γ (-Complex.I) A.c s ∧
    ‖A.γ A.c‖ = 1 ∧ ‖A.γ s‖ = 1 := by
  refine ⟨⟨⟨le_refl A.c, u.cs.le⟩, b, ?_⟩,
    ⟨⟨u.cs.le, le_refl s⟩, A.r, ?_⟩,
    by rw [A.data.atC]; simp,
    by rw [u.last_mark]; simp [A.unit]⟩
  · rw [A.data.atC, u.one]
    simp
  · rw [u.last_mark, A.data.atR, ← mul_assoc]
    simp

/-- Minimal-scale left contact exists, of scale at most `1`. -/
theorem exists_min_leftContact (u : UnitPair A k b s d T) :
    ∃ t₀ ∈ ContactSet A.γ Complex.I b A.r, ‖A.γ t₀‖ ≤ 1 ∧
      ∀ t ∈ ContactSet A.γ Complex.I b A.r, ‖A.γ t₀‖ ≤ ‖A.γ t‖ := by
  obtain ⟨hb, -, hb1, -⟩ := left_endpoints_mem u
  obtain ⟨t₀, ht₀, hmin⟩ := exists_min_contactSet A.cg
    u.calibrated.compact.isClosed ⟨b, hb⟩
  exact ⟨t₀, ht₀, by rw [← hb1]; exact hmin b hb, hmin⟩

/-- Extremal dichotomy on the left wing: either the
minimal-scale contact is interior with leg `< 1` (the
descent scale), or every left contact has leg `≥ 1`. -/
theorem leftContact_dichotomy (u : UnitPair A k b s d T) :
    (∃ t₀ ∈ Ioo b A.r, t₀ ∈ ContactSet A.γ Complex.I b A.r ∧
      ‖A.γ t₀‖ < 1 ∧
      ∀ t ∈ ContactSet A.γ Complex.I b A.r, ‖A.γ t₀‖ ≤ ‖A.γ t‖) ∨
    (∀ t ∈ ContactSet A.γ Complex.I b A.r, 1 ≤ ‖A.γ t‖) := by
  obtain ⟨hb, -, hb1, hr1⟩ := left_endpoints_mem u
  exact contactSet_dichotomy A.cg u.calibrated.compact.isClosed
    hb hb1 hr1

/-- Extremal dichotomy on the right wing. -/
theorem rightContact_dichotomy (u : UnitPair A k b s d T) :
    (∃ t₀ ∈ Ioo A.c s, t₀ ∈ ContactSet A.γ (-Complex.I) A.c s ∧
      ‖A.γ t₀‖ < 1 ∧
      ∀ t ∈ ContactSet A.γ (-Complex.I) A.c s, ‖A.γ t₀‖ ≤ ‖A.γ t‖) ∨
    (∀ t ∈ ContactSet A.γ (-Complex.I) A.c s, 1 ≤ ‖A.γ t‖) := by
  obtain ⟨hc, -, hc1, hs1⟩ := right_endpoints_mem u
  exact contactSet_dichotomy A.cg u.calibrated.compact.isClosed
    hc hc1 hs1

/-- Combined wing dichotomy: either some wing has an interior
failure contact of leg `< 1`, or every contact on both wings
has leg `≥ 1`.  Interior contacts are exactly the `NoExtra`
failure contacts; if `NoExtra` holds the second branch holds
vacuously at interior points. -/
theorem wingContact_dichotomy (u : UnitPair A k b s d T) :
    ((∃ t₀ ∈ Ioo b A.r, t₀ ∈ ContactSet A.γ Complex.I b A.r ∧
        ‖A.γ t₀‖ < 1) ∨
      (∃ t₀ ∈ Ioo A.c s, t₀ ∈ ContactSet A.γ (-Complex.I) A.c s ∧
        ‖A.γ t₀‖ < 1)) ∨
    ((∀ t ∈ ContactSet A.γ Complex.I b A.r, 1 ≤ ‖A.γ t‖) ∧
      (∀ t ∈ ContactSet A.γ (-Complex.I) A.c s, 1 ≤ ‖A.γ t‖)) := by
  rcases leftContact_dichotomy u with ⟨t₀, ht₀, hc₀, hlt, -⟩ | hleft
  · exact Or.inl (Or.inl ⟨t₀, ht₀, hc₀, hlt⟩)
  rcases rightContact_dichotomy u with ⟨t₀, ht₀, hc₀, hlt, -⟩ | hright
  · exact Or.inl (Or.inr ⟨t₀, ht₀, hc₀, hlt⟩)
  · exact Or.inr ⟨hleft, hright⟩

/-- A left contact has a unique partner parameter in the open
period: the parameter `u ∈ (d, d+1)` with `γ u = i * γ t`.
Existence is periodicity; the partner is not `d` since
`γ t ≠ 0` on the open period; uniqueness is injectivity on
one period. -/
theorem exists_unique_partner_left (u : UnitPair A k b s d T)
    {t : ℝ} (ht : t ∈ Ioo b A.r)
    (hcontact : Complex.I * A.γ t ∈ range A.γ) :
    ∃! v ∈ Ioo d (d + 1), A.γ v = Complex.I * A.γ t := by
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  have hdt : d < t := by linarith [ht.1]
  have htd : t < d + 1 := by linarith [ht.2, A.data.rc, u.cs, hsd]
  have hγt : A.γ t ≠ 0 := by
    intro h
    rw [← u.origin] at h
    exact A.inj d t hdt (by linarith [ht.2, A.data.rc, u.cs, hsd]) h.symm
  obtain ⟨v₀, hv₀⟩ := hcontact
  -- shift v₀ into [d, d+1)
  set v := v₀ - ⌊v₀ - d⌋ with hv
  have hγv : A.γ v = Complex.I * A.γ t := by
    rw [hv, u.calibrated.int_period]
    exact hv₀
  have hvge : d ≤ v := by
    have h := Int.fract_nonneg (v₀ - d)
    rw [Int.fract] at h
    simp only [hv]
    linarith
  have hvlt : v < d + 1 := by
    have h := Int.fract_lt_one (v₀ - d)
    rw [Int.fract] at h
    simp only [hv]
    linarith
  have hvne : v ≠ d := by
    intro h
    rw [h, u.origin] at hγv
    exact hγt (by
      have := congrArg (fun z : ℂ => -Complex.I * z) hγv.symm
      simpa using this)
  refine ⟨v, ⟨⟨lt_of_le_of_ne hvge (Ne.symm hvne), hvlt⟩, hγv⟩, ?_⟩
  rintro v' ⟨⟨hv'1, hv'2⟩, hv'⟩
  rcases lt_trichotomy v' v with hlt | heq | hgt
  · exact absurd (by rw [hv', hγv] : A.γ v' = A.γ v)
      (A.inj v' v hlt (by linarith))
  · exact heq
  · exact absurd (by rw [hγv, hv'] : A.γ v = A.γ v')
      (A.inj v v' hgt (by linarith))

/-- Order at a left contact: the partner parameter is never
`t` itself, so the order is correct (`t < v`) or reversed
(`v < t`, hence `v < A.r < A.c`: the partner is not in the
right testing arc).  Extremality does not decide which. -/
theorem partner_order_left (u : UnitPair A k b s d T)
    {t v : ℝ} (ht : t ∈ Ioo b A.r) (_hv : v ∈ Ioo d (d + 1))
    (hcontact : A.γ v = Complex.I * A.γ t) :
    t < v ∨ (v < t ∧ v < A.c) := by
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  have hdt : d < t := by linarith [ht.1]
  have hγt : A.γ t ≠ 0 := by
    intro h
    rw [← u.origin] at h
    exact A.inj d t hdt (by linarith [ht.2, A.data.rc, u.cs, hsd]) h.symm
  have hne : v ≠ t := by
    intro h
    rw [h] at hcontact
    apply hγt
    have h2 : (1 - Complex.I) * A.γ t = 0 := by
      linear_combination hcontact
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exfalso
      have hre := congrArg Complex.re h3
      simp at hre
    · exact h3
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr ⟨h, by linarith [ht.2, A.data.rc]⟩
  · exact Or.inl h

/-- Prediction at a left contact is `P * γ t` with
`P = 1 + i`: prediction height at the contact is exactly the
prediction-leg height of the label-branch pass. -/
theorem prediction_eq_P_mul (u : UnitPair A k b s d T)
    {t v : ℝ} (hcontact : A.γ v = Complex.I * A.γ t) :
    A.γ t + A.γ v - A.γ d = P * A.γ t := by
  rw [hcontact, u.origin, sub_zero]
  show A.γ t + Complex.I * A.γ t = (1 + Complex.I) * A.γ t
  ring

/-- Height trichotomy at an interior left contact, packaged
with the partner parameter.  Positive height gives a parent
triple exactly when the order is correct; zero height is a
square; negative height gives flanking prediction contacts
on both sides, with no scale comparison to the contact scale
-- prediction contacts are not quarter-turn contacts, so
minimality over the contact set does not constrain them. -/
theorem leftContact_height_trichotomy (u : UnitPair A k b s d T)
    {t v : ℝ} (ht : t ∈ Ioo b A.r) (hv : v ∈ Ioo d (d + 1))
    (hcontact : A.γ v = Complex.I * A.γ t) :
    (0 < k.ρ (P * A.γ t) ∧ (t < v → ParentTriple k (t, v, d))) ∨
    (k.ρ (P * A.γ t) = 0 ∧
      Exchange.HasCenteredSquare (range A.γ)) ∨
    (k.ρ (P * A.γ t) < 0 ∧
      (∃ y ∈ Ioo b t, P * A.γ y ∈ range A.γ) ∧
      ∃ y ∈ Ioo t A.r, P * A.γ y ∈ range A.γ) := by
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  have hdt : d < t := by linarith [ht.1]
  have hγt : A.γ t ≠ 0 := by
    intro h
    rw [← u.origin] at h
    exact A.inj d t hdt (by linarith [ht.2, A.data.rc, u.cs, hsd]) h.symm
  rcases lt_trichotomy (k.ρ (P * A.γ t)) 0 with hneg | hzero | hpos
  · obtain ⟨h1, h2⟩ := prediction_contact_left u ht hneg
    exact Or.inr (Or.inr ⟨hneg, h1, h2⟩)
  · refine Or.inr (Or.inl ⟨hzero, ?_⟩)
    refine square_of_contact_prediction_mem (γ := A.γ) (t := t)
      (v := v) u.origin hcontact.symm hγt ?_
    rw [prediction_eq_P_mul u hcontact]
    exact (k.boundary _).mp hzero
  · refine Or.inl ⟨hpos, fun htv => ?_⟩
    apply parentTriple_of_noExtra_failure_left u hcontact.symm
      ⟨hdt, htv, hv.2⟩
    rw [prediction_eq_P_mul u hcontact]
    exact hpos

/-- Sharpness on the unit circle: every parameter is a left
contact.  The contact set is the whole interval, so the
minimal scale is `1`, attained everywhere, and no bound
`σ ≤ 1 - δ` or `σ ≤ 1/√2` holds for extremal contacts from
contact data alone. -/
theorem contactSet_unitCircle (p q : ℝ) :
    ContactSet C4Realization.γc Complex.I p q = Icc p q := by
  ext t
  constructor
  · exact fun ht => ht.1
  · intro ht
    refine ⟨ht, ?_⟩
    rw [C4Realization.mem_range_γc_iff]
    simp [C4Realization.norm_γc]

theorem scale_unitCircle (t : ℝ) : ‖C4Realization.γc t‖ = 1 :=
  C4Realization.norm_γc t

/-- No uniform scale gap at extremal contacts: for every
`δ > 0` there is a contact (indeed every contact on the unit
circle) of scale `> 1 - δ`. -/
theorem no_uniform_scale_gap {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∀ t ∈ ContactSet C4Realization.γc Complex.I 0 1,
      ‖C4Realization.γc t‖ ≤ 1 - δ := by
  intro h
  have h0 : (0 : ℝ) ∈ ContactSet C4Realization.γc Complex.I 0 1 := by
    rw [contactSet_unitCircle]
    exact ⟨le_refl 0, by norm_num⟩
  have := h 0 h0
  rw [scale_unitCircle] at this
  linarith

/-- Prediction height at every unit-circle contact is
`1 - √2 < 0`: positive height at the extremal point is
false from contact data alone.  (No `UnitPair` exists on
the circle; this kills the mechanism, not a package
statement.) -/
theorem height_unitCircle (t : ℝ) :
    C4Realization.unitCircleSectors.ρ (P * C4Realization.γc t)
      = 1 - Real.sqrt 2 := by
  show 1 - ‖P * C4Realization.γc t‖ = 1 - Real.sqrt 2
  rw [norm_mul, C4Realization.norm_γc, mul_one]
  congr 1
  show ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2
  rw [Complex.norm_def]
  simp [Complex.normSq]
  norm_num

theorem height_unitCircle_neg (t : ℝ) :
    C4Realization.unitCircleSectors.ρ (P * C4Realization.γc t) < 0 := by
  rw [height_unitCircle]
  have h : (1:ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
    norm_num
  linarith

/-- Global extremal dichotomy across both wings: comparing the
two wing minima, either some wing has an interior contact of
leg `< 1` that is leg-minimal among contacts on *both* wings,
or every contact on both wings has leg `≥ 1`.  The second
branch includes the `NoExtra` case, so extremality cannot
contradict it; the first branch is the leg-descent scale
hypothesis plus a minimality decoration.  Minimality across
both wings is the only cross-wing content: a right contact is
the same quarter pair as a left contact at its partner, with
the same leg. -/
theorem extremal_contact_dichotomy (u : UnitPair A k b s d T) :
    (∃ t₀ ∈ Ioo b A.r, t₀ ∈ ContactSet A.γ Complex.I b A.r ∧
      ‖A.γ t₀‖ < 1 ∧
      (∀ t ∈ ContactSet A.γ Complex.I b A.r, ‖A.γ t₀‖ ≤ ‖A.γ t‖) ∧
      ∀ t ∈ ContactSet A.γ (-Complex.I) A.c s, ‖A.γ t₀‖ ≤ ‖A.γ t‖) ∨
    (∃ t₀ ∈ Ioo A.c s, t₀ ∈ ContactSet A.γ (-Complex.I) A.c s ∧
      ‖A.γ t₀‖ < 1 ∧
      (∀ t ∈ ContactSet A.γ Complex.I b A.r, ‖A.γ t₀‖ ≤ ‖A.γ t‖) ∧
      ∀ t ∈ ContactSet A.γ (-Complex.I) A.c s, ‖A.γ t₀‖ ≤ ‖A.γ t‖) ∨
    ((∀ t ∈ ContactSet A.γ Complex.I b A.r, 1 ≤ ‖A.γ t‖) ∧
      ∀ t ∈ ContactSet A.γ (-Complex.I) A.c s, 1 ≤ ‖A.γ t‖) := by
  rcases leftContact_dichotomy u with
    ⟨tl, htl, hcl, hltl, hminl⟩ | hleft
  · rcases rightContact_dichotomy u with
      ⟨tr, htr, hcr, hltr, hminr⟩ | hright
    · rcases le_total ‖A.γ tl‖ ‖A.γ tr‖ with hle | hle
      · exact Or.inl ⟨tl, htl, hcl, hltl, hminl,
          fun t ht => le_trans hle (hminr t ht)⟩
      · exact Or.inr (Or.inl ⟨tr, htr, hcr, hltr,
          fun t ht => le_trans hle (hminl t ht), hminr⟩)
    · exact Or.inl ⟨tl, htl, hcl, hltl, hminl,
        fun t ht => le_trans hltl.le (hright t ht)⟩
  · rcases rightContact_dichotomy u with
      ⟨tr, htr, hcr, hltr, hminr⟩ | hright
    · exact Or.inr (Or.inl ⟨tr, htr, hcr, hltr,
        fun t ht => le_trans hltr.le (hleft t ht), hminr⟩)
    · exact Or.inr (Or.inr ⟨hleft, hright⟩)

/-- The `σ ≥ 1` branch includes `NoExtra`: under `NoExtra` the
only contacts are the endpoints, of scale `1`.  Extremality
therefore cannot contradict the live `NoExtra` hypothesis. -/
theorem noExtra_imp_all_contacts_ge_one (u : UnitPair A k b s d T)
    (n : NoExtra A b s) :
    (∀ t ∈ ContactSet A.γ Complex.I b A.r, 1 ≤ ‖A.γ t‖) ∧
    ∀ t ∈ ContactSet A.γ (-Complex.I) A.c s, 1 ≤ ‖A.γ t‖ := by
  obtain ⟨hb, hr, hb1, hr1⟩ := left_endpoints_mem u
  obtain ⟨hc, hs, hc1, hs1⟩ := right_endpoints_mem u
  constructor
  · intro t ht
    rcases ht.1.1.eq_or_lt with rfl | h1
    · rw [hb1]
    rcases ht.1.2.eq_or_lt with h2 | h2
    · rw [h2, hr1]
    · exact absurd ht.2 (n.1 t ⟨h1, h2⟩)
  · intro t ht
    rcases ht.1.1.eq_or_lt with rfl | h1
    · rw [hc1]
    rcases ht.1.2.eq_or_lt with h2 | h2
    · rw [h2, hs1]
    · exact absurd ht.2 (n.2 t ⟨h1, h2⟩)

/-- At a small-leg left contact the partner parameter avoids
all four wall marks: each would force leg `1`.  Also the leg
is positive.  This is all minimality plus normalization gives
about the partner's location; the partner can still lie in a
non-wing arc, invisible to contact minimality, so order is
not forced. -/
theorem partner_avoids_marks_left (u : UnitPair A k b s d T)
    {t v : ℝ} (ht : t ∈ Ioo b A.r) (hσ : ‖A.γ t‖ < 1)
    (hcontact : A.γ v = Complex.I * A.γ t) :
    0 < ‖A.γ t‖ ∧ v ≠ b ∧ v ≠ A.r ∧ v ≠ A.c ∧ v ≠ s := by
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  have hdt : d < t := by linarith [ht.1]
  have hγt : A.γ t ≠ 0 := by
    intro h
    rw [← u.origin] at h
    exact A.inj d t hdt (by linarith [ht.2, A.data.rc, u.cs, hsd]) h.symm
  have hnorm : ‖A.γ v‖ = ‖A.γ t‖ := by
    rw [hcontact]; simp
  refine ⟨norm_pos_iff.mpr hγt, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_⟩
  · rw [h, u.one] at hnorm; simp at hnorm; linarith
  · rw [h, A.data.atR, A.unit] at hnorm; linarith
  · rw [h, A.data.atC] at hnorm; simp at hnorm; linarith
  · rw [h, u.last_mark] at hnorm; simp [A.unit] at hnorm; linarith

/-- Under square exclusion, prediction height at a left
contact is nonzero: zero height is a square.  Its sign is
not forced -- on the unit circle it is negative at every
contact (`height_unitCircle_neg`). -/
theorem height_ne_zero_of_no_square (u : UnitPair A k b s d T)
    (hns : ¬ Exchange.HasCenteredSquare (range A.γ))
    {t v : ℝ} (ht : t ∈ Ioo b A.r) (hv : v ∈ Ioo d (d + 1))
    (hcontact : A.γ v = Complex.I * A.γ t) :
    k.ρ (P * A.γ t) ≠ 0 := by
  intro hzero
  rcases leftContact_height_trichotomy u ht hv hcontact with
    ⟨hpos, -⟩ | ⟨-, hsq⟩ | ⟨hneg, -, -⟩
  · rw [hzero] at hpos; exact lt_irrefl 0 hpos
  · exact hns hsq
  · rw [hzero] at hneg; exact lt_irrefl 0 hneg

end SquarePeg.ExtremalContact
end
