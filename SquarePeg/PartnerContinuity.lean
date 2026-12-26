import SquarePeg.ExtremalContact

/-!
# Partner continuity and endpoint-component order

Twenty-second pass (December 24).  The thirteenth pass
(`ExtremalContact`) left order at an interior minimal-scale
contact undecided: extremality does not see a partner in a
non-wing arc.  It noted two subcases that would force order:
partner in the right testing arc, and the endpoint-component
subcase via partner continuity, not then formalized.  This
pass formalizes the second.

Pass criteria, stated in advance.  Close: the partner map is
continuous on the contact set, order is forced correct at a
minimizer selectable on an endpoint component, yielding a
parent triple / descent under stated conditions.  Kill:
continuity holds but the global minimizer can sit on a
reversed-order non-endpoint component while both endpoint
components have leg `≥ 1`, so selection fails.  Conditional:
the exact extra hypothesis is named.

Verdict: conditional, with the selection hope killed as a
formalism.  Continuity and endpoint order are proved for the
genuine package; selection of the global minimizer onto an
endpoint component is false already for abstract contact
data `(C, P, ℓ)` satisfying every elementary constraint
(compactness, endpoint partners, injectivity, `P t ≠ t`,
unit endpoint legs).

1. **Partner map on the closed contact set.**  Every
   `t ∈ ContactSet γ i b r`, endpoints included, has a unique
   partner `leftPartner u t ∈ (d, d+1)` with
   `γ (leftPartner u t) = i * γ t`
   (`exists_unique_partner_left_closed`, `gamma_leftPartner`).
   At the endpoints the partner is the opposite wall mark:
   `leftPartner` at `b` is `A.c`, at `r` is `s`
   (`leftPartner_b`, `leftPartner_r`).  The partner map is
   injective (`leftPartner_injective`) and never fixes a
   contact (`leftPartner_ne`).

2. **Continuity.**  `leftPartner u` is continuous on the
   contact set (`continuous_leftPartner`).  The graph, cut
   out of the compact product `C × [d, d+1]` by the closed
   condition `γ v = i * γ t`, is compact; projection to `C`
   is a continuous bijection from a compact space to a
   Hausdorff space, hence a homeomorphism, and the partner
   map is the second projection composed with its inverse.
   The partner cannot escape to `d` or `d+1`: there
   `γ = 0`, while `i * γ t ≠ 0` on the wing.  This is where
   the argument uses genuine injectivity of `γ` on a period;
   an abstract partner map need not be continuous, but a
   genuine one always is.

3. **Order sign is constant on components.**  The function
   `t ↦ leftPartner u t - t` is continuous and nowhere zero
   on `C`, so its sign is constant on each connected
   component (`order_sign_constant_on_component`).  Both
   endpoint components have correct order: at `b` the
   partner is `A.c > r ≥ t`, at `r` it is `s > r ≥ t`
   (`order_pos_of_mem_endpoint_component_b`,
   `order_pos_of_mem_endpoint_component_r`).  A reversed
   component, if one exists, contains neither endpoint and
   its partners all lie in `(d, r)`, invisible to the right
   testing arc -- exactly the thirteenth pass's obstruction,
   now localized to non-endpoint components.

4. **Endpoint-component minimizer dichotomy.**
   Either some endpoint component contains an interior
   contact of leg `< 1` with correct order -- and then the
   height trichotomy applies: positive height gives a parent
   triple of leg `< 1`, zero height a square, negative
   height flanking prediction contacts -- or leg `≥ 1` on
   both endpoint components
   (`endpoint_component_dichotomy`).  In particular a global
   minimizer that happens to lie on an endpoint component
   has correct order
   (`order_pos_of_minimizer_mem_endpoint_component`).

5. **Selection is killed as a formalism.**  The second
   branch of the dichotomy is compatible with a global
   minimizer of leg `< 1` in reversed order: a three-point
   abstract contact set with continuous (indeed polynomial)
   partner and leg functions, endpoint partners and unit
   endpoint legs as in the package, injective partner,
   `P t ≠ t`, leg `≥ 1` on both endpoint components, and
   unique global minimizer interior, reversed, leg `1/2`
   (`abstract_selection_counterexample`).  So no argument
   from the topology of `(C, P, ℓ)` alone selects the
   minimizer onto an endpoint component.  A paper-level
   polygonal Jordan curve realizes the same configuration
   genuinely -- contact set exactly three points, reversed
   minimizer of leg `1/2`, interior wall predictions,
   negative height at the minimizer, no interior contact on
   the right wing -- with only the preconnected parent
   family `T` and chart/sector bundle unverified; see the
   research note.  Any selection proof in the full package
   must therefore use `T`/sector data or global square
   exclusion essentially, beyond height nonvanishing.

6. **Height is positive on endpoint components.**  Under
   square exclusion, prediction height is continuous and
   nowhere zero on `C` and positive at both endpoints
   (`ρ P`, `ρ (P*R)` interior), so sign constancy gives
   positive height on both endpoint components
   (`height_pos_of_mem_endpoint_component`).  Hence the
   strengthened dichotomy: leg `< 1` on an endpoint
   component gives a parent triple outright, or leg `≥ 1`
   on both endpoint components
   (`endpoint_component_parent_or_leg_ge_one`).  Order and
   height are both controlled exactly where selection
   cannot be forced to land.

What remains is exactly: exclusion of a reversed-order
minimizer component using `T`/sector data or global square
exclusion essentially, or a construction of `T` for the
polygonal example.  C4/ROOT remain open.
-/

noncomputable section
namespace SquarePeg.PartnerContinuity
open Set Real SidePasting Transport Mirror Nested KiteParent
  FailureDescent LabelBranches Encounter ExtremalContact
open scoped unitInterval

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s d : ℝ}

/-- The curve does not vanish on the left wing: the only
zero in the open period is the pivot `d`, and
`[b, r] ⊂ (d, d+1)`. -/
theorem gamma_ne_zero_of_mem_left (u : UnitPair A k b s d T)
    {t : ℝ} (ht : t ∈ Icc b A.r) : A.γ t ≠ 0 := by
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  intro h
  exact A.inj d t (by linarith [ht.1]) (by linarith [ht.2, u.cs])
    (by rw [u.origin, h])

/-- Every left contact, endpoints included, has a unique
partner parameter in the open period.  This extends
`ExtremalContact.exists_unique_partner_left` from the open
wing to the closed contact set; at the endpoints the partner
is the opposite wall mark. -/
theorem exists_unique_partner_left_closed (u : UnitPair A k b s d T)
    {t : ℝ} (ht : t ∈ Icc b A.r)
    (hcontact : Complex.I * A.γ t ∈ range A.γ) :
    ∃! v ∈ Ioo d (d + 1), A.γ v = Complex.I * A.γ t := by
  have hγt : A.γ t ≠ 0 := gamma_ne_zero_of_mem_left u ht
  obtain ⟨v₀, hv₀⟩ := hcontact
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

/-- The partner map on the closed left contact set: the
unique parameter in the open period whose curve value is
the quarter-turn of the contact value. -/
def leftPartner (u : UnitPair A k b s d T)
    (t : ContactSet A.γ Complex.I b A.r) : ℝ :=
  Classical.choose
    (exists_unique_partner_left_closed u t.2.1 t.2.2)

theorem leftPartner_mem (u : UnitPair A k b s d T)
    (t : ContactSet A.γ Complex.I b A.r) :
    leftPartner u t ∈ Ioo d (d + 1) :=
  (Classical.choose_spec
    (exists_unique_partner_left_closed u t.2.1 t.2.2)).1.1

theorem gamma_leftPartner (u : UnitPair A k b s d T)
    (t : ContactSet A.γ Complex.I b A.r) :
    A.γ (leftPartner u t) = Complex.I * A.γ t :=
  (Classical.choose_spec
    (exists_unique_partner_left_closed u t.2.1 t.2.2)).1.2

/-- Uniqueness characterizes the partner: any parameter in
the open period with the quarter-turn value is the partner. -/
theorem leftPartner_eq_of (u : UnitPair A k b s d T)
    (t : ContactSet A.γ Complex.I b A.r) {v : ℝ}
    (hv : v ∈ Ioo d (d + 1)) (h : A.γ v = Complex.I * A.γ t) :
    leftPartner u t = v :=
  ((Classical.choose_spec
    (exists_unique_partner_left_closed u t.2.1 t.2.2)).2
      v ⟨hv, h⟩).symm

/-- The partner of the left endpoint `b` is the wall mark
`A.c`: `γ A.c = i = i * γ b`. -/
theorem leftPartner_b (u : UnitPair A k b s d T)
    (hb : b ∈ ContactSet A.γ Complex.I b A.r) :
    leftPartner u ⟨b, hb⟩ = A.c := by
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  apply leftPartner_eq_of u ⟨b, hb⟩
    (v := A.c) ⟨by linarith [u.br], by linarith [u.cs]⟩
  rw [A.data.atC, u.one, mul_one]

/-- The partner of the right endpoint `r` is the wall mark
`s`: `γ s = i * R = i * γ r`. -/
theorem leftPartner_r (u : UnitPair A k b s d T)
    (hr : A.r ∈ ContactSet A.γ Complex.I b A.r) :
    leftPartner u ⟨A.r, hr⟩ = s := by
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  apply leftPartner_eq_of u ⟨A.r, hr⟩
    (v := s) ⟨by linarith [u.br, u.cs], hsd⟩
  rw [u.last_mark, A.data.atR]

/-- The partner map is injective: equal partners give equal
quarter-turn values, hence equal curve values on one period,
hence equal parameters. -/
theorem leftPartner_injective (u : UnitPair A k b s d T) :
    Function.Injective (leftPartner u) := by
  intro t t' h
  have hγ : A.γ t.1 = A.γ t'.1 := by
    have h1 := gamma_leftPartner u t
    have h2 := gamma_leftPartner u t'
    rw [h] at h1
    rw [h1] at h2
    have := congrArg (fun z : ℂ => -Complex.I * z) h2
    simpa using this
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  apply Subtype.ext
  rcases lt_trichotomy t.1 t'.1 with hlt | heq | hgt
  · exact absurd hγ (A.inj t.1 t'.1 hlt
      (by linarith [t.2.1.1, t'.2.1.2, u.cs]))
  · exact heq
  · exact absurd hγ.symm (A.inj t'.1 t.1 hgt
      (by linarith [t'.2.1.1, t.2.1.2, u.cs]))

/-- The partner never equals the contact parameter:
`γ t = i * γ t` forces `γ t = 0`, impossible on the wing.
Order at every contact is strict, correct or reversed. -/
theorem leftPartner_ne (u : UnitPair A k b s d T)
    (t : ContactSet A.γ Complex.I b A.r) :
    leftPartner u t ≠ t.1 := by
  intro h
  have hγt : A.γ t.1 ≠ 0 := gamma_ne_zero_of_mem_left u t.2.1
  apply hγt
  have h2 : (1 - Complex.I) * A.γ t.1 = 0 := by
    have h1 := gamma_leftPartner u t
    rw [h] at h1
    linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exfalso
    have hre := congrArg Complex.re h3
    simp at hre
  · exact h3

/-- Partner continuity.  The graph of the partner map,
viewed into the compact interval `[d, d+1]`, is cut out by
the closed condition `γ v = i * γ t` -- a graph point with
`v = d` or `v = d+1` would give `i * γ t = 0`, impossible
on the wing, so graph points are exactly partner pairs by
uniqueness.  Projection from the compact graph to the
contact set is a continuous bijection to a Hausdorff space,
hence a homeomorphism, and the partner map is the second
projection composed with its inverse. -/
theorem continuous_leftPartner (u : UnitPair A k b s d T) :
    Continuous (leftPartner u) := by
  classical
  set C := ContactSet A.γ Complex.I b A.r with hC
  haveI : CompactSpace C :=
    isCompact_iff_compactSpace.mp
      (isCompact_contactSet A.cg u.calibrated.compact.isClosed)
  -- Partner map into the compact period interval.
  set P' : C → Icc d (d + 1) := fun t =>
    ⟨leftPartner u t, (leftPartner_mem u t).1.le,
      (leftPartner_mem u t).2.le⟩ with hP'
  -- The closed graph condition.
  set G : Set (C × Icc d (d + 1)) :=
    {p | A.γ p.2.1 = Complex.I * A.γ p.1.1} with hG
  have hGclosed : IsClosed G :=
    isClosed_eq
      (A.cg.comp (continuous_subtype_val.comp continuous_snd))
      (continuous_const.mul
        (A.cg.comp (continuous_subtype_val.comp continuous_fst)))
  haveI : CompactSpace G :=
    isCompact_iff_compactSpace.mp hGclosed.isCompact
  -- Graph points are exactly partner pairs.
  have hgraph : ∀ p : G, p.1.2 = P' p.1.1 := by
    rintro ⟨⟨t, v⟩, hv⟩
    apply Subtype.ext
    apply (leftPartner_eq_of u t (v := v.1) ?_ hv).symm
    have hγt : A.γ t.1 ≠ 0 := gamma_ne_zero_of_mem_left u t.2.1
    constructor
    · rcases v.2.1.eq_or_lt with h | h
      · exfalso
        apply hγt
        have h1 : A.γ v.1 = 0 := by rw [← h, u.origin]
        rw [hv] at h1
        have := congrArg (fun z : ℂ => -Complex.I * z) h1
        simpa using this
      · exact h
    · rcases v.2.2.eq_or_lt with h | h
      · exfalso
        apply hγt
        have h1 : A.γ v.1 = 0 := by
          rw [h, u.calibrated.periodic d, u.origin]
        rw [hv] at h1
        have := congrArg (fun z : ℂ => -Complex.I * z) h1
        simpa using this
      · exact h
  -- Projection from the graph to the contact set.
  set proj : G → C := fun p => p.1.1 with hproj
  have hprojcont : Continuous proj :=
    continuous_fst.comp continuous_subtype_val
  have hprojbij : Function.Bijective proj := by
    constructor
    · intro p q hpq
      apply Subtype.ext
      have hpq' : (p.1).1 = (q.1).1 := hpq
      apply Prod.ext hpq'
      rw [hgraph p, hgraph q, hpq']
    · intro t
      exact ⟨⟨(t, P' t), gamma_leftPartner u t⟩, rfl⟩
  have hprojhomeo : IsHomeomorph proj :=
    isHomeomorph_iff_continuous_bijective.mpr ⟨hprojcont, hprojbij⟩
  obtain ⟨h, hh⟩ := isHomeomorph_iff_exists_homeomorph.mp hprojhomeo
  -- The partner map is second projection after inverse.
  have hP'eq : P' = fun t => (h.symm t).1.2 := by
    funext t
    have h1 : proj (h.symm t) = t := by
      rw [← hh]
      exact h.apply_symm_apply t
    have h2 := hgraph (h.symm t)
    rw [show (h.symm t).1.1 = t from h1] at h2
    exact h2.symm
  have hcont : Continuous P' := by
    rw [hP'eq]
    exact continuous_snd.comp
      (continuous_subtype_val.comp h.symm.continuous)
  exact continuous_subtype_val.comp hcont

/-- Order sign is constant on each connected component of
the contact set: `leftPartner u t - t` is continuous and
nowhere zero. -/
theorem order_sign_constant_on_component
    (u : UnitPair A k b s d T)
    (x : ContactSet A.γ Complex.I b A.r) :
    (∀ t ∈ connectedComponent x, t.1 < leftPartner u t) ∨
    ∀ t ∈ connectedComponent x, leftPartner u t < t.1 := by
  set g : ContactSet A.γ Complex.I b A.r → ℝ :=
    fun t => leftPartner u t - t.1 with hg
  have hgcont : Continuous g :=
    (continuous_leftPartner u).sub continuous_subtype_val
  have hgne : ∀ t, g t ≠ 0 := by
    intro t h
    exact leftPartner_ne u t (by
      have : leftPartner u t = t.1 := by
        have h' : leftPartner u t - t.1 = 0 := h
        linarith
      exact this)
  rcases lt_or_gt_of_ne (hgne x) with hx | hx
  · refine Or.inr (fun t ht => ?_)
    by_contra hcon
    push_neg at hcon
    have hgt : 0 < g t := by
      have hne := hgne t
      simp only [hg] at hcon ⊢
      rcases hcon.eq_or_lt with h | h
      · exfalso
        exact leftPartner_ne u t (by linarith [h])
      · linarith
    obtain ⟨t', ht', ht'0⟩ :=
      isPreconnected_connectedComponent.intermediate_value
        (mem_connectedComponent) ht hgcont.continuousOn
        (show (0:ℝ) ∈ Icc (g x) (g t) from ⟨hx.le, hgt.le⟩)
    exact hgne t' ht'0
  · refine Or.inl (fun t ht => ?_)
    by_contra hcon
    push_neg at hcon
    have hlt : g t < 0 := by
      simp only [hg] at hcon ⊢
      rcases hcon.eq_or_lt with h | h
      · exfalso
        exact leftPartner_ne u t (by linarith [h])
      · linarith
    obtain ⟨t', ht', ht'0⟩ :=
      isPreconnected_connectedComponent.intermediate_value
        ht (mem_connectedComponent) hgcont.continuousOn
        (show (0:ℝ) ∈ Icc (g t) (g x) from ⟨hlt.le, hx.le⟩)
    exact hgne t' ht'0

/-- Correct order on the endpoint component of `b`: the
partner at `b` is `A.c > b`, and sign is constant on the
component. -/
theorem order_pos_of_mem_endpoint_component_b
    (u : UnitPair A k b s d T)
    (hb : b ∈ ContactSet A.γ Complex.I b A.r)
    {t : ContactSet A.γ Complex.I b A.r}
    (ht : t ∈ connectedComponent (⟨b, hb⟩ :
      ContactSet A.γ Complex.I b A.r)) :
    t.1 < leftPartner u t := by
  rcases order_sign_constant_on_component u ⟨b, hb⟩ with h | h
  · exact h t ht
  · exfalso
    have h1 := h ⟨b, hb⟩ mem_connectedComponent
    rw [leftPartner_b u hb] at h1
    obtain ⟨hdb, hrc, hsd⟩ := u.axes
    simp only at h1
    linarith [u.br]

/-- Correct order on the endpoint component of `r`: the
partner at `r` is `s > r`, and sign is constant on the
component. -/
theorem order_pos_of_mem_endpoint_component_r
    (u : UnitPair A k b s d T)
    (hr : A.r ∈ ContactSet A.γ Complex.I b A.r)
    {t : ContactSet A.γ Complex.I b A.r}
    (ht : t ∈ connectedComponent (⟨A.r, hr⟩ :
      ContactSet A.γ Complex.I b A.r)) :
    t.1 < leftPartner u t := by
  rcases order_sign_constant_on_component u ⟨A.r, hr⟩ with h | h
  · exact h t ht
  · exfalso
    have h1 := h ⟨A.r, hr⟩ mem_connectedComponent
    rw [leftPartner_r u hr] at h1
    simp only at h1
    linarith [u.cs, A.data.rc]

/-- A reversed component contains neither endpoint and all
its partners lie in `(d, r)`: reversed order is invisible
to the right testing arc.  This localizes the thirteenth
pass's obstruction to non-endpoint components. -/
theorem partner_lt_of_reversed_component
    (u : UnitPair A k b s d T)
    (x : ContactSet A.γ Complex.I b A.r)
    (hx : leftPartner u x < x.1)
    {t : ContactSet A.γ Complex.I b A.r}
    (ht : t ∈ connectedComponent x) :
    leftPartner u t < A.r ∧ leftPartner u t ∈ Ioo d A.r := by
  rcases order_sign_constant_on_component u x with h | h
  · exfalso
    have h1 := h x mem_connectedComponent
    linarith
  · have h2 := h t ht
    exact ⟨by linarith [t.2.1.2],
      ⟨(leftPartner_mem u t).1, by linarith [t.2.1.2]⟩⟩

/-- Endpoint-component minimizer dichotomy.  Minimizing leg
on each endpoint component (closed in the compact contact
set, hence compact) gives either an interior contact of
leg `< 1` in correct order, to which the height trichotomy
applies, or leg `≥ 1` on both endpoint components.  The
second branch does not preclude a reversed global minimizer
of leg `< 1` on another component
(`abstract_selection_counterexample`). -/
theorem endpoint_component_dichotomy (u : UnitPair A k b s d T) :
    (∃ t v : ℝ, t ∈ Ioo b A.r ∧
        t ∈ ContactSet A.γ Complex.I b A.r ∧
        (t ∈ connectedComponentIn
            (ContactSet A.γ Complex.I b A.r) b ∨
          t ∈ connectedComponentIn
            (ContactSet A.γ Complex.I b A.r) A.r) ∧
        ‖A.γ t‖ < 1 ∧ t < v ∧ v ∈ Ioo d (d + 1) ∧
        A.γ v = Complex.I * A.γ t ∧
        ((0 < k.ρ (P * A.γ t) ∧ ParentTriple k (t, v, d)) ∨
          (k.ρ (P * A.γ t) = 0 ∧
            Exchange.HasCenteredSquare (range A.γ)) ∨
          (k.ρ (P * A.γ t) < 0 ∧
            (∃ y ∈ Ioo b t, P * A.γ y ∈ range A.γ) ∧
            ∃ y ∈ Ioo t A.r, P * A.γ y ∈ range A.γ))) ∨
    ((∀ t ∈ connectedComponentIn
        (ContactSet A.γ Complex.I b A.r) b, 1 ≤ ‖A.γ t‖) ∧
      ∀ t ∈ connectedComponentIn
        (ContactSet A.γ Complex.I b A.r) A.r, 1 ≤ ‖A.γ t‖) := by
  classical
  obtain ⟨hb, hr, hb1, hr1⟩ := left_endpoints_mem u
  haveI : CompactSpace (ContactSet A.γ Complex.I b A.r) :=
    isCompact_iff_compactSpace.mp
      (isCompact_contactSet A.cg u.calibrated.compact.isClosed)
  -- Minimize leg on each endpoint component.
  obtain ⟨t₁, ht₁, hmin₁⟩ :=
    isClosed_connectedComponent.isCompact.exists_isMinOn
      ⟨⟨b, hb⟩, mem_connectedComponent⟩
      ((continuous_norm.comp A.cg).comp
        continuous_subtype_val).continuousOn
  obtain ⟨t₂, ht₂, hmin₂⟩ :=
    isClosed_connectedComponent.isCompact.exists_isMinOn
      ⟨⟨A.r, hr⟩, mem_connectedComponent⟩
      ((continuous_norm.comp A.cg).comp
        continuous_subtype_val).continuousOn
  -- A leg-`< 1` endpoint-component minimizer finishes.
  have finish : ∀ t : ContactSet A.γ Complex.I b A.r,
      t.1 < leftPartner u t → ‖A.γ t.1‖ < 1 →
      (t.1 ∈ connectedComponentIn
          (ContactSet A.γ Complex.I b A.r) b ∨
        t.1 ∈ connectedComponentIn
          (ContactSet A.γ Complex.I b A.r) A.r) →
      ∃ t' v : ℝ, t' ∈ Ioo b A.r ∧
        t' ∈ ContactSet A.γ Complex.I b A.r ∧
        (t' ∈ connectedComponentIn
            (ContactSet A.γ Complex.I b A.r) b ∨
          t' ∈ connectedComponentIn
            (ContactSet A.γ Complex.I b A.r) A.r) ∧
        ‖A.γ t'‖ < 1 ∧ t' < v ∧ v ∈ Ioo d (d + 1) ∧
        A.γ v = Complex.I * A.γ t' ∧
        ((0 < k.ρ (P * A.γ t') ∧ ParentTriple k (t', v, d)) ∨
          (k.ρ (P * A.γ t') = 0 ∧
            Exchange.HasCenteredSquare (range A.γ)) ∨
          (k.ρ (P * A.γ t') < 0 ∧
            (∃ y ∈ Ioo b t', P * A.γ y ∈ range A.γ) ∧
            ∃ y ∈ Ioo t' A.r, P * A.γ y ∈ range A.γ)) := by
    intro t hord hleg htcomp
    have htIoo : t.1 ∈ Ioo b A.r := by
      constructor
      · rcases t.2.1.1.eq_or_lt with h | h
        · exfalso; rw [← h, hb1] at hleg; exact lt_irrefl 1 hleg
        · exact h
      · rcases t.2.1.2.eq_or_lt with h | h
        · exfalso; rw [h, hr1] at hleg; exact lt_irrefl 1 hleg
        · exact h
    refine ⟨t.1, leftPartner u t, htIoo, t.2, htcomp, hleg, hord,
      leftPartner_mem u t, gamma_leftPartner u t, ?_⟩
    rcases leftContact_height_trichotomy u htIoo
        (leftPartner_mem u t) (gamma_leftPartner u t) with
      ⟨hpos, hpar⟩ | ⟨hzero, hsq⟩ | ⟨hneg, hfl, hfr⟩
    · exact Or.inl ⟨hpos, hpar hord⟩
    · exact Or.inr (Or.inl ⟨hzero, hsq⟩)
    · exact Or.inr (Or.inr ⟨hneg, hfl, hfr⟩)
  rcases lt_or_ge ‖A.γ t₁.1‖ 1 with h1 | h1
  · exact Or.inl (finish t₁
      (order_pos_of_mem_endpoint_component_b u hb ht₁) h1
      (Or.inl (by
        rw [connectedComponentIn_eq_image hb]
        exact ⟨t₁, ht₁, rfl⟩)))
  rcases lt_or_ge ‖A.γ t₂.1‖ 1 with h2 | h2
  · exact Or.inl (finish t₂
      (order_pos_of_mem_endpoint_component_r u hr ht₂) h2
      (Or.inr (by
        rw [connectedComponentIn_eq_image hr]
        exact ⟨t₂, ht₂, rfl⟩)))
  · refine Or.inr ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [connectedComponentIn_eq_image hb] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      exact le_trans h1 (hmin₁ ht')
    · rw [connectedComponentIn_eq_image hr] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      exact le_trans h2 (hmin₂ ht')

/-- A global minimizer lying on an endpoint component has
correct order.  Selection onto an endpoint component is
the step that fails in general
(`abstract_selection_counterexample`). -/
theorem order_pos_of_minimizer_mem_endpoint_component
    (u : UnitPair A k b s d T)
    (hb : b ∈ ContactSet A.γ Complex.I b A.r)
    {t : ContactSet A.γ Complex.I b A.r}
    (ht : t ∈ connectedComponent (⟨b, hb⟩ :
      ContactSet A.γ Complex.I b A.r)) :
    t.1 < leftPartner u t :=
  order_pos_of_mem_endpoint_component_b u hb ht


/-- Generic sign constancy: a continuous nowhere-zero real
function on the contact set has constant sign on each
connected component.  Applied above to order, here to
prediction height. -/
theorem sign_constant_on_component
    {f : ContactSet A.γ Complex.I b A.r → ℝ}
    (hf : Continuous f) (hne : ∀ t, f t ≠ 0)
    (x : ContactSet A.γ Complex.I b A.r) :
    (∀ t ∈ connectedComponent x, 0 < f t) ∨
    ∀ t ∈ connectedComponent x, f t < 0 := by
  rcases lt_or_gt_of_ne (hne x) with hx | hx
  · refine Or.inr (fun t ht => ?_)
    by_contra hcon
    push_neg at hcon
    have hgt : 0 < f t := lt_of_le_of_ne hcon (Ne.symm (hne t))
    obtain ⟨t', ht', ht'0⟩ :=
      isPreconnected_connectedComponent.intermediate_value
        (mem_connectedComponent) ht hf.continuousOn
        (show (0:ℝ) ∈ Icc (f x) (f t) from ⟨hx.le, hgt.le⟩)
    exact hne t' ht'0
  · refine Or.inl (fun t ht => ?_)
    by_contra hcon
    push_neg at hcon
    have hlt : f t < 0 := lt_of_le_of_ne hcon (hne t)
    obtain ⟨t', ht', ht'0⟩ :=
      isPreconnected_connectedComponent.intermediate_value
        ht (mem_connectedComponent) hf.continuousOn
        (show (0:ℝ) ∈ Icc (f t) (f x) from ⟨hlt.le, hx.le⟩)
    exact hne t' ht'0

/-- Prediction height is positive on both endpoint
components under square exclusion: height is continuous,
nowhere zero on the contact set (zero at an interior
contact is a square, `height_ne_zero_of_no_square`), and
positive at the endpoints, where it is `ρ P` and `ρ (P*R)`,
the interior wall predictions (`UnitPair.interior`).  This
is the height control the thirteenth pass lacked -- but
only on endpoint components; a separate component can have
negative height throughout. -/
theorem height_pos_of_mem_endpoint_component
    (u : UnitPair A k b s d T)
    (hns : ¬ Exchange.HasCenteredSquare (range A.γ))
    (hb : b ∈ ContactSet A.γ Complex.I b A.r)
    (hr : A.r ∈ ContactSet A.γ Complex.I b A.r)
    {t : ContactSet A.γ Complex.I b A.r}
    (ht : t ∈ connectedComponent (⟨b, hb⟩ :
        ContactSet A.γ Complex.I b A.r) ∨
      t ∈ connectedComponent (⟨A.r, hr⟩ :
        ContactSet A.γ Complex.I b A.r)) :
    0 < k.ρ (P * A.γ t.1) := by
  obtain ⟨hb1, hr1⟩ := u.interior
  set f : ContactSet A.γ Complex.I b A.r → ℝ :=
    fun t => k.ρ (P * A.γ t.1) with hf
  have hfcont : Continuous f :=
    k.cr.comp (continuous_const.mul
      (A.cg.comp continuous_subtype_val))
  have hfb : 0 < f ⟨b, hb⟩ := by
    show 0 < k.ρ (P * A.γ b)
    rw [u.one, mul_one]
    exact hb1
  have hfr : 0 < f ⟨A.r, hr⟩ := by
    show 0 < k.ρ (P * A.γ A.r)
    rw [A.data.atR]
    exact hr1
  have hne : ∀ t : ContactSet A.γ Complex.I b A.r, f t ≠ 0 := by
    intro t
    show k.ρ (P * A.γ t.1) ≠ 0
    rcases t.2.1.1.eq_or_lt with h | h1
    · rw [← h, u.one, mul_one]
      exact ne_of_gt hb1
    rcases t.2.1.2.eq_or_lt with h | h2
    · rw [h, A.data.atR]
      exact ne_of_gt hr1
    · exact height_ne_zero_of_no_square u hns ⟨h1, h2⟩
        (leftPartner_mem u t) (gamma_leftPartner u t)
  rcases ht with ht | ht
  · rcases sign_constant_on_component hfcont hne ⟨b, hb⟩ with h | h
    · exact h t ht
    · exfalso
      have := h ⟨b, hb⟩ mem_connectedComponent
      linarith
  · rcases sign_constant_on_component hfcont hne ⟨A.r, hr⟩ with h | h
    · exact h t ht
    · exfalso
      have := h ⟨A.r, hr⟩ mem_connectedComponent
      linarith

/-- Strengthened endpoint dichotomy under square exclusion:
either an interior endpoint-component contact of leg `< 1`
gives a parent triple outright (correct order and positive
height both forced on the component), or leg `≥ 1` on both
endpoint components.  The negative-height branch of the
trichotomy cannot occur on an endpoint component.  What
selection would have supplied -- leg `< 1` on an endpoint
component -- is exactly what remains unforced. -/
theorem endpoint_component_parent_or_leg_ge_one
    (u : UnitPair A k b s d T)
    (hns : ¬ Exchange.HasCenteredSquare (range A.γ)) :
    (∃ t v : ℝ, t ∈ Ioo b A.r ∧ ‖A.γ t‖ < 1 ∧ t < v ∧
        ParentTriple k (t, v, d)) ∨
    ((∀ t ∈ connectedComponentIn
        (ContactSet A.γ Complex.I b A.r) b, 1 ≤ ‖A.γ t‖) ∧
      ∀ t ∈ connectedComponentIn
        (ContactSet A.γ Complex.I b A.r) A.r, 1 ≤ ‖A.γ t‖) := by
  obtain ⟨hb, hr, -, -⟩ := left_endpoints_mem u
  rcases endpoint_component_dichotomy u with
    ⟨t, v, htIoo, htC, htcomp, hleg, hord, hv, hγv, htri⟩ | hge
  · rcases htri with ⟨hpos, hpar⟩ | ⟨hzero, hsq⟩ | ⟨hneg, -, -⟩
    · exact Or.inl ⟨t, v, htIoo, hleg, hord, hpar⟩
    · exact absurd hsq hns
    · exfalso
      have hpos : 0 < k.ρ (P * A.γ t) := by
        rcases htcomp with htcomp | htcomp
        · rw [connectedComponentIn_eq_image hb] at htcomp
          obtain ⟨t', ht', ht'eq⟩ := htcomp
          have := height_pos_of_mem_endpoint_component u hns hb hr
            (Or.inl ht')
          rwa [ht'eq] at this
        · rw [connectedComponentIn_eq_image hr] at htcomp
          obtain ⟨t', ht', ht'eq⟩ := htcomp
          have := height_pos_of_mem_endpoint_component u hns hb hr
            (Or.inr ht')
          rwa [ht'eq] at this
      linarith
  · exact Or.inr hge

/-- Selection killed as a formalism: abstract contact data
satisfying every elementary constraint -- compact contact
set in the wing, continuous partner and leg, endpoint
partners at the opposite marks, unit endpoint legs,
injective partner, partner never equal to the parameter --
yet leg `≥ 1` on both endpoint components while the unique
global minimizer is interior, reversed, of leg `1/2`.  No
argument from the topology of `(C, P, ℓ)` alone selects
the minimizer onto an endpoint component.  Marks here are
`d = 0`, `b = 1/10`, `r = 2/10`, `c = 3/10`, `s = 4/10`;
partner and leg are explicit quadratics through the three
contact values.  Genuine realizability under the full
package is a separate question. -/
theorem abstract_selection_counterexample :
    ∃ (C : Set ℝ) (P ℓ : ℝ → ℝ),
      C ⊆ Icc (1 / 10) (2 / 10) ∧
      (1 / 10 : ℝ) ∈ C ∧ (2 / 10 : ℝ) ∈ C ∧
      ContinuousOn P C ∧ ContinuousOn ℓ C ∧
      P (1 / 10) = 3 / 10 ∧ P (2 / 10) = 4 / 10 ∧
      (∀ t ∈ C, P t ∈ Ioo 0 1 ∧ P t ≠ t) ∧
      InjOn P C ∧
      ℓ (1 / 10) = 1 ∧ ℓ (2 / 10) = 1 ∧
      (∀ t ∈ connectedComponentIn C (1 / 10), 1 ≤ ℓ t) ∧
      (∀ t ∈ connectedComponentIn C (2 / 10), 1 ≤ ℓ t) ∧
      ∃ t₀ ∈ C, t₀ ∈ Ioo (1 / 10) (2 / 10) ∧ P t₀ < t₀ ∧
        ℓ t₀ < 1 ∧ ∀ t ∈ C, ℓ t₀ ≤ ℓ t := by
  refine ⟨{1 / 10, 3 / 20, 2 / 10},
    fun t => 120 * (t - 3 / 20) ^ 2 + (t - 3 / 20) + 1 / 20,
    fun t => 200 * (t - 3 / 20) ^ 2 + 1 / 2,
    ?_, by simp, by simp, ?_, ?_, by norm_num, by norm_num,
    ?_, ?_, by norm_num, by norm_num, ?_, ?_,
    3 / 20, by simp, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num
  · exact ((continuous_const.mul
      ((continuous_id.sub continuous_const).pow 2)).add
      (continuous_id.sub continuous_const)).add
      continuous_const |>.continuousOn
  · exact ((continuous_const.mul
      ((continuous_id.sub continuous_const).pow 2)).add
      continuous_const).continuousOn
  · intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num
  · intro t ht t' ht' h
    simp only [mem_insert_iff, mem_singleton_iff] at ht ht'
    rcases ht with rfl | rfl | rfl <;>
      rcases ht' with rfl | rfl | rfl <;> norm_num at h ⊢
  · -- Endpoint component of `1/10` is a singleton by IVT.
    intro t ht
    have htC : t ∈ ({1 / 10, 3 / 20, 2 / 10} : Set ℝ) :=
      connectedComponentIn_subset _ _ ht
    simp only [mem_insert_iff, mem_singleton_iff] at htC
    rcases htC with rfl | rfl | rfl
    · norm_num
    · exfalso
      obtain ⟨x, hx, hxeq⟩ :=
        isPreconnected_connectedComponentIn.intermediate_value
        (mem_connectedComponentIn (by simp : (1/10:ℝ) ∈
          ({1 / 10, 3 / 20, 2 / 10} : Set ℝ))) ht
          continuousOn_id
          (show (1/8 : ℝ) ∈ Icc (1 / 10) (3 / 20) by norm_num)
      have hxC := connectedComponentIn_subset _ _ hx
      simp only [mem_insert_iff, mem_singleton_iff] at hxC
      simp only [id_eq] at hxeq
      rcases hxC with rfl | rfl | rfl <;> norm_num at hxeq
    · exfalso
      obtain ⟨x, hx, hxeq⟩ :=
        isPreconnected_connectedComponentIn.intermediate_value
        (mem_connectedComponentIn (by simp : (1/10:ℝ) ∈
          ({1 / 10, 3 / 20, 2 / 10} : Set ℝ))) ht
          continuousOn_id
          (show (1/8 : ℝ) ∈ Icc (1 / 10) (2 / 10) by norm_num)
      have hxC := connectedComponentIn_subset _ _ hx
      simp only [mem_insert_iff, mem_singleton_iff] at hxC
      simp only [id_eq] at hxeq
      rcases hxC with rfl | rfl | rfl <;> norm_num at hxeq
  · -- Endpoint component of `2/10` is a singleton by IVT.
    intro t ht
    have htC : t ∈ ({1 / 10, 3 / 20, 2 / 10} : Set ℝ) :=
      connectedComponentIn_subset _ _ ht
    simp only [mem_insert_iff, mem_singleton_iff] at htC
    rcases htC with rfl | rfl | rfl
    · exfalso
      obtain ⟨x, hx, hxeq⟩ :=
        isPreconnected_connectedComponentIn.intermediate_value
        ht (mem_connectedComponentIn (by simp : (2/10:ℝ) ∈
          ({1 / 10, 3 / 20, 2 / 10} : Set ℝ)))
          continuousOn_id
          (show (7/40 : ℝ) ∈ Icc (1 / 10) (2 / 10) by norm_num)
      have hxC := connectedComponentIn_subset _ _ hx
      simp only [mem_insert_iff, mem_singleton_iff] at hxC
      simp only [id_eq] at hxeq
      rcases hxC with rfl | rfl | rfl <;> norm_num at hxeq
    · exfalso
      obtain ⟨x, hx, hxeq⟩ :=
        isPreconnected_connectedComponentIn.intermediate_value
        ht (mem_connectedComponentIn (by simp : (2/10:ℝ) ∈
          ({1 / 10, 3 / 20, 2 / 10} : Set ℝ)))
          continuousOn_id
          (show (7/40 : ℝ) ∈ Icc (3 / 20) (2 / 10) by norm_num)
      have hxC := connectedComponentIn_subset _ _ hx
      simp only [mem_insert_iff, mem_singleton_iff] at hxC
      simp only [id_eq] at hxeq
      rcases hxC with rfl | rfl | rfl <;> norm_num at hxeq
    · norm_num
  · intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num

end SquarePeg.PartnerContinuity
end
