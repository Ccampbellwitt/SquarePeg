import SquarePeg.CollapseSquare
import SquarePeg.PartnerContinuity
import SquarePeg.CrossArcRealization

/-!
# Sign-crossing bridge at positive leg

Twenty-fourth pass (December 24).  Pass 21 isolated the
exact conditional that produces a square from height data:
a height sign change along an ordered equation family whose
leg never vanishes (`square_of_height_sign_change`), and
noted the complementarity obstruction -- the `Only` family
has a leg floor but no forced height infimum zero, the
maximal component has height infimum zero only at leg zero,
and negative height data (opposite wing signs) lives off
the equation locus, quarantined by `NoExtra`.  This pass
attacks the bridge directly: can Jordan geometry or the
package force a connected equation family at positive leg
containing both height signs?

Pass criteria, stated in advance.  Close: such a bridge is
produced from the package, giving a square by pass 21.
Kill: the quarantine is unavoidable -- the negative-height
region is separated from the wall component at positive leg,
or any bridge would violate `NoExtra` / the leg floor.
Conditional: an exact extra hypothesis named and shown
sufficient.

Verdict: conditional, with the quarantine proved as a
theorem and the bridge shown to be square-strength, in
fact strictly stronger than producing a square.  The
equation locus `equationLocus` (non-strict order, parent
equation, height unrestricted) splits into positive part
(exactly `parentLocus`), negative part, and height-zero
part (collapse or square-witness).  A preconnected subset
with leg never vanishing containing both signs contains a
square (`square_of_preconnected_both_signs`), generalizing
pass 21 from paths to preconnected families; with a leg
floor the square point itself has leg at least the floor
(`exists_square_point_of_preconnected_both_signs_leg_floor`).
Contrapositively, under square exclusion height sign is
constant on every such family
(`height_pos_of_preconnected_of_no_square`), and the
connected component of the nondegenerate equation locus at
the left wall parent is exactly the maximal parent
component (`equationComponent_eq_maximalComponent`):
enlarging the family from the parent locus to the equation
locus at positive leg adds nothing.  So a bridge from the
wall parent to a negative-height point at positive leg is
not a lemma on the way to a square; proving one from
`UnitPair + NoExtra` would itself prove the square for
package curves.  It is also strictly stronger than a
square: a square is one height-zero point, which need not
lie in the wall component, need not be a sign change, and
the negative region may be empty (unit circle, paper-level:
every ordered equation triple there has prediction on the
circle).  `NoExtra` is not used in the quarantine; the
negative wing sign is a sign of `t ↦ ρ (i * γ t)`, whose
zeros are contacts, not of `height` on the equation locus,
so the package contains no known negative-height equation
point at all.  The exact conditional that remains is
height infimum zero at positive leg on the parent locus,
shown sufficient at varying pivot
(`square_of_height_tendsto_zero_leg_floor`); collapse
supplies infimum zero only with leg tending to zero, so
the open content is whether the maximal component has a
second, non-collapse end type.  Computationally, the
pass-23 polygon does realize the bridge: its equation
component at the left wall parent contains negative-height
pieces, joined through height-zero square points at leg
bounded below (exact enumeration, companion script), so
the bridge hypothesis is non-vacuous exactly where squares
exist.  Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.SignCrossingBridge
open Set Filter Topology SidePasting Transport Mirror Nested
  ParentPath WallSlice CollapseExclusion ComponentEnds
  CollapseSquare

variable {γ : ℝ → ℂ} {a : Sectors γ}
variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- The equation locus: non-strict order and the parent
equation, with prediction height unrestricted.  The parent
locus is its positive-height part
(`parentLocus_eq_equationLocus_inter_height_pos`); the
negative-height part is the region a sign-crossing bridge
would have to reach, and the height-zero part is collapse
points and square-witnesses. -/
def equationLocus (_a : Sectors γ) : Set Triple :=
  {t | t.2.2 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 + 1 ∧
    γ t.2.1 - γ t.2.2 = Complex.I * (γ t.1 - γ t.2.2)}

/-- The negative-height part of the equation locus:
ordered equation triples whose prediction is exterior.
No point of this set is known to exist from the package;
the negative wing sign is a sign of `t ↦ ρ (i * γ t)`, not
of `height` here. -/
def negativeLocus (a : Sectors γ) : Set Triple :=
  {t ∈ equationLocus a | height a t < 0}

/-- Leg length of a triple: distance from pivot value to
first mark value.  Collapse is leg length zero. -/
def legLength (γ : ℝ → ℂ) (t : Triple) : ℝ :=
  ‖γ t.1 - γ t.2.2‖

theorem continuous_legLength (hγ : Continuous γ) :
    Continuous (legLength γ) :=
  continuous_norm.comp
    ((hγ.comp continuous_fst).sub
      (hγ.comp (continuous_snd.comp continuous_snd)))

theorem parentLocus_subset_equationLocus :
    parentLocus a ⊆ equationLocus a := by
  rintro t ⟨⟨h1, h2, h3⟩, he, -⟩
  exact ⟨h1.le, h2.le, h3.le, he⟩

/-- The parent locus is exactly the positive-height part
of the equation locus.  Strict order is redundant given
positive height: each order-boundary case forces leg zero,
hence height zero. -/
theorem parentLocus_eq_equationLocus_inter_height_pos
    (hcal : Calibrated a) :
    parentLocus a =
      equationLocus a ∩ {t | 0 < height a t} := by
  ext t
  constructor
  · intro ht
    exact ⟨parentLocus_subset_equationLocus ht, ht.2.2⟩
  · rintro ⟨⟨h1, h2, h3, he⟩, hpos⟩
    exact parentLocus_of_closedLocus_height_pos hcal
      ⟨h1, h2, h3, he, hpos.le⟩ hpos

/-- Nonzero height at an equation point forces positive
leg: leg zero collapses both marks and the prediction to
the pivot value, where height vanishes.  In particular
negative-locus points are nondegenerate. -/
theorem leg_pos_of_mem_equationLocus_height_ne_zero
    {t : Triple} (ht : t ∈ equationLocus a)
    (hh : height a t ≠ 0) : 0 < legLength γ t := by
  obtain ⟨-, -, -, he⟩ := ht
  unfold legLength
  rw [norm_pos_iff]
  intro hleg
  apply hh
  have hγx : γ t.1 = γ t.2.2 := sub_eq_zero.mp hleg
  have hγy : γ t.2.1 = γ t.2.2 := by
    have : γ t.2.1 - γ t.2.2 = 0 := by
      rw [hγx, sub_self, mul_zero] at he
      exact he
    exact sub_eq_zero.mp this
  unfold WallSlice.height
  rw [hγx, hγy]
  have : γ t.2.2 + γ t.2.2 - γ t.2.2 = γ t.2.2 := by ring
  rw [this]
  exact (a.boundary _).mpr (mem_range_self _)

/-- Nonzero height at an equation point forces strict
order, for either sign.  The negative locus therefore
consists of genuine ordered triples with exterior
prediction, not order-boundary degeneracies. -/
theorem strict_order_of_mem_equationLocus_height_ne_zero
    (hcal : Calibrated a) {t : Triple}
    (ht : t ∈ equationLocus a) (hh : height a t ≠ 0) :
    t.2.2 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 + 1 := by
  obtain ⟨h1, h2, h3, he⟩ := ht
  have hleg : γ t.1 ≠ γ t.2.2 := by
    have := leg_pos_of_mem_equationLocus_height_ne_zero
      ⟨h1, h2, h3, he⟩ hh
    unfold legLength at this
    exact fun h => by
      rw [h, sub_self, norm_zero] at this
      exact lt_irrefl 0 this
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le h1 with h | h
    · exact absurd (h ▸ rfl : γ t.1 = γ t.2.2) hleg
    · exact h
  · rcases eq_or_lt_of_le h2 with h | h
    · exfalso
      apply hleg
      have he' : γ t.1 - γ t.2.2 =
          Complex.I * (γ t.1 - γ t.2.2) := by
        rw [← h] at he
        exact he
      have hzero : (1 - Complex.I) * (γ t.1 - γ t.2.2) = 0 := by
        linear_combination he'
      have hne : (1 - Complex.I) ≠ 0 := by
        intro hh'
        have hre := congrArg Complex.re hh'
        simp at hre
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp hzero).resolve_left hne)
    · exact h
  · rcases eq_or_lt_of_le h3 with h | h
    · exfalso
      apply hleg
      have hy : γ t.2.1 = γ t.2.2 := by
        rw [h]
        exact hcal.periodic t.2.2
      rw [hy, sub_self] at he
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp he.symm).resolve_left
          Complex.I_ne_zero)
    · exact h

/-- Height zero is attained on any preconnected equation
family containing both signs, by IVT on the height
function.  No leg hypothesis is needed for attainment;
the leg hypothesis is what makes the zero point a square
rather than a collapse point. -/
theorem exists_height_eq_zero_of_preconnected_both_signs
    (hγ : Continuous γ) {Q : Set Triple}
    (hQ : IsPreconnected Q) {t₁ t₂ : Triple}
    (h₁ : t₁ ∈ Q) (h₂ : t₂ ∈ Q)
    (hpos : 0 < height a t₁) (hneg : height a t₂ < 0) :
    ∃ t ∈ Q, height a t = 0 :=
  hQ.intermediate_value h₂ h₁
    (continuous_height hγ).continuousOn
    ⟨hneg.le, hpos.le⟩

/-- A sign-crossing bridge at nonvanishing leg produces a
square.  This generalizes pass 21's path version
(`square_of_height_sign_change`) to preconnected families,
and shows the bridge hypothesis is square-strength: it
cannot be proved from the package without proving the
square for package curves. -/
theorem square_of_preconnected_both_signs
    (hγ : Continuous γ) {Q : Set Triple}
    (hQ : IsPreconnected Q) (hQsub : Q ⊆ equationLocus a)
    (hleg : ∀ t ∈ Q, γ t.1 ≠ γ t.2.2)
    {t₁ t₂ : Triple} (h₁ : t₁ ∈ Q) (h₂ : t₂ ∈ Q)
    (hpos : 0 < height a t₁) (hneg : height a t₂ < 0) :
    Exchange.HasCenteredSquare (range γ) := by
  obtain ⟨t, htQ, ht0⟩ :=
    exists_height_eq_zero_of_preconnected_both_signs
      hγ hQ h₁ h₂ hpos hneg
  obtain ⟨h1, h2, h3, he⟩ := hQsub htQ
  exact square_of_closedLocus_height_eq_zero
    ⟨h1, h2, h3, he, ht0.ge⟩ ht0 (hleg t htQ)

/-- Leg-floor form: the height-zero point on a bridge with
leg at least `δ` throughout itself has leg at least `δ`,
so the square produced is nondegenerate at that scale.
Collapse ends, where leg tends to zero, are exactly what
the floor excludes. -/
theorem exists_square_point_of_preconnected_both_signs_leg_floor
    (hγ : Continuous γ) {Q : Set Triple} {δ : ℝ} (hδ : 0 < δ)
    (hQ : IsPreconnected Q) (hQsub : Q ⊆ equationLocus a)
    (hleg : ∀ t ∈ Q, δ ≤ legLength γ t)
    {t₁ t₂ : Triple} (h₁ : t₁ ∈ Q) (h₂ : t₂ ∈ Q)
    (hpos : 0 < height a t₁) (hneg : height a t₂ < 0) :
    ∃ t ∈ Q, height a t = 0 ∧ δ ≤ legLength γ t ∧
      Exchange.HasCenteredSquare (range γ) := by
  obtain ⟨t, htQ, ht0⟩ :=
    exists_height_eq_zero_of_preconnected_both_signs
      hγ hQ h₁ h₂ hpos hneg
  obtain ⟨h1, h2, h3, he⟩ := hQsub htQ
  have hδleg : δ ≤ legLength γ t := hleg t htQ
  refine ⟨t, htQ, ht0, hδleg, ?_⟩
  have hne : γ t.1 ≠ γ t.2.2 := by
    intro h
    have : legLength γ t = 0 := by
      unfold legLength
      rw [h, sub_self, norm_zero]
    linarith
  exact square_of_closedLocus_height_eq_zero
    ⟨h1, h2, h3, he, ht0.ge⟩ ht0 hne

/-- Quarantine, positive side: under square exclusion,
height is positive throughout any preconnected
nondegenerate equation family containing a positive point.
The negative region cannot be reached at positive leg
without producing the square whose absence is assumed.
`NoExtra` is not used. -/
theorem height_pos_of_preconnected_of_no_square
    (hγ : Continuous γ)
    (hnosq : ¬ Exchange.HasCenteredSquare (range γ))
    {Q : Set Triple} (hQ : IsPreconnected Q)
    (hQsub : Q ⊆ equationLocus a)
    (hleg : ∀ t ∈ Q, γ t.1 ≠ γ t.2.2)
    {t₀ : Triple} (ht₀ : t₀ ∈ Q)
    (hpos : 0 < height a t₀) :
    ∀ t ∈ Q, 0 < height a t := by
  intro t ht
  by_contra hcon
  push_neg at hcon
  rcases eq_or_lt_of_le hcon with h0 | hneg
  · obtain ⟨h1, h2, h3, he⟩ := hQsub ht
    exact hnosq (square_of_closedLocus_height_eq_zero
      ⟨h1, h2, h3, he, h0.ge⟩ h0 (hleg t ht))
  · exact hnosq (square_of_preconnected_both_signs
      hγ hQ hQsub hleg ht₀ ht hpos hneg)

/-- Quarantine, negative side: under square exclusion,
height is negative throughout any preconnected
nondegenerate equation family containing a negative point.
Positive and negative components of the nondegenerate
equation locus are therefore disjoint, and each is
sign-definite. -/
theorem height_neg_of_preconnected_of_no_square
    (hγ : Continuous γ)
    (hnosq : ¬ Exchange.HasCenteredSquare (range γ))
    {Q : Set Triple} (hQ : IsPreconnected Q)
    (hQsub : Q ⊆ equationLocus a)
    (hleg : ∀ t ∈ Q, γ t.1 ≠ γ t.2.2)
    {t₀ : Triple} (ht₀ : t₀ ∈ Q)
    (hneg : height a t₀ < 0) :
    ∀ t ∈ Q, height a t < 0 := by
  intro t ht
  by_contra hcon
  push_neg at hcon
  rcases eq_or_lt_of_le hcon with h0 | hpos
  · obtain ⟨h1, h2, h3, he⟩ := hQsub ht
    exact hnosq (square_of_closedLocus_height_eq_zero
      ⟨h1, h2, h3, he, h0.symm.ge⟩ h0.symm (hleg t ht))
  · exact hnosq (square_of_preconnected_both_signs
      hγ hQ hQsub hleg ht ht₀ hpos hneg)

/-- The nondegenerate equation locus: equation points with
leg never vanishing.  Collapse points are removed, since
a component of the full equation locus can join both
height signs through a collapse point with no square --
that is the collapse end. -/
def nondegenerateEquationLocus (a : Sectors γ) :
    Set Triple :=
  {t ∈ equationLocus a | γ t.1 ≠ γ t.2.2}

theorem parentLocus_subset_nondegenerateEquationLocus :
    parentLocus a ⊆ nondegenerateEquationLocus a := by
  intro t ht
  refine ⟨parentLocus_subset_equationLocus ht, ?_⟩
  have hpos : 0 < legLength γ t :=
    leg_pos_of_mem_equationLocus_height_ne_zero
      (parentLocus_subset_equationLocus ht)
      (ne_of_gt ht.2.2)
  unfold legLength at hpos
  exact fun h => by
    rw [h, sub_self, norm_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Quarantine at the wall parent: under square exclusion,
the connected component of the nondegenerate equation
locus at the left wall parent equals the maximal parent
component.  Enlarging the family from the parent locus to
the equation locus at positive leg adds no points, so no
bridge to the negative region exists in that component;
producing one would produce a square.  This is the exact
sense in which the sign-crossing bridge is not a reduction
of the remaining step but a strengthening of it. -/
theorem equationComponent_eq_maximalComponent
    (u : UnitPair A k b s d T)
    (hnosq : ¬ Exchange.HasCenteredSquare (range A.γ)) :
    connectedComponentIn (nondegenerateEquationLocus k)
        (b, A.c, d) =
      maximalComponent A k b d := by
  have hleft : (b, A.c, d) ∈ parentLocus k :=
    u.parents.2 _ u.left
  apply Subset.antisymm
  · -- Equation component is preconnected, nondegenerate,
    -- and contains a positive point, so quarantine puts
    -- it inside the parent locus.
    have hsub : connectedComponentIn
          (nondegenerateEquationLocus k) (b, A.c, d) ⊆
        parentLocus k := by
      intro t ht
      have htnd : t ∈ nondegenerateEquationLocus k :=
        connectedComponentIn_subset _ _ ht
      have hpos : 0 < height k t :=
        height_pos_of_preconnected_of_no_square
          u.calibrated.cont hnosq
          isPreconnected_connectedComponentIn
          (fun q hq =>
            (connectedComponentIn_subset _ _ hq).1)
          (fun q hq =>
            (connectedComponentIn_subset _ _ hq).2)
          (mem_connectedComponentIn
            (parentLocus_subset_nondegenerateEquationLocus
              hleft))
          hleft.2.2 t ht
      exact parentLocus_of_closedLocus_height_pos
        u.calibrated
        ⟨htnd.1.1, htnd.1.2.1, htnd.1.2.2.1, htnd.1.2.2.2,
          hpos.le⟩ hpos
    exact isPreconnected_connectedComponentIn
      |>.subset_connectedComponentIn
        (mem_connectedComponentIn
          (parentLocus_subset_nondegenerateEquationLocus
            hleft)) hsub
  · exact isPreconnected_connectedComponentIn
      |>.subset_connectedComponentIn
        (mem_connectedComponentIn hleft)
        (fun t ht => parentLocus_subset_nondegenerateEquationLocus
          (connectedComponentIn_subset _ _ ht))

/-- The bridge hypothesis, packaged: a preconnected
equation family at leg floor `δ > 0` containing the left
wall parent and a negative-height point produces a square.
By the quarantine theorem, such a family cannot exist
under square exclusion; the hypothesis is therefore an
exact extra input, not a consequence of the package
formalism.  Computationally it is realized by the pass-23
polygon, where squares exist. -/
theorem square_of_bridge (u : UnitPair A k b s d T)
    {Q : Set Triple} {δ : ℝ} (hδ : 0 < δ)
    (hQ : IsPreconnected Q) (hQsub : Q ⊆ equationLocus k)
    (hleg : ∀ t ∈ Q, δ ≤ legLength A.γ t)
    (hleft : (b, A.c, d) ∈ Q)
    {t₂ : Triple} (h₂ : t₂ ∈ Q) (hneg : height k t₂ < 0) :
    Exchange.HasCenteredSquare (range A.γ) := by
  have hpos : 0 < height k (b, A.c, d) :=
    (u.parents.2 _ u.left).2.2
  obtain ⟨-, -, -, -, hsq⟩ :=
    exists_square_point_of_preconnected_both_signs_leg_floor
      u.calibrated.cont hδ hQ hQsub hleg hleft h₂ hpos hneg
  exact hsq

/-- Height is nonnegative on the closure of the parent
locus, with no square hypothesis: the negative region is
separated from the parent locus even in closure.  A bridge
must therefore cross height zero, not merely approach the
negative region through limit points. -/
theorem height_nonneg_of_mem_closure_parentLocus
    (hγ : Continuous γ) {t : Triple}
    (ht : t ∈ closure (parentLocus a)) :
    0 ≤ height a t :=
  (closure_parentLocus_subset_closedLocus hγ ht).2.2.2.2

/-- The exact conditional that remains: height infimum
zero at positive leg on the parent locus produces a
square, at varying pivot.  Integer-shift normalization
puts the pivots in a compact box, a subsequence converges
in the closed locus, and the limit has height zero and
leg at least the floor.  Collapse supplies height
infimum zero only with leg tending to zero, so this
hypothesis is precisely a non-collapse end of the maximal
component; nothing in the package forces one to exist. -/
theorem square_of_height_tendsto_zero_leg_floor
    (hcal : Calibrated a) {t : ℕ → Triple} {δ : ℝ}
    (hδ : 0 < δ) (ht : ∀ n, t n ∈ parentLocus a)
    (hheight : Tendsto (fun n => height a (t n))
      atTop (𝓝 0))
    (hleg : ∀ n, δ ≤ legLength γ (t n)) :
    Exchange.HasCenteredSquare (range γ) := by
  -- Shift each triple by the integer part of its pivot.
  set s : ℕ → Triple := fun n =>
    ((t n).1 - ⌊(t n).2.2⌋, (t n).2.1 - ⌊(t n).2.2⌋,
      (t n).2.2 - ⌊(t n).2.2⌋) with hs
  have hγshift : ∀ n, γ (s n).1 = γ (t n).1 ∧
      γ (s n).2.1 = γ (t n).2.1 ∧
      γ (s n).2.2 = γ (t n).2.2 := by
    intro n
    exact ⟨hcal.int_period _ _, hcal.int_period _ _,
      hcal.int_period _ _⟩
  have hsheight : ∀ n, height a (s n) = height a (t n) := by
    intro n
    obtain ⟨h1, h2, h3⟩ := hγshift n
    unfold WallSlice.height
    rw [h1, h2, h3]
  have hsleg : ∀ n, legLength γ (s n) = legLength γ (t n) := by
    intro n
    obtain ⟨h1, -, h3⟩ := hγshift n
    unfold legLength
    rw [h1, h3]
  have hsclosed : ∀ n, s n ∈ closedLocus a := by
    intro n
    obtain ⟨⟨ho1, ho2, ho3⟩, he, hh⟩ := ht n
    obtain ⟨h1, h2, h3⟩ := hγshift n
    have hf : Int.fract (t n).2.2 =
        (t n).2.2 - (⌊(t n).2.2⌋ : ℝ) := rfl
    refine ⟨by dsimp [s]; linarith, by dsimp [s]; linarith,
      by dsimp [s]; linarith, ?_, ?_⟩
    · rw [h2, h3, h1]
      exact he
    · rw [hsheight n]
      exact hh.le
  have hsbox : ∀ n, s n ∈
      Icc 0 2 ×ˢ (Icc 0 2 ×ˢ Icc 0 1) := by
    intro n
    obtain ⟨⟨ho1, ho2, ho3⟩, -, -⟩ := ht n
    have hfloor : (⌊(t n).2.2⌋ : ℝ) ≤ (t n).2.2 :=
      Int.floor_le _
    have hfloor' : (t n).2.2 < ⌊(t n).2.2⌋ + 1 :=
      Int.lt_floor_add_one _
    refine ⟨⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩,
      ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩,
      by
        show (0 : ℝ) ≤ (t n).2.2 - (⌊(t n).2.2⌋ : ℝ) ∧
          (t n).2.2 - (⌊(t n).2.2⌋ : ℝ) ≤ 1
        constructor <;> linarith⟩
  obtain ⟨q, -, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      |>.tendsto_subseq hsbox
  have hqclosed : q ∈ closedLocus a :=
    (isClosed_closedLocus hcal.cont).mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun n => hsclosed (φ n))
  have hqheight : height a q = 0 := by
    have h1 : Tendsto (fun n => height a (s (φ n)))
        atTop (𝓝 (height a q)) :=
      ((continuous_height hcal.cont).tendsto q).comp hlim
    have h2 : Tendsto (fun n => height a (s (φ n)))
        atTop (𝓝 0) := by
      simp only [hsheight]
      exact hheight.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hqleg : δ ≤ legLength γ q := by
    have h1 : Tendsto (fun n => legLength γ (s (φ n)))
        atTop (𝓝 (legLength γ q)) :=
      ((continuous_legLength hcal.cont).tendsto q).comp hlim
    apply ge_of_tendsto h1
    filter_upwards with n
    rw [hsleg]
    exact hleg _
  have hne : γ q.1 ≠ γ q.2.2 := by
    intro h
    have : legLength γ q = 0 := by
      unfold legLength
      rw [h, sub_self, norm_zero]
    linarith
  exact square_of_closedLocus_height_eq_zero
    hqclosed hqheight hne

end SquarePeg.SignCrossingBridge
end
