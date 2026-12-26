import SquarePeg.PartnerContinuity
import SquarePeg.GapWinding

/-!
# Reversed-minimizer exclusion via `T`/sector data

Twenty-ninth pass (December 24).  Pass 22 (`PartnerContinuity`)
proved partner continuity, correct order and positive height on
both endpoint components of the left contact set, and killed
selection of the global minimizer onto an endpoint component as
a formalism, with a paper-level polygonal Jordan curve realizing
a reversed minimizer of leg `1/2` (contact set `{b, t₀, r}`,
partner of `t₀` attained before `b`, interior wall predictions,
no interior right-wing contact).  Unverified there: the
preconnected parent family `T` and the chart/sector bundle.

Pass criteria, stated in advance.  Close: a reversed-order
contact component with leg `< 1` is impossible under
`UnitPair` `T` plus `Sectors`/`Calibrated`/`Reading` data, so
leg `< 1` lands on an endpoint component.  Kill: construct `T`
plus sector data for the polygonal example.  Conditional: the
exact extra hypothesis is named and shown sufficient.

Verdict: conditional, with the discriminating input identified
exactly.  `NoExtra` excludes every interior wing contact by
definition (`Clear` forbids `i * γ t ∈ range γ` for
`t ∈ (b, r)`), so under `NoExtra` the contact set is exactly
the two endpoints, of leg `1`
(`contactSet_eq_pair_of_clear`,
`leg_eq_one_of_mem_contactSet_of_clear`), and any interior
-- in particular reversed -- contact refutes `NoExtra`
(`not_noExtra_of_interior_contact`).  That is the whole
exclusion mechanism at contact level; it is not a consequence
of `T`, sector, or gap data, as the following show.

1. **Abstract `T` + phase formalism does not exclude.**
   `abstract_T_phase_reversed_minimizer` adjoins to the pass-22
   abstract contact data a compact preconnected family `T`
   joining the two wall parents with strict parent order and
   floored height/leg functions, and a continuous periodic
   phase with integer gap turn `φ r - φ c = 1`, while the
   unique global minimizer is interior, reversed, of leg
   `1/2`.  No argument from `T`-topology, order, floors, and
   an abstract phase function can exclude the reversed
   minimizer; the `γ`-linkage of `T` and `φ` is essential.

2. **Polygon level** (`research/2026-12-24-reversed-minimizer.py`,
   exact arithmetic in `ℚ(√3)`).  The pass-22 polygon is
   simple, has exactly the stated contacts, interior wall
   predictions, and no segment `P--P*R` contact on either arc,
   so no `Reading` exists for it by
   `GapWinding.segment_contacts_of_reading`.  A split-lobe
   redesign (the `r--c` arc loops around `P*R` only, the far
   arc around `P` only) keeps the contacts and interior
   predictions, gains exactly one segment crossing on each
   arc and phase turn `-1` on `r--c` (numerical), so gap data
   plus interior predictions plus a reversed minimizer are
   compatible at polygon level.  In both designs the wall
   parents lie in different prediction-interior parent-locus
   components (segment-triple enumeration, pivot in
   `[-3/5, 3/5]`); in the original their component closures
   meet only at the height-zero triple
   `(2/5, 7/10 - √3/20, -3/20 + 3√3/20)` with prediction `R`
   on the curve, a square point.  A northwest bulge of the
   `c--s` arc in the original design preserves contacts,
   interior predictions, and the absence of segment crossings,
   and gains `T` joining exactly: the bulge shifts the
   bottleneck prediction northeast of `R`, into the interior.
   So `T` alone and gap alone are each compatible with the
   reversed minimizer at polygon level; both together were
   not obtained, and in the original `T` joining would have
   to cross a square point, which square exclusion forbids.

What remains: either a design with gap, interior predictions,
reversed minimizer, and a joining `T` (killing exclusion
without `NoExtra`), or a proof that `T` joining plus the
Reading/chart bundle forces an interior-contact-free wing --
which would essentially derive `NoExtra` on the left wing
from the package.  C4/ROOT remain open.
-/

noncomputable section
namespace SquarePeg.ReversedMinimizer
open Set Real SidePasting Transport Mirror ExtremalContact PartnerContinuity
open scoped unitInterval

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s d : ℝ}

/-- Under `NoExtra` there is no interior left contact at all:
`Clear` is exactly that statement.  Hence the left contact
set is precisely the two wall endpoints. -/
theorem contactSet_eq_pair_of_clear (u : UnitPair A k b s d T)
    (n : Clear A.γ Complex.I b A.r) :
    ContactSet A.γ Complex.I b A.r = {b, A.r} := by
  obtain ⟨hb, hr, -, -⟩ := left_endpoints_mem u
  apply Subset.antisymm
  · intro t ht
    rcases ht.1.1.eq_or_lt with rfl | h1
    · exact Or.inl rfl
    rcases ht.1.2.eq_or_lt with h2 | h2
    · exact Or.inr h2
    exact absurd ht.2 (n t ⟨h1, h2⟩)
  · intro t ht
    rcases ht with rfl | rfl
    · exact hb
    · exact hr

/-- Under `NoExtra` every left contact has leg exactly `1`:
there is no leg-`< 1` minimizer, reversed or otherwise. -/
theorem leg_eq_one_of_mem_contactSet_of_clear
    (u : UnitPair A k b s d T) (n : Clear A.γ Complex.I b A.r)
    {t : ℝ} (ht : t ∈ ContactSet A.γ Complex.I b A.r) :
    ‖A.γ t‖ = 1 := by
  obtain ⟨-, -, hb, hr⟩ := left_endpoints_mem u
  rw [contactSet_eq_pair_of_clear u n] at ht
  rcases ht with rfl | rfl
  · exact hb
  · exact hr

/-- Any interior left contact -- in particular a reversed
minimizer -- refutes `NoExtra`.  The reversed-minimizer
configuration and `NoExtra` are incompatible by definition,
not by `T`/sector geometry. -/
theorem not_noExtra_of_interior_contact
    {t : ℝ} (ht : t ∈ Ioo b A.r)
    (hcontact : Complex.I * A.γ t ∈ range A.γ) :
    ¬ NoExtra A b s :=
  fun n => n.1 t ht hcontact

/-- The exact contact-level dichotomy: either the left wing
is clear and the contact set is the two unit-leg endpoints,
or there is an interior contact.  Pass 22 controls order and
height on the endpoint components; this says the interior
alternative is precisely left-`Clear` failure, i.e. the left
half of `NoExtra` failure. -/
theorem clear_or_interior_contact (u : UnitPair A k b s d T) :
    (Clear A.γ Complex.I b A.r ∧
      ContactSet A.γ Complex.I b A.r = {b, A.r}) ∨
    ∃ t ∈ Ioo b A.r, Complex.I * A.γ t ∈ range A.γ := by
  by_cases h : ∃ t ∈ Ioo b A.r, Complex.I * A.γ t ∈ range A.γ
  · exact Or.inr h
  · have hclear : Clear A.γ Complex.I b A.r :=
      fun t ht hcontact => h ⟨t, ht, hcontact⟩
    exact Or.inl ⟨hclear, contactSet_eq_pair_of_clear u hclear⟩

set_option maxHeartbeats 1600000 in
/-- Abstract `T` + phase formalism does not exclude the
reversed minimizer: the pass-22 abstract contact data
(marks `b = 1/10`, `r = 2/10`, `c = 3/10`, `s = 4/10`,
`d = 0`) adjoined with a compact preconnected family `T`
joining the wall parents `(b, c, d)` and `(r, s, d)` with
strict parent order and floored height/leg functions, and a
continuous phase with integer gap turn `φ r - φ c = 1` and
`φ (r + 1) = φ r`, while the unique global minimizer is
interior, reversed, of leg `1/2`.  Exclusion must use the
`γ`-linkage of `T` and `φ`, not their topology/order/floors. -/
theorem abstract_T_phase_reversed_minimizer :
    ∃ (C : Set ℝ) (P ℓ : ℝ → ℝ) (T : Set Triple) (φ : ℝ → ℝ),
      C ⊆ Icc (1 / 10) (2 / 10) ∧
      (1 / 10 : ℝ) ∈ C ∧ (2 / 10 : ℝ) ∈ C ∧
      ContinuousOn P C ∧ ContinuousOn ℓ C ∧
      P (1 / 10) = 3 / 10 ∧ P (2 / 10) = 4 / 10 ∧
      (∀ t ∈ C, P t ∈ Ioo 0 1 ∧ P t ≠ t) ∧
      InjOn P C ∧
      ℓ (1 / 10) = 1 ∧ ℓ (2 / 10) = 1 ∧
      (∀ t ∈ connectedComponentIn C (1 / 10), 1 ≤ ℓ t) ∧
      (∀ t ∈ connectedComponentIn C (2 / 10), 1 ≤ ℓ t) ∧
      (∃ t₀ ∈ C, t₀ ∈ Ioo (1 / 10) (2 / 10) ∧ P t₀ < t₀ ∧
        ℓ t₀ < 1 ∧ ∀ t ∈ C, ℓ t₀ ≤ ℓ t) ∧
      IsCompact T ∧ IsPreconnected T ∧
      (1 / 10, 3 / 10, 0) ∈ T ∧ (2 / 10, 4 / 10, 0) ∈ T ∧
      (∀ t ∈ T, t.2.2 < t.1 ∧ t.1 < t.2.1 ∧
        t.2.1 < t.2.2 + 1) ∧
      (∃ h g : Triple → ℝ, Continuous h ∧ Continuous g ∧
        ∀ t ∈ T, 1 ≤ h t ∧ 1 ≤ g t) ∧
      Continuous φ ∧ φ (2 / 10) - φ (3 / 10) = 1 ∧
      φ (2 / 10 + 1) = φ (2 / 10) := by
  obtain ⟨C, P, ℓ, hC, hb, hr, hP, hℓ, hPb, hPr, hPmem, hPinj,
    hℓb, hℓr, hcompb, hcompr, hmin⟩ :=
    abstract_selection_counterexample
  refine ⟨C, P, ℓ,
    (fun x : ℝ => (x, x + 1 / 5, (0 : ℝ))) '' Icc (1 / 10) (2 / 10),
    fun t => 1 / 2 + 1 / 2 * Real.cos (10 * Real.pi * (t - 2 / 10)),
    hC, hb, hr, hP, hℓ, hPb, hPr, hPmem, hPinj, hℓb, hℓr,
    hcompb, hcompr, hmin, ?_, ?_, ?_, ?_, ?_, ?_,
    (by continuity : Continuous
      fun t => 1 / 2 + 1 / 2 * Real.cos (10 * Real.pi * (t - 2 / 10))),
    ?_, ?_⟩
  · exact isCompact_Icc.image (by continuity : Continuous
      fun x : ℝ => (x, x + 1 / 5, (0 : ℝ)))
  · exact isPreconnected_Icc.image _
      (by continuity : Continuous
        fun x : ℝ => (x, x + 1 / 5, (0 : ℝ))).continuousOn
  · exact ⟨1 / 10, ⟨le_refl _, by norm_num⟩, by ext <;> norm_num⟩
  · exact ⟨2 / 10, ⟨by norm_num, le_refl _⟩, by ext <;> norm_num⟩
  · rintro t ⟨x, hx, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> linarith [hx.1, hx.2]
  · exact ⟨fun _ => 1, fun _ => 1, continuous_const,
      continuous_const, fun t _ => ⟨le_refl 1, le_refl 1⟩⟩
  · have h1 : (10 : ℝ) * Real.pi * (2 / 10 - 2 / 10) = 0 := by ring
    have h2 : (10 : ℝ) * Real.pi * (3 / 10 - 2 / 10)
        = Real.pi := by ring
    simp only []
    rw [h1, h2, Real.cos_zero, Real.cos_pi]
    norm_num
  · have h1 : (10 : ℝ) * Real.pi * (2 / 10 + 1 - 2 / 10)
        = 10 * Real.pi := by ring
    have h2 : (10 : ℝ) * Real.pi * (2 / 10 - 2 / 10) = 0 := by ring
    simp only []
    rw [h1, h2, Real.cos_zero]
    have hcos : Real.cos (10 * Real.pi) = 1 := by
      rw [show (10 : ℝ) * Real.pi
          = ((5 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_nat_mul_two_pi]
    rw [hcos]

end SquarePeg.ReversedMinimizer
end
