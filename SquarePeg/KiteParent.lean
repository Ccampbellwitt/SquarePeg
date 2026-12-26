import SquarePeg.LabelBranches
import SquarePeg.OrderedKite

/-!
# The kite-to-parent bridge: vertex obstruction and conditional contact bridge

Eleventh pass (December 23).  The existing unconditional families
(exact carrier, ordered kite/sector, centered rhombus) produce
diagonal pairs/kites: four curve points
`Z-V, Z+(s-i)V, Z+V, Z+(s+i)V` with equal perpendicular diagonals
and offset `s ≥ 0` (`Exchange.ordered_kite`, `s = 0` iff square).
The Dec 19--20 parent machinery consumes something of a different
type: a preconnected family `T` of triples `t = (t₁,t₂,t₃)` with
`t₃ < t₁ < t₂ < t₃+1`, the right-isosceles equation
`γ t₂ - γ t₃ = i (γ t₁ - γ t₃)`, and the strict interior
prediction condition `0 < ρ (γ t₁ + γ t₂ - γ t₃)`
(`Transport.Parents`), assembled at a common pivot in unit
normalization (`Transport.UnitPair`) together with the selection
hypotheses `Only`/`NoExtra`.

This module pins down exactly what a kite does and does not supply.

1. **Vertex bridge is impossible.**  For an ordered kite written in
   the parent parametrization (`OrderedKiteReal`), none of the
   four adjacent-vertex triples in parent parameter order is a
   parent triple (`kite_not_parent_adjacent` and rotations).  In
   each rotation the parent equation forces `s = 0`, and then the
   predicted fourth corner is the remaining kite vertex, which
   lies on the curve, so `ρ (prediction) = 0`, violating the
   strict interior condition.  A kite's vertices therefore never
   form an interior parent: at `s > 0` the equation fails, at
   `s = 0` the prediction is on the curve.  This matches the unit
   circle, where `Parents` is empty
   (`C4Realization.parents_empty_unitCircle`), and the two-mode
   sector kite at slope zero (`s = 2|ε| > 0`), where the equation
   already fails.

2. **Conditional arc-contact bridge.**  A parent triple is
   exactly a prediction contact with interior fourth corner:
   `parent_of_prediction_contact` packages a contact
   `γ y = γ d + i (γ x - γ d)` with parameter order and
   `0 < ρ (γ x + γ y - γ d)` into `Parents a {(x,y,d)}`, and
   `parents_of_prediction_height_sign_change` produces such a
   contact from a sign change of the prediction-leg height
   `ρ (γ d + i (γ x - γ d))` along an arc, given the exact extra
   hypotheses that the contact parameter lands in order and the
   fourth corner is interior.  Neither sign change nor contact
   order nor fourth-corner interiority is supplied by kite data:
   the sector sweep controls offset direction, not prediction
   height, and the protected gap forbids small offsets under
   square exclusion.

3. **Family and unit-pair packaging.**  A continuous path of
   parent triples is a `Parents` family
   (`parents_range_of_continuous`), and `UnitPair` is assembled
   from exactly its defining data
   (`unitPair_of_parent_family`).  So the bridge payoff is
   precisely delimited: a single contact gives a singleton
   `Parents`, which does not feed `Only`/descent/quartet; feeding
   those requires two wall parents at a common pivot in unit
   normalization inside one preconnected family, plus charts and
   `Only`/`NoExtra` -- the C4-G selector-state core, none of
   which kite data manufactures.

There is also a parametrization gap: kites live on
`γ : Circle → ℂ` (`Exchange.ordered_kite`), parents on
`γ : ℝ → ℂ` with a `SidePasting.Sectors` chart bundle.  No repo
adapter converts one to the other; `OrderedKiteReal` states the
kite in the parent parametrization so the obstruction and the
conditional bridge are about geometry, not notation.

Route (2)/C4/ROOT remain open.
-/

noncomputable section
namespace SquarePeg.KiteParent
open Set Transport SidePasting

variable {γ : ℝ → ℂ} {a : Sectors γ}

/-- A single parent triple: parameter order, right-isosceles
equation at the pivot `t.2.2`, and strict interior prediction.
This is the per-triple content of `Transport.Parents`. -/
def ParentTriple (a : Sectors γ) (t : Triple) : Prop :=
  (t.2.2 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 + 1) ∧
  γ t.2.1 - γ t.2.2 = Complex.I * (γ t.1 - γ t.2.2) ∧
  0 < a.ρ (γ t.1 + γ t.2.1 - γ t.2.2)

theorem parentTriple_of_mem {T : Set Triple} (hT : Parents a T)
    {t : Triple} (ht : t ∈ T) : ParentTriple a t :=
  hT.2 t ht

/-- A single parent triple is a (singleton) `Parents` family.
It does not by itself feed `Only`, descent, or the quartet
machinery, which need two wall parents at a common pivot inside
one preconnected family. -/
theorem parents_singleton {t : Triple} (ht : ParentTriple a t) :
    Parents a {t} :=
  ⟨isPreconnected_singleton, by rintro _ rfl; exact ht⟩

/-- A continuous path of parent triples is a `Parents` family.
Continuous selection of contacts is therefore exactly the extra
input a family-level bridge would need. -/
theorem parents_range_of_continuous {f : ℝ → Triple}
    (hf : Continuous f) (h : ∀ s, ParentTriple a (f s)) :
    Parents a (range f) :=
  ⟨isPreconnected_range hf, by rintro _ ⟨s, rfl⟩; exact h s⟩

/-- An ordered kite stated in the parent parametrization: four
marks `d < x < y < z < d+1` with frame values
`Z-V, Z+(s-i)V, Z+V, Z+(s+i)V`, offset `s ≥ 0`, `V ≠ 0`.
Compare `Exchange.ordered_kite` on `Circle → ℂ`; no repo adapter
converts that parametrization plus a `Sectors` bundle into this
one, so the frame is assumed here in real parameters. -/
structure OrderedKiteReal (γ : ℝ → ℂ) (d x y z : ℝ)
    (Z V : ℂ) (s : ℝ) : Prop where
  order : d < x ∧ x < y ∧ y < z ∧ z < d + 1
  V_ne : V ≠ 0
  s_nonneg : 0 ≤ s
  at_d : γ d = Z - V
  at_x : γ x = Z + (s - Complex.I) * V
  at_y : γ y = Z + V
  at_z : γ z = Z + (s + Complex.I) * V

/-- Coefficient comparison in the kite frame. -/
private theorem coeff_eq {c₁ c₂ V : ℂ} (hV : V ≠ 0)
    (h : c₁ * V = c₂ * V) : c₁ = c₂ :=
  mul_right_cancel₀ hV h

/-- Generic vertex obstruction: if the parent equation for a
triple forces offset `s = 0`, and at `s = 0` the predicted fourth
corner lies on the curve, then the triple is not a parent triple.
At `s > 0` the equation fails; at `s = 0` the prediction has
`ρ = 0`, violating strict interiority. -/
private theorem not_parentTriple_of_frame {t : Triple} {s : ℝ}
    (eq_imp : γ t.2.1 - γ t.2.2 =
        Complex.I * (γ t.1 - γ t.2.2) → s = 0)
    (pred_on : s = 0 → γ t.1 + γ t.2.1 - γ t.2.2 ∈ range γ) :
    ¬ ParentTriple a t := by
  rintro ⟨-, heq, hρ⟩
  have hs : s = 0 := eq_imp heq
  have h0 : a.ρ (γ t.1 + γ t.2.1 - γ t.2.2) = 0 :=
    (a.boundary _).mpr (pred_on hs)
  linarith

variable {d x y z : ℝ} {Z V : ℂ} {s : ℝ}

/-- Adjacent-vertex triple `(x, z, d)`: pivot `Z-V`, legs
`Z+(s-i)V` and `Z+(s+i)V`.  The parent equation forces `s = 0`,
where the prediction is the remaining vertex `Z+V` on the curve.
Hence it is never an interior parent triple. -/
theorem kite_not_parent_adjacent (k : OrderedKiteReal γ d x y z Z V s) :
    ¬ ParentTriple a (x, z, d) := by
  apply not_parentTriple_of_frame (s := s)
  · intro heq
    rw [k.at_z, k.at_d, k.at_x] at heq
    have hcoeff : ((s : ℂ) + 1 + Complex.I) * V =
        (1 + ((s : ℂ) + 1) * Complex.I) * V := by
      linear_combination heq - V * Complex.I_sq
    have h := coeff_eq k.V_ne hcoeff
    rw [Complex.ext_iff] at h
    simp at h
    exact h
  · intro hs
    refine ⟨y, ?_⟩
    rw [k.at_x, k.at_z, k.at_d, k.at_y, hs]
    simp only [Complex.ofReal_zero, zero_sub, zero_add]
    ring

/-- Adjacent-vertex triple `(y, d+1, x)`, using periodicity at
the pivot mark.  Same obstruction: equation forces `s = 0`, where
the prediction is the remaining vertex `Z+iV` on the curve. -/
theorem kite_not_parent_adjacent_rot1
    (k : OrderedKiteReal γ d x y z Z V s)
    (hper : γ (d + 1) = γ d) :
    ¬ ParentTriple a (y, d + 1, x) := by
  apply not_parentTriple_of_frame (s := s)
  · intro heq
    rw [hper, k.at_d, k.at_x, k.at_y] at heq
    have hcoeff : (-(s : ℂ) - 1 + Complex.I) * V =
        (-1 + (1 - (s : ℂ)) * Complex.I) * V := by
      linear_combination heq + V * Complex.I_sq
    have h := coeff_eq k.V_ne hcoeff
    rw [Complex.ext_iff] at h
    simp at h
    first | exact h | linarith [h.1]
  · intro hs
    refine ⟨z, ?_⟩
    rw [k.at_y, hper, k.at_d, k.at_x, k.at_z, hs]
    simp only [Complex.ofReal_zero, zero_sub, zero_add]
    ring

/-- Adjacent-vertex triple `(z, x+1, y)`, using periodicity at
the first leg mark.  Same obstruction. -/
theorem kite_not_parent_adjacent_rot2
    (k : OrderedKiteReal γ d x y z Z V s)
    (hper : γ (x + 1) = γ x) :
    ¬ ParentTriple a (z, x + 1, y) := by
  apply not_parentTriple_of_frame (s := s)
  · intro heq
    rw [hper, k.at_x, k.at_y, k.at_z] at heq
    have hcoeff : ((s : ℂ) - 1 - Complex.I) * V =
        (-1 + ((s : ℂ) - 1) * Complex.I) * V := by
      linear_combination heq + V * Complex.I_sq
    have h := coeff_eq k.V_ne hcoeff
    rw [Complex.ext_iff] at h
    simp at h
    first | exact h | linarith [h.1]
  · intro hs
    refine ⟨d, ?_⟩
    rw [k.at_z, hper, k.at_x, k.at_y, k.at_d, hs]
    simp only [Complex.ofReal_zero, zero_sub, zero_add]
    ring

/-- Adjacent-vertex triple `(d+1, y+1, z)`, using periodicity at
both leg marks.  Same obstruction. -/
theorem kite_not_parent_adjacent_rot3
    (k : OrderedKiteReal γ d x y z Z V s)
    (hper_d : γ (d + 1) = γ d) (hper_y : γ (y + 1) = γ y) :
    ¬ ParentTriple a (d + 1, y + 1, z) := by
  apply not_parentTriple_of_frame (s := s)
  · intro heq
    rw [hper_y, k.at_y, k.at_z, hper_d, k.at_d] at heq
    have hcoeff : (1 - (s : ℂ) - Complex.I) * V =
        (1 - (1 + (s : ℂ)) * Complex.I) * V := by
      linear_combination heq - V * Complex.I_sq
    have h := coeff_eq k.V_ne hcoeff
    rw [Complex.ext_iff] at h
    simp at h
    exact h
  · intro hs
    refine ⟨x, ?_⟩
    rw [hper_d, k.at_d, hper_y, k.at_y, k.at_z, k.at_x, hs]
    simp only [Complex.ofReal_zero, zero_sub, zero_add]
    ring

/-- Numeric form of the obstruction, as on the two-mode sector
kite at slope zero (`s = 2|ε|`, e.g. `s = 1/5` at `ε = 1/10`):
positive offset already kills the parent equation, before the
interiority condition is even reached. -/
theorem kite_adjacent_equation_imp_offset_zero
    (k : OrderedKiteReal γ d x y z Z V s)
    (heq : γ z - γ d = Complex.I * (γ x - γ d)) : s = 0 := by
  rw [k.at_z, k.at_d, k.at_x] at heq
  have hcoeff : ((s : ℂ) + 1 + Complex.I) * V =
      (1 + ((s : ℂ) + 1) * Complex.I) * V := by
    linear_combination heq - V * Complex.I_sq
  have h := coeff_eq k.V_ne hcoeff
  rw [Complex.ext_iff] at h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at h
  first | exact h | linarith [h.1]

/-- Conditional bridge, contact form: a prediction-leg contact
`γ y = γ d + i (γ x - γ d)` in parameter order with interior
fourth corner is exactly a parent triple, hence a singleton
`Parents` family.  Kite data supplies neither the contact, nor
its parameter order, nor fourth-corner interiority. -/
theorem parents_singleton_of_prediction_contact
    {d x y : ℝ} (horder : d < x ∧ x < y ∧ y < d + 1)
    (hcontact : γ y = γ d + Complex.I * (γ x - γ d))
    (hρ : 0 < a.ρ (γ x + γ y - γ d)) :
    Parents a {(x, y, d)} := by
  apply parents_singleton
  refine ⟨horder, ?_, hρ⟩
  rw [hcontact]
  ring

/-- Conditional bridge, sign-change form: if the prediction-leg
height `ρ (γ d + i (γ x - γ d))` is positive at `lo` and
negative at `x₀`, IVT gives a contact parameter in between.
The exact extra hypotheses are that every such contact has a
preimage in parent parameter order with interior fourth corner;
kite/sector data provides neither the sign change (the sweep
controls offset direction, not prediction height) nor the
contact order/interiority. -/
theorem parents_singleton_of_prediction_height_sign_change
    (hγ : Continuous γ) {d lo x₀ : ℝ} (hlo : lo < x₀)
    (hpos : 0 < a.ρ (γ d + Complex.I * (γ lo - γ d)))
    (hneg : a.ρ (γ d + Complex.I * (γ x₀ - γ d)) < 0)
    (hcontact_order : ∀ x ∈ Ioo lo x₀, ∀ y : ℝ,
      γ y = γ d + Complex.I * (γ x - γ d) →
      (d < x ∧ x < y ∧ y < d + 1) ∧
        0 < a.ρ (γ x + γ y - γ d)) :
    ∃ x ∈ Ioo lo x₀, ∃ y : ℝ, Parents a {(x, y, d)} := by
  set f : ℝ → ℂ := fun x => γ d + Complex.I * (γ x - γ d) with hf
  have hfc : Continuous f :=
    continuous_const.add (continuous_const.mul (hγ.sub continuous_const))
  have hgc : Continuous (fun x => a.ρ (f x)) := a.cr.comp hfc
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' hlo.le
    hgc.continuousOn
    (show (0 : ℝ) ∈ Icc (a.ρ (f x₀)) (a.ρ (f lo)) from
      ⟨hneg.le, hpos.le⟩)
  have hxoo : x ∈ Ioo lo x₀ := by
    constructor
    · exact lt_of_le_of_ne hx.1 (fun h => by
        rw [← h] at hgx; exact absurd hgx (ne_of_gt hpos))
    · exact lt_of_le_of_ne hx.2 (fun h => by
        rw [h] at hgx; exact absurd hgx (ne_of_lt hneg))
  have hmem : f x ∈ range γ := (a.boundary _).mp hgx
  obtain ⟨y, hy⟩ := hmem
  have hy' : γ y = γ d + Complex.I * (γ x - γ d) := hy
  obtain ⟨horder, hρ⟩ := hcontact_order x hxoo y hy'
  exact ⟨x, hxoo, y,
    parents_singleton_of_prediction_contact horder hy' hρ⟩

/-- Unit-pair packaging: `UnitPair` is assembled from exactly
its defining data.  A kite-to-parent bridge feeding the quartet
machinery must therefore manufacture all of: charts and
calibration, a preconnected parent family, two wall parents at
a common pivot, and unit normalization -- plus `Only`/`NoExtra`
downstream.  A single contact (singleton `Parents`) is not
enough. -/
theorem unitPair_of_parent_family {A : Mirror.Reading}
    {k : Sectors A.γ} {b s d : ℝ} {T : Set Triple}
    (hcal : Calibrated k) (hparents : Parents k T)
    (hleft : (b, A.c, d) ∈ T) (hright : (A.r, s, d) ∈ T)
    (horigin : A.γ d = 0) (hone : A.γ b = 1)
    (hbr : b < A.r) (hcs : A.c < s) :
    UnitPair A k b s d T :=
  ⟨hcal, hparents, hleft, hright, horigin, hone, hbr, hcs⟩

end SquarePeg.KiteParent
end
