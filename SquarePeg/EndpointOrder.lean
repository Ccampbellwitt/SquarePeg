import SquarePeg.CenteredComponent

/-!
# Endpoint cyclic order on the centered configuration space

For a centered perpendicular configuration `(Z, V, W)` the four
endpoints `Z ± V`, `Z ± W` are distinct points of the Jordan curve
`γ`, hence have unique parameters `a, a', b, b'` on `Circle`.  The
endpoint order type is read off from the orientation determinant
`orient x y z = Im(conj (y - x) * (z - x))` of the parameters:
`b` and `b'` lie on opposite sides of the chord line through `a`
and `a'` exactly when
`orient a a' b * orient a a' b' < 0`, which for four distinct
points of a circle is exactly the interleaved (alternating) cyclic
order `a b a' b'` or `a b' a' b`.  The complementary sign is the
folded order, where `a, a'` are adjacent along the curve.

This module proves: the endpoints are always distinct; the order
sign is continuous on `Config γ c` and never vanishes there, so
alternating/folded is clopen in `Config γ c` and constant on
connected subsets; the quarter-turn `step` preserves each of the
two order types (via a polynomial identity relating the two
separation products); and the resulting conditional payoff for
route (2).  It does **not** prove that an alternating component
meets its `step`-image: the sign partition of
`sign_partition_of_no_square` is compatible with both order types,
so that step still needs global Jordan input (degree/parity or a
connected family in `Config γ c` at a fixed floor).  C4 and ROOT
remain open.
-/

noncomputable section
namespace SquarePeg.EndpointOrder

open Set SquarePeg.CenteredComponent
open scoped ComplexConjugate

/-- Orientation determinant of three points in the plane:
positive when `z` lies to the left of the directed line `x → y`. -/
def orient (x y z : ℂ) : ℝ := (conj (y - x) * (z - x)).im

theorem continuous_orient : Continuous (fun t : ℂ × ℂ × ℂ => orient t.1 t.2.1 t.2.2) := by
  unfold orient
  exact Complex.continuous_im.comp
    ((Complex.continuous_conj.comp
      ((continuous_fst.comp continuous_snd).sub continuous_fst)).mul
      ((continuous_snd.comp continuous_snd).sub continuous_fst))

/-- For points on the unit circle the orientation determinant has a
closed rational form.  In particular it vanishes only when two of
the points coincide: a line through two circle points meets the
circle nowhere else. -/
theorem orient_coe {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    (orient x y z : ℂ) = -Complex.I * (x - y) * (x - z) * (y - z) / (2 * x * y * z) := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h] at hx; simp at hx
  have hy0 : y ≠ 0 := by
    intro h; rw [h] at hy; simp at hy
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  have hconj : ∀ w : ℂ, ‖w‖ = 1 → conj w = w⁻¹ := by
    intro w hw
    rw [← Complex.inv_eq_conj hw]
  unfold orient
  rw [Complex.im_eq_sub_conj]
  simp only [map_sub, map_mul, map_inv₀, inv_inv, Complex.conj_conj, hconj x hx, hconj y hy, hconj z hz]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem orient_ne_zero {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : orient x y z ≠ 0 := by
  intro h
  have hcoe := orient_coe hx hy hz
  rw [h] at hcoe
  simp only [Complex.ofReal_zero] at hcoe
  have hx0 : x ≠ 0 := fun hh => by rw [hh] at hx; simp at hx
  have hy0 : y ≠ 0 := fun hh => by rw [hh] at hy; simp at hy
  have hz0 : z ≠ 0 := fun hh => by rw [hh] at hz; simp at hz
  have hnum : -Complex.I * (x - y) * (x - z) * (y - z) = 0 := by
    have := (div_eq_zero_iff).mp hcoe.symm
    rcases this with h1 | h1
    · exact h1
    · simp [hx0, hy0, hz0] at h1
  simp [sub_ne_zero.mpr hxy, sub_ne_zero.mpr hxz, sub_ne_zero.mpr hyz] at hnum

/-- The two separation products for four unit points have the same
sign, with an explicit positive ratio: separating `b, b'` by the
chord `a a'` is the same condition as separating `a, a'` by the
chord `b b'`.  This is the algebraic content of "interleaving is
symmetric in the two pairs". -/
theorem orient_prod_mul_normSq {a a' b b' : ℂ}
    (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) :
    orient a a' b * orient a a' b' * ‖b - b'‖ ^ 2 =
      orient b b' a * orient b b' a' * ‖a - a'‖ ^ 2 := by
  have hnorm : ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 →
      (‖x - y‖ ^ 2 : ℂ) = -(x - y) ^ 2 / (x * y) := by
    intro x y hx hy
    have hx0 : x ≠ 0 := fun hh => by rw [hh] at hx; simp at hx
    have hy0 : y ≠ 0 := fun hh => by rw [hh] at hy; simp at hy
    have h1 : (‖x - y‖ ^ 2 : ℂ) = (x - y) * conj (x - y) := by
      rw [← Complex.mul_conj']
    rw [h1]
    simp only [map_sub, ← Complex.inv_eq_conj hx, ← Complex.inv_eq_conj hy]
    field_simp
    ring
  apply Complex.ofReal_injective
  push_cast
  rw [orient_coe ha ha' hb, orient_coe ha ha' hb',
    orient_coe hb hb' ha, orient_coe hb hb' ha',
    hnorm b b' hb hb', hnorm a a' ha ha']
  have ha0 : a ≠ 0 := fun hh => by rw [hh] at ha; simp at ha
  have ha'0 : a' ≠ 0 := fun hh => by rw [hh] at ha'; simp at ha'
  have hb0 : b ≠ 0 := fun hh => by rw [hh] at hb; simp at hb
  have hb'0 : b' ≠ 0 := fun hh => by rw [hh] at hb'; simp at hb'
  field_simp
  ring

section Parameters

variable {γ : Circle → ℂ}

/-- A right inverse of `γ` on its range exists by choice. -/
private theorem exists_param_fun (γ : Circle → ℂ) :
    ∃ f : ℂ → Circle, ∀ z ∈ range γ, γ (f z) = z := by
  classical
  refine ⟨fun z => if h : z ∈ range γ then Classical.choose h else 1, ?_⟩
  intro z hz
  show γ (if h : z ∈ range γ then Classical.choose h else 1) = z
  rw [dif_pos hz]
  exact Classical.choose_spec hz

/-- The parameter of a point of the curve, extended arbitrarily off
the curve.  On `range γ` this is the inverse of `γ`, which is a
homeomorphism onto its range since `γ` is a continuous injection
from a compact space to a Hausdorff space; continuity on the range
is `continuousOn_param`.  The proofs `hγ`, `hin` are part of the
signature to record where the parameter is used, although the
choice itself needs neither. -/
@[irreducible]
def param (_hγ : Continuous γ) (_hin : Function.Injective γ) : ℂ → Circle :=
  Classical.choose (exists_param_fun γ)

theorem param_apply_mem (hγ : Continuous γ) (hin : Function.Injective γ)
    {z : ℂ} (hz : z ∈ range γ) : γ (param hγ hin z) = z := by
  unfold param
  exact Classical.choose_spec (exists_param_fun γ) z hz

theorem param_gamma (hγ : Continuous γ) (hin : Function.Injective γ) (t : Circle) :
    param hγ hin (γ t) = t :=
  hin (by rw [param_apply_mem hγ hin ⟨t, rfl⟩])

theorem continuousOn_param (hγ : Continuous γ) (hin : Function.Injective γ) :
    ContinuousOn (fun z => (param hγ hin z : ℂ)) (range γ) := by
  rw [continuousOn_iff_continuous_restrict]
  have heq : (range γ).restrict (fun z => (param hγ hin z : ℂ)) =
      fun w : range γ =>
        (((hγ.isClosedEmbedding hin).isEmbedding.toHomeomorph.symm w : Circle) : ℂ) := by
    funext w
    have hpar : param hγ hin w.1 =
        (hγ.isClosedEmbedding hin).isEmbedding.toHomeomorph.symm w := by
      apply hin
      rw [param_apply_mem hγ hin w.2]
      exact (congrArg Subtype.val
        ((hγ.isClosedEmbedding hin).isEmbedding.toHomeomorph.apply_symm_apply w)).symm
    simp [Set.restrict, hpar]
  rw [heq]
  exact continuous_subtype_val.comp
    (hγ.isClosedEmbedding hin).isEmbedding.toHomeomorph.symm.continuous

/-- The endpoint order sign of a configuration: the product of the
two orientation determinants separating the second diagonal's
endpoint parameters by the chord through the first diagonal's.
Negative is alternating (interleaved), positive is folded. -/
def orderSign (hγ : Continuous γ) (hin : Function.Injective γ)
    (p : ℂ × ℂ × ℂ) : ℝ :=
  orient (param hγ hin (p.1 + p.2.1) : ℂ) (param hγ hin (p.1 - p.2.1) : ℂ)
      (param hγ hin (p.1 + p.2.2) : ℂ) *
    orient (param hγ hin (p.1 + p.2.1) : ℂ) (param hγ hin (p.1 - p.2.1) : ℂ)
      (param hγ hin (p.1 - p.2.2) : ℂ)

/-- Alternating (interleaved) endpoint order around `γ`. -/
def Alternating (hγ : Continuous γ) (hin : Function.Injective γ)
    (p : ℂ × ℂ × ℂ) : Prop :=
  orderSign hγ hin p < 0

/-- Folded endpoint order around `γ`: the first diagonal's
endpoints are adjacent along the curve. -/
def Folded (hγ : Continuous γ) (hin : Function.Injective γ)
    (p : ℂ × ℂ × ℂ) : Prop :=
  0 < orderSign hγ hin p

/-- The four endpoints of a configuration at a positive floor are
pairwise distinct.  Cross-distinctness is perpendicularity:
`W = r·iV` with `r > 0` and `V ≠ 0` gives `V ≠ ±W`. -/
theorem endpoints_distinct {c : ℝ} (hc : 0 < c) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ Config γ c) :
    p.1 + p.2.1 ≠ p.1 - p.2.1 ∧ p.1 + p.2.2 ≠ p.1 - p.2.2 ∧
    p.1 + p.2.1 ≠ p.1 + p.2.2 ∧ p.1 + p.2.1 ≠ p.1 - p.2.2 ∧
    p.1 - p.2.1 ≠ p.1 + p.2.2 ∧ p.1 - p.2.1 ≠ p.1 - p.2.2 := by
  obtain ⟨hV, hW, ⟨r, hr, hWr⟩, -⟩ := hp
  have hVpos : 0 < ‖p.2.1‖ := lt_of_lt_of_le hc hV
  have hWpos : 0 < ‖p.2.2‖ := lt_of_lt_of_le hc hW
  have hVne : p.2.1 ≠ 0 := norm_pos_iff.mp hVpos
  have hWne : p.2.2 ≠ 0 := norm_pos_iff.mp hWpos
  have hperp : (conj p.2.1 * p.2.2).re = 0 := by
    rw [hWr]
    have h : conj p.2.1 * ((r : ℂ) * Complex.I * p.2.1) =
        (r * ‖p.2.1‖ ^ 2 : ℝ) * Complex.I := by
      rw [show conj p.2.1 * ((r : ℂ) * Complex.I * p.2.1) =
          (r : ℂ) * Complex.I * (conj p.2.1 * p.2.1) by ring,
        Complex.conj_mul' p.2.1]
      push_cast
      ring
    rw [h]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
  have hself : (conj p.2.1 * p.2.1).re = ‖p.2.1‖ ^ 2 := by
    rw [Complex.conj_mul', pow_two, Complex.mul_re]
    simp [pow_two]
  have hVW : p.2.1 ≠ p.2.2 ∧ p.2.1 ≠ -p.2.2 := by
    constructor
    · intro h
      rw [← h, hself] at hperp
      exact (pow_pos hVpos 2).ne' hperp
    · intro h
      have hW' : p.2.2 = -p.2.1 := by linear_combination h
      rw [hW'] at hperp
      simp only [mul_neg, Complex.neg_re, hself] at hperp
      exact (pow_pos hVpos 2).ne' (neg_eq_zero.mp hperp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · exact hVne (by linear_combination h / 2)
  · exact hWne (by linear_combination h / 2)
  · exact hVW.1 (by linear_combination h)
  · exact hVW.2 (by linear_combination h)
  · exact hVW.2 (by linear_combination -h)
  · exact hVW.1 (by linear_combination -h)

theorem param_norm (hγ : Continuous γ) (hin : Function.Injective γ) (z : ℂ) :
    ‖(param hγ hin z : ℂ)‖ = 1 := by
  exact Circle.norm_coe _

/-- The order sign never vanishes on `Config γ c`: the four
endpoint parameters are distinct, so both orientation determinants
are nonzero.  Hence every configuration is alternating or folded,
exclusively. -/
theorem orderSign_ne_zero (hγ : Continuous γ) (hin : Function.Injective γ)
    {c : ℝ} (hc : 0 < c) {p : ℂ × ℂ × ℂ} (hp : p ∈ Config γ c) :
    orderSign hγ hin p ≠ 0 := by
  obtain ⟨d12, d34, d13, d14, d23, d24⟩ := endpoints_distinct hc hp
  obtain ⟨-, -, -, h1, h2, h3, h4⟩ := hp
  have hparam_ne : ∀ {u v : ℂ}, u ∈ range γ → v ∈ range γ → u ≠ v →
      (param hγ hin u : ℂ) ≠ (param hγ hin v : ℂ) := by
    intro u v hu hv huv h
    apply huv
    have hpar : param hγ hin u = param hγ hin v := Subtype.ext h
    have := congrArg γ hpar
    rwa [param_apply_mem hγ hin hu, param_apply_mem hγ hin hv] at this
  unfold orderSign
  apply mul_ne_zero <;> apply orient_ne_zero (param_norm hγ hin _)
    (param_norm hγ hin _) (param_norm hγ hin _)
  · exact hparam_ne h1 h2 d12
  · exact hparam_ne h1 h3 d13
  · exact hparam_ne h2 h3 d23
  · exact hparam_ne h1 h2 d12
  · exact hparam_ne h1 h4 d14
  · exact hparam_ne h2 h4 d24

theorem alternating_or_folded (hγ : Continuous γ) (hin : Function.Injective γ)
    {c : ℝ} (hc : 0 < c) {p : ℂ × ℂ × ℂ} (hp : p ∈ Config γ c) :
    Alternating hγ hin p ∨ Folded hγ hin p := by
  rcases lt_trichotomy (orderSign hγ hin p) 0 with h | h | h
  · exact Or.inl h
  · exact absurd h (orderSign_ne_zero hγ hin hc hp)
  · exact Or.inr h

theorem not_alternating_and_folded (hγ : Continuous γ)
    (hin : Function.Injective γ) {p : ℂ × ℂ × ℂ} :
    ¬ (Alternating hγ hin p ∧ Folded hγ hin p) := by
  rintro ⟨h1, h2⟩
  unfold Alternating at h1
  unfold Folded at h2
  linarith

set_option maxHeartbeats 800000 in
/-- The order sign is continuous on `Config γ c`: endpoint
parameters vary continuously because `γ` is a homeomorphism onto
its range. -/
theorem continuousOn_orderSign (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} :
    ContinuousOn (orderSign hγ hin) (Config γ c) := by
  have hparam : ∀ e : ℂ × ℂ × ℂ → ℂ, Continuous e →
      (∀ p ∈ Config γ c, e p ∈ range γ) →
      ContinuousOn (fun p => (param hγ hin (e p) : ℂ)) (Config γ c) := by
    intro e he hmem
    exact (continuousOn_param hγ hin).comp he.continuousOn hmem
  have e1 : ContinuousOn (fun p => (param hγ hin (p.1 + p.2.1) : ℂ))
      (Config γ c) :=
    hparam (fun p => p.1 + p.2.1) (continuous_fst.add (continuous_fst.comp continuous_snd))
      (fun p hp => hp.2.2.2.1)
  have e2 : ContinuousOn (fun p => (param hγ hin (p.1 - p.2.1) : ℂ))
      (Config γ c) :=
    hparam (fun p => p.1 - p.2.1) (continuous_fst.sub (continuous_fst.comp continuous_snd))
      (fun p hp => hp.2.2.2.2.1)
  have e3 : ContinuousOn (fun p => (param hγ hin (p.1 + p.2.2) : ℂ))
      (Config γ c) :=
    hparam (fun p => p.1 + p.2.2) (continuous_fst.add (continuous_snd.comp continuous_snd))
      (fun p hp => hp.2.2.2.2.2.1)
  have e4 : ContinuousOn (fun p => (param hγ hin (p.1 - p.2.2) : ℂ))
      (Config γ c) :=
    hparam (fun p => p.1 - p.2.2) (continuous_fst.sub (continuous_snd.comp continuous_snd))
      (fun p hp => hp.2.2.2.2.2.2)
  have hF : orderSign hγ hin = fun p =>
      orient (param hγ hin (p.1 + p.2.1) : ℂ) (param hγ hin (p.1 - p.2.1) : ℂ)
          (param hγ hin (p.1 + p.2.2) : ℂ) *
        orient (param hγ hin (p.1 + p.2.1) : ℂ) (param hγ hin (p.1 - p.2.1) : ℂ)
          (param hγ hin (p.1 - p.2.2) : ℂ) := rfl
  have key : ∀ f1 f2 f3 f4 : ℂ × ℂ × ℂ → ℂ,
      ContinuousOn f1 (Config γ c) → ContinuousOn f2 (Config γ c) →
      ContinuousOn f3 (Config γ c) → ContinuousOn f4 (Config γ c) →
      ContinuousOn (fun p => orient (f1 p) (f2 p) (f3 p) *
        orient (f1 p) (f2 p) (f4 p)) (Config γ c) := by
    intro f1 f2 f3 f4 hf1 hf2 hf3 hf4
    exact (continuous_orient.comp_continuousOn
      (hf1.prodMk (hf2.prodMk hf3))).mul
      (continuous_orient.comp_continuousOn (hf1.prodMk (hf2.prodMk hf4)))
  rw [hF]
  exact key (fun p => (param hγ hin (p.1 + p.2.1) : ℂ))
    (fun p => (param hγ hin (p.1 - p.2.1) : ℂ))
    (fun p => (param hγ hin (p.1 + p.2.2) : ℂ))
    (fun p => (param hγ hin (p.1 - p.2.2) : ℂ)) e1 e2 e3 e4

/-- Alternating configurations form a clopen subset of
`Config γ c` (in the subspace topology); folded configurations are
the complementary clopen piece.  Order type is therefore constant
on connected subsets. -/
theorem isClopen_alternating (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c) :
    IsClopen {p : ↥(Config γ c) | Alternating hγ hin p.1} := by
  have hcont : Continuous (fun p : ↥(Config γ c) => orderSign hγ hin p.1) :=
    continuousOn_iff_continuous_restrict.mp (continuousOn_orderSign hγ hin)
  have hopen : IsOpen {p : ↥(Config γ c) | Alternating hγ hin p.1} := by
    have heq : {p : ↥(Config γ c) | Alternating hγ hin p.1} =
        (fun p : ↥(Config γ c) => orderSign hγ hin p.1) ⁻¹' Set.Iio 0 := rfl
    rw [heq]
    exact isOpen_Iio.preimage hcont
  refine ⟨?_, hopen⟩
  rw [← isOpen_compl_iff]
  have heq : {p : ↥(Config γ c) | Alternating hγ hin p.1}ᶜ =
      (fun p : ↥(Config γ c) => orderSign hγ hin p.1) ⁻¹' Set.Ioi 0 := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_preimage,
      Set.mem_Ioi, Alternating, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h
      (Ne.symm (orderSign_ne_zero hγ hin hc p.2)), le_of_lt⟩
  rw [heq]
  exact isOpen_Ioi.preimage hcont

/-- Order type is constant on connected subsets of `Config γ c`. -/
theorem alternating_iff_of_connected (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c)
    {S : Set (ℂ × ℂ × ℂ)} (hS : IsConnected S) (hsub : S ⊆ Config γ c)
    {p q : ℂ × ℂ × ℂ} (hp : p ∈ S) (hq : q ∈ S) :
    Alternating hγ hin p ↔ Alternating hγ hin q := by
  constructor <;> intro h
  · by_contra hq'
    have hqpos : 0 < orderSign hγ hin q := by
      rcases alternating_or_folded hγ hin hc (hsub hq) with h' | h'
      · exact absurd h' hq'
      · exact h'
    obtain ⟨s, hsS, hs0⟩ := hS.isPreconnected.intermediate_value hp hq
      ((continuousOn_orderSign hγ hin).mono hsub)
      (show (0 : ℝ) ∈ Set.Icc (orderSign hγ hin p) (orderSign hγ hin q) from
        ⟨le_of_lt h, le_of_lt hqpos⟩)
    exact orderSign_ne_zero hγ hin hc (hsub hsS) hs0
  · by_contra hp'
    have hppos : 0 < orderSign hγ hin p := by
      rcases alternating_or_folded hγ hin hc (hsub hp) with h' | h'
      · exact absurd h' hp'
      · exact h'
    obtain ⟨s, hsS, hs0⟩ := hS.isPreconnected.intermediate_value hq hp
      ((continuousOn_orderSign hγ hin).mono hsub)
      (show (0 : ℝ) ∈ Set.Icc (orderSign hγ hin q) (orderSign hγ hin p) from
        ⟨le_of_lt h, le_of_lt hppos⟩)
    exact orderSign_ne_zero hγ hin hc (hsub hsS) hs0

theorem folded_iff_of_connected (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c)
    {S : Set (ℂ × ℂ × ℂ)} (hS : IsConnected S) (hsub : S ⊆ Config γ c)
    {p q : ℂ × ℂ × ℂ} (hp : p ∈ S) (hq : q ∈ S) :
    Folded hγ hin p ↔ Folded hγ hin q := by
  have key := alternating_iff_of_connected hγ hin hc hS hsub hp hq
  constructor <;> intro h
  · rcases alternating_or_folded hγ hin hc (hsub hq) with h' | h'
    · exact absurd (key.mpr h') (fun halt =>
        not_alternating_and_folded hγ hin ⟨halt, h⟩)
    · exact h'
  · rcases alternating_or_folded hγ hin hc (hsub hp) with h' | h'
    · exact absurd (key.mp h') (fun halt =>
        not_alternating_and_folded hγ hin ⟨halt, h⟩)
    · exact h'

/-- The quarter-turn preserves the (coarse) endpoint order type:
alternating stays alternating and folded stays folded.  This uses
the separation-product identity; the finer cyclic-order subtypes
are not distinguished here. -/
theorem orderSign_step_mul (hγ : Continuous γ) (hin : Function.Injective γ)
    {c : ℝ} (_hc : 0 < c) {p : ℂ × ℂ × ℂ} (_hp : p ∈ Config γ c) :
    orderSign hγ hin p *
        ‖(param hγ hin (p.1 + p.2.2) : ℂ) - (param hγ hin (p.1 - p.2.2) : ℂ)‖ ^ 2 =
      orderSign hγ hin (step p) *
        ‖(param hγ hin (p.1 + p.2.1) : ℂ) - (param hγ hin (p.1 - p.2.1) : ℂ)‖ ^ 2 := by
  have hstep : orderSign hγ hin (step p) =
      orient (param hγ hin (p.1 + p.2.2) : ℂ) (param hγ hin (p.1 - p.2.2) : ℂ)
          (param hγ hin (p.1 - p.2.1) : ℂ) *
        orient (param hγ hin (p.1 + p.2.2) : ℂ) (param hγ hin (p.1 - p.2.2) : ℂ)
          (param hγ hin (p.1 + p.2.1) : ℂ) := by
    unfold orderSign step
    simp only [sub_eq_add_neg, sub_neg_eq_add, neg_neg]
  rw [hstep]
  unfold orderSign
  have hid := orient_prod_mul_normSq (param_norm hγ hin (p.1 + p.2.1))
    (param_norm hγ hin (p.1 - p.2.1)) (param_norm hγ hin (p.1 + p.2.2))
    (param_norm hγ hin (p.1 - p.2.2))
  rw [hid]
  ring

theorem alternating_step_iff (hγ : Continuous γ) (hin : Function.Injective γ)
    {c : ℝ} (hc : 0 < c) {p : ℂ × ℂ × ℂ} (hp : p ∈ Config γ c) :
    Alternating hγ hin (step p) ↔ Alternating hγ hin p := by
  have hp0 := hp
  obtain ⟨d12, d34, -⟩ := endpoints_distinct hc hp
  obtain ⟨-, -, -, h1, h2, h3, h4⟩ := hp
  have hparam_ne : ∀ {u v : ℂ}, u ∈ range γ → v ∈ range γ → u ≠ v →
      (param hγ hin u : ℂ) ≠ (param hγ hin v : ℂ) := by
    intro u v hu hv huv h
    apply huv
    have hpar : param hγ hin u = param hγ hin v := Subtype.ext h
    have := congrArg γ hpar
    rwa [param_apply_mem hγ hin hu, param_apply_mem hγ hin hv] at this
  have hpos1 : 0 < ‖(param hγ hin (p.1 + p.2.2) : ℂ) -
      (param hγ hin (p.1 - p.2.2) : ℂ)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hparam_ne h3 h4 d34))) 2
  have hpos2 : 0 < ‖(param hγ hin (p.1 + p.2.1) : ℂ) -
      (param hγ hin (p.1 - p.2.1) : ℂ)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hparam_ne h1 h2 d12))) 2
  have hid := orderSign_step_mul hγ hin hc hp0
  unfold Alternating
  constructor <;> intro h
  · by_contra h'
    have hnn : 0 ≤ orderSign hγ hin p := le_of_not_lt h'
    have h1' : orderSign hγ hin p *
        ‖(param hγ hin (p.1 + p.2.2) : ℂ) -
          (param hγ hin (p.1 - p.2.2) : ℂ)‖ ^ 2 ≥ 0 :=
      mul_nonneg hnn hpos1.le
    have h2' : orderSign hγ hin (step p) *
        ‖(param hγ hin (p.1 + p.2.1) : ℂ) -
          (param hγ hin (p.1 - p.2.1) : ℂ)‖ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos h hpos2
    linarith
  · by_contra h'
    have hnn : 0 ≤ orderSign hγ hin (step p) := le_of_not_lt h'
    have h1' : orderSign hγ hin (step p) *
        ‖(param hγ hin (p.1 + p.2.1) : ℂ) -
          (param hγ hin (p.1 - p.2.1) : ℂ)‖ ^ 2 ≥ 0 :=
      mul_nonneg hnn hpos2.le
    have h2' : orderSign hγ hin p *
        ‖(param hγ hin (p.1 + p.2.2) : ℂ) -
          (param hγ hin (p.1 - p.2.2) : ℂ)‖ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos h hpos1
    linarith

theorem folded_step_iff (hγ : Continuous γ) (hin : Function.Injective γ)
    {c : ℝ} (hc : 0 < c) {p : ℂ × ℂ × ℂ} (hp : p ∈ Config γ c) :
    Folded hγ hin (step p) ↔ Folded hγ hin p := by
  have key := alternating_step_iff hγ hin hc hp
  have hstep_mem : step p ∈ Config γ c := step_mem_config hp
  constructor <;> intro h
  · rcases alternating_or_folded hγ hin hc hp with h' | h'
    · exact absurd (key.mpr h') (fun halt =>
        not_alternating_and_folded hγ hin ⟨halt, h⟩)
    · exact h'
  · rcases alternating_or_folded hγ hin hc hstep_mem with h' | h'
    · exact absurd (key.mp h') (fun halt =>
        not_alternating_and_folded hγ hin ⟨halt, h⟩)
    · exact h'

/-- Conditional payoff, and its limit.  An alternating connected
family containing both imbalance signs contains a square, and then
every point of the family is alternating.  But alternating alone
does not connect a point to its quarter-turn step: under square
exclusion no connected subset of `Config γ c` contains both, even
in the alternating locus.  Closing route (2) still requires a
fixed-floor connection between the sign classes, e.g. from a
degree/parity argument in the alternating locus. -/
theorem square_of_connected_alternating_sign_reversal
    (hγ : Continuous γ) (hin : Function.Injective γ)
    {c : ℝ} (hc : 0 < c) {S : Set (ℂ × ℂ × ℂ)}
    (hS : IsConnected S) (hsub : S ⊆ Config γ c)
    {p q : ℂ × ℂ × ℂ} (hp : p ∈ S) (hq : q ∈ S)
    (halt : Alternating hγ hin p)
    (hpos : 0 < imbalance p) (hneg : imbalance q < 0) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) ∧
      Alternating hγ hin q :=
  ⟨square_of_sign_reversal hc hS hsub hp hq hpos hneg,
    (alternating_iff_of_connected hγ hin hc hS hsub hp hq).mp halt⟩

theorem not_connected_step_of_no_square (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c)
    (miss : ¬ SquarePeg.Exchange.HasCenteredSquare (range γ))
    {p : ℂ × ℂ × ℂ} (_hp : p ∈ Config γ c)
    (_halt : Alternating hγ hin p) :
    ∀ S : Set (ℂ × ℂ × ℂ), IsConnected S → S ⊆ Config γ c →
      p ∈ S → step p ∉ S := by
  intro S hS hsub hpS hstepS
  exact miss (square_of_step_mem_connected hc hS hsub hpS hstepS)

/-- The centered rhombus supplies a configuration at a positive
floor with nonnegative imbalance and a definite order type.  Which
type occurs is **not** determined by `centered_rhombus`: its
statement carries no cyclic-order information, and split endpoints
on the two diameter arcs do not by themselves imply alternating
order (see the research note). -/
theorem exists_config_order_type (hγ : Continuous γ)
    (hin : Function.Injective γ) :
    ∃ c : ℝ, 0 < c ∧ ∃ p ∈ Config γ c, 0 ≤ imbalance p ∧
      (Alternating hγ hin p ∨ Folded hγ hin p) := by
  obtain ⟨c, hc, p, hp, hnn⟩ := exists_config_nonneg hγ hin
  exact ⟨c, hc, p, hp, hnn, alternating_or_folded hγ hin hc hp⟩

/-- Both imbalance signs already occur inside the alternating
locus as soon as one alternating configuration exists (unless it
is a square): the quarter-turn preserves alternating order and
negates the imbalance.  What is missing for route (2) is therefore
not the signs, but a connection between them at a fixed floor. -/
theorem alternating_both_signs_or_square (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ Config γ c)
    (halt : Alternating hγ hin p) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) ∨
      (∃ q ∈ Config γ c, Alternating hγ hin q ∧ 0 < imbalance q) ∧
        ∃ q ∈ Config γ c, Alternating hγ hin q ∧ imbalance q < 0 := by
  have hstep_alt : Alternating hγ hin (step p) :=
    (alternating_step_iff hγ hin hc hp).mpr halt
  rcases lt_trichotomy (imbalance p) 0 with h | h | h
  · exact Or.inr ⟨⟨step p, step_mem_config hp, hstep_alt,
      by rw [imbalance_step]; linarith⟩, p, hp, halt, h⟩
  · exact Or.inl (square_of_imbalance_eq_zero hc hp h)
  · exact Or.inr ⟨⟨p, hp, halt, h⟩, step p, step_mem_config hp,
      hstep_alt, by rw [imbalance_step]; linarith⟩

/-- The folded analogue: both imbalance signs occur inside the
folded locus as soon as one folded configuration exists, unless
it is a square. -/
theorem folded_both_signs_or_square (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ Config γ c)
    (hfold : Folded hγ hin p) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) ∨
      (∃ q ∈ Config γ c, Folded hγ hin q ∧ 0 < imbalance q) ∧
        ∃ q ∈ Config γ c, Folded hγ hin q ∧ imbalance q < 0 := by
  have hstep_fold : Folded hγ hin (step p) :=
    (folded_step_iff hγ hin hc hp).mpr hfold
  rcases lt_trichotomy (imbalance p) 0 with h | h | h
  · exact Or.inr ⟨⟨step p, step_mem_config hp, hstep_fold,
      by rw [imbalance_step]; linarith⟩, p, hp, hfold, h⟩
  · exact Or.inl (square_of_imbalance_eq_zero hc hp h)
  · exact Or.inr ⟨⟨p, hp, hfold, h⟩, step p, step_mem_config hp,
      hstep_fold, by rw [imbalance_step]; linarith⟩

/-- Fourfold partition under square exclusion: `Config γ c` is the
union of the alternating/folded loci crossed with the two
imbalance sign classes, and the quarter-turn swaps the sign
classes inside each order locus.  This is the precise sense in
which coarse order type adds no leverage over the sign dichotomy:
the exchanged-pair obstruction survives inside the alternating
locus, so closing route (2) needs input that excludes it there
(e.g. a degree/parity theorem), not order type alone. -/
theorem order_sign_partition_of_no_square (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c)
    (miss : ¬ SquarePeg.Exchange.HasCenteredSquare (range γ)) :
    Config γ c =
        {p ∈ Config γ c | Alternating hγ hin p ∧ 0 < imbalance p} ∪
        {p ∈ Config γ c | Alternating hγ hin p ∧ imbalance p < 0} ∪
        {p ∈ Config γ c | Folded hγ hin p ∧ 0 < imbalance p} ∪
        {p ∈ Config γ c | Folded hγ hin p ∧ imbalance p < 0} ∧
      (∀ p ∈ Config γ c, Alternating hγ hin p →
        Alternating hγ hin (step p) ∧
          imbalance (step p) = -imbalance p) ∧
      ∀ p ∈ Config γ c, Folded hγ hin p →
        Folded hγ hin (step p) ∧
          imbalance (step p) = -imbalance p := by
  refine ⟨?_,
    fun p hp halt => ⟨(alternating_step_iff hγ hin hc hp).mpr halt,
      imbalance_step p⟩,
    fun p hp hfold => ⟨(folded_step_iff hγ hin hc hp).mpr hfold,
      imbalance_step p⟩⟩
  ext p
  simp only [mem_union, mem_setOf_eq]
  constructor
  · intro hp
    have hne : imbalance p ≠ 0 :=
      fun h0 => miss (square_of_imbalance_eq_zero hc hp h0)
    rcases alternating_or_folded hγ hin hc hp with halt | hfold
    · rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl (Or.inl (Or.inr ⟨hp, halt, h⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hp, halt, h⟩))
    · rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hp, hfold, h⟩
      · exact Or.inl (Or.inr ⟨hp, hfold, h⟩)
  · rintro (((⟨hp, -, -⟩ | ⟨hp, -, -⟩) | ⟨hp, -, -⟩) | ⟨hp, -, -⟩) <;> exact hp


end Parameters

end SquarePeg.EndpointOrder
end
