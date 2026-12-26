import SquarePeg.AlternatingParity
import Mathlib.Topology.UnitInterval

/-!
# The `H_cyc` conditional: a `τ`-invariant mod-2 cycle in the
diameter-floored compactification

`AlternatingParity` showed that abstract parity formalism is
blocked: odd branch count and the additive index are exact
conditional forms, but both are hypotheses whose construction
from Jordan geometry is the whole remaining content, and every
direction/order/sign candidate is killed by the two-circle
countermodel.  The weakest surviving hypothesis identified there
(see `research/2026-12-23-c4-centered-component-dichotomy.md`)
is:

> **`H_cyc`.**  In the diameter-floored compactification
> `FlatConfig γ d` (`max ‖V‖ ‖W‖ ≥ d`, polynomial perpendicularity
> `‖V‖ • W = ‖W‖ • iV`, flat rhombi allowed), there are finitely
> many loops permuted up to homotopy by the quarter-turn `step`,
> with odd total direction winding parity.

This module formalizes that conditional and proves
`square_of_hcyc : H_cyc γ d → HasCenteredSquare (range γ)` for
`d > 0`.  Realizability of `H_cyc` for an arbitrary continuous
Jordan curve is **open** and would imply Toeplitz; nothing here
closes C4 or ROOT.

Design choices, and why they are honest:

* **No alternating restriction.**  The recorded hypothesis lives
  in the full diameter-floored compactification.  This matters:
  at a flat boundary point (`V = 0` or `W = 0`) two endpoints
  coincide, so `orderSign = 0` or is a square
  (`not_alternating_of_flat_boundary`); an alternating-restricted
  locus would exclude exactly the flat escape the compactification
  is meant to allow, and would not be compact.
* **Winding parity = no square-root lift.**  A direction loop
  `F : Circle → Circle` has `OddWinding F` when there is no
  continuous `g` with `g ^ 2 = F`.  For a genuine degree this is
  exactly odd degree, but we never need the integer degree:
  parity is homotopy invariant (`oddWinding_homotopy`, proved by
  the same clopen/correction argument as
  `RelativePhase.essential_homotopy`), unchanged by multiplying
  by a constant (`oddWinding_const_mul_iff`, in particular by
  the quarter-turn rotation of the direction), and the identity
  loop is odd (`oddWinding_id`, elementary).  Mathlib v4.20.0
  has no circle degree/winding API and no covering-map structure
  on `Circle.exp`, so this is the provable parity notion.
* **Flat `δ = 0` is a genuine square, not a degenerate one.**
  If `imbalance p = 0` on `FlatConfig γ d` with `d > 0`, then
  `‖V‖ = ‖W‖ = max ‖V‖ ‖W‖ ≥ d > 0`, so `p ∈ Config γ d` and
  `square_of_imbalance_eq_zero` applies
  (`square_of_flat_imbalance_eq_zero`).  Flat boundary points
  have `δ = ±max ‖V‖ ‖W‖ ≠ 0`.  Hence under square exclusion
  `δ` never vanishes on `FlatConfig γ d`, and its sign is
  constant along any loop and any homotopy — the sign argument
  needs no adjustment at the flat boundary.
* **Direction is nonvanishing on `FlatConfig`.**
  `dirVec p = V - iW` vanishes only if `V = iW`, which with the
  polynomial relation forces `V = W = 0`, excluded by the
  diameter floor (`dirVec_ne_zero_of_mem_flatConfig`).  The
  quarter-turn rotates it by `i` (`flatDir_step`).

The proof of the conditional is then pure parity bookkeeping:
under square exclusion each loop has a definite imbalance sign,
`step` flips the sign, homotopy preserves both the sign and the
winding parity, so the permutation pairs odd-winding positive
loops with odd-winding negative loops and the total odd count is
even — contradicting `H_cyc`.

The countermodel of `AlternatingParity` shows the oddness is
essential extra input, not a consequence of the abstract data:
its two sign-class loops each have odd winding, are exchanged
by `τ`, and the total is `2`, even
(`Countermodel.oddWinding_dir_loop`).
-/

noncomputable section
namespace SquarePeg.FlatCycle

open Set SquarePeg.CenteredComponent SquarePeg.EndpointOrder
  SquarePeg.AlternatingParity
open scoped unitInterval

variable {γ : Circle → ℂ}

/-! ## The diameter-floored compactification -/

/-- Diameter-floored centered perpendicular configurations:
`max ‖V‖ ‖W‖ ≥ d`, polynomial perpendicularity
`‖V‖ • W = ‖W‖ • iV` (so `V = 0` or `W = 0` — a flat rhombus —
is allowed), and all four endpoints on the curve.  Unlike
`Config γ c` there is no floor on the shorter diagonal. -/
def FlatConfig (γ : Circle → ℂ) (d : ℝ) : Set (ℂ × ℂ × ℂ) :=
  {p | d ≤ max ‖p.2.1‖ ‖p.2.2‖ ∧
    (‖p.2.1‖ : ℂ) * p.2.2 = (‖p.2.2‖ : ℂ) * Complex.I * p.2.1 ∧
    p.1 + p.2.1 ∈ range γ ∧ p.1 - p.2.1 ∈ range γ ∧
    p.1 + p.2.2 ∈ range γ ∧ p.1 - p.2.2 ∈ range γ}

/-- The ordinary floored configuration space sits inside the
diameter-floored compactification at the same floor. -/
theorem config_subset_flatConfig {c : ℝ} (hc : 0 < c) :
    Config γ c ⊆ FlatConfig γ c := by
  intro p hp
  rw [config_eq_closed hc] at hp
  exact ⟨le_max_of_le_left hp.1, hp.2.2.1, hp.2.2.2⟩

/-- Away from the flat boundary, a diameter-floored configuration
with both half-diagonals at least `c > 0` is an ordinary
configuration at floor `c`. -/
theorem flatConfig_mem_config {d c : ℝ} (hc : 0 < c)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d)
    (hV : c ≤ ‖p.2.1‖) (hW : c ≤ ‖p.2.2‖) :
    p ∈ Config γ c := by
  obtain ⟨-, heq, h1, h2, h3, h4⟩ := hp
  have hVpos : 0 < ‖p.2.1‖ := lt_of_lt_of_le hc hV
  have hWpos : 0 < ‖p.2.2‖ := lt_of_lt_of_le hc hW
  refine ⟨hV, hW, ⟨‖p.2.2‖ / ‖p.2.1‖, div_pos hWpos hVpos, ?_⟩,
    h1, h2, h3, h4⟩
  have hVne : (‖p.2.1‖ : ℂ) ≠ 0 := by exact_mod_cast hVpos.ne'
  apply mul_left_cancel₀ hVne
  rw [heq]
  push_cast
  field_simp

/-- A diameter-floored configuration with both half-diagonals
nonzero is an ordinary configuration at the smaller of the two
lengths.  The flat boundary (`min ‖V‖ ‖W‖ = 0`) is exactly what
the compactification adds. -/
theorem flatConfig_mem_config_min {d : ℝ} {p : ℂ × ℂ × ℂ}
    (hp : p ∈ FlatConfig γ d) (hV : p.2.1 ≠ 0) (hW : p.2.2 ≠ 0) :
    p ∈ Config γ (min ‖p.2.1‖ ‖p.2.2‖) :=
  flatConfig_mem_config (lt_min (norm_pos_iff.mpr hV)
    (norm_pos_iff.mpr hW)) hp (min_le_left _ _) (min_le_right _ _)

/-- The quarter-turn preserves the diameter-floored
compactification, flat boundary included. -/
theorem step_mem_flatConfig {d : ℝ} {p : ℂ × ℂ × ℂ}
    (hp : p ∈ FlatConfig γ d) : step p ∈ FlatConfig γ d := by
  obtain ⟨hmax, heq, h1, h2, h3, h4⟩ := hp
  refine ⟨by simpa [step, max_comm] using hmax, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [step]
  · -- `‖W‖ • (-V) = ‖-V‖ • iW` from `‖V‖ • W = ‖W‖ • iV`
    show (‖p.2.2‖ : ℂ) * (-p.2.1) = (‖-p.2.1‖ : ℂ) * Complex.I * p.2.2
    rw [norm_neg]
    calc (‖p.2.2‖ : ℂ) * (-p.2.1)
        = Complex.I * ((‖p.2.2‖ : ℂ) * Complex.I * p.2.1) := by
          linear_combination (-((‖p.2.2‖ : ℂ) * p.2.1)) * Complex.I_sq
      _ = Complex.I * ((‖p.2.1‖ : ℂ) * p.2.2) := by rw [← heq]
      _ = (‖p.2.1‖ : ℂ) * Complex.I * p.2.2 := by ring
  · exact h3
  · exact h4
  · simpa using h2
  · simpa using h1

/-- **Flat `δ = 0` is a genuine square.**  Zero imbalance on
`FlatConfig γ d`, `d > 0`, forces `‖V‖ = ‖W‖ ≥ d > 0`, so the
point is an ordinary configuration at floor `d` with zero
imbalance.  Degenerate flat points have `δ = ±max ‖V‖ ‖W‖ ≠ 0`
instead. -/
theorem square_of_flat_imbalance_eq_zero {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d)
    (h0 : imbalance p = 0) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) := by
  have heq : ‖p.2.2‖ = ‖p.2.1‖ := by
    have h := h0
    unfold imbalance at h
    linarith
  have hfloor : d ≤ ‖p.2.1‖ := by
    have h := hp.1
    rw [heq, max_self] at h
    exact h
  exact square_of_imbalance_eq_zero hd
    (flatConfig_mem_config hd hp hfloor (heq ▸ hfloor)) h0

/-- Under square exclusion the imbalance never vanishes on the
diameter-floored compactification, flat boundary included.  This
is what makes imbalance sign constant along loops and
homotopies in `FlatConfig`. -/
theorem imbalance_ne_zero_of_no_square {d : ℝ} (hd : 0 < d)
    (miss : ¬ SquarePeg.Exchange.HasCenteredSquare (range γ))
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    imbalance p ≠ 0 :=
  fun h0 => miss (square_of_flat_imbalance_eq_zero hd hp h0)

/-- Flat boundary points are never alternating: if `V = 0` the
first two endpoint parameters coincide and `orderSign = 0`; if
`W = 0` the last two coincide and `orderSign` is a square.  So
an alternating restriction would exclude exactly the flat
escape, which is why `H_cyc` is stated on all of `FlatConfig`. -/
theorem not_alternating_of_flat_boundary
    (hγ : Continuous γ) (hin : Function.Injective γ)
    {p : ℂ × ℂ × ℂ} (hflat : p.2.1 = 0 ∨ p.2.2 = 0) :
    ¬ Alternating hγ hin p := by
  intro halt
  unfold Alternating orderSign at halt
  rcases hflat with hV | hW
  · have : param hγ hin (p.1 + p.2.1) = param hγ hin (p.1 - p.2.1) := by
      rw [hV]; simp
    rw [this] at halt
    simp [orient] at halt
  · have : param hγ hin (p.1 + p.2.2) = param hγ hin (p.1 - p.2.2) := by
      rw [hW]; simp
    rw [this] at halt
    exact not_lt.mpr (mul_self_nonneg _) halt

theorem isClosed_flatConfig (hγ : Continuous γ) (d : ℝ) :
    IsClosed (FlatConfig γ d) := by
  have hrange : IsClosed (range γ) := (isCompact_range hγ).isClosed
  have hV : Continuous (fun p : ℂ × ℂ × ℂ => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hW : Continuous (fun p : ℂ × ℂ × ℂ => p.2.2) :=
    continuous_snd.comp continuous_snd
  unfold FlatConfig
  simp only [setOf_and]
  refine (isClosed_le continuous_const (hV.norm.max hW.norm)).inter
    ((isClosed_eq ((Complex.continuous_ofReal.comp hV.norm).mul hW)
      (((Complex.continuous_ofReal.comp hW.norm).mul
        continuous_const).mul hV)).inter
    ((hrange.preimage (continuous_fst.add hV)).inter
    ((hrange.preimage (continuous_fst.sub hV)).inter
    ((hrange.preimage (continuous_fst.add hW)).inter
    (hrange.preimage (continuous_fst.sub hW))))))

/-- The diameter-floored compactification is compact: closed,
and all coordinates are averages/differences of points of the
compact curve, exactly as for `Config`. -/
theorem isCompact_flatConfig (hγ : Continuous γ) (d : ℝ) :
    IsCompact (FlatConfig γ d) := by
  obtain ⟨M, hM⟩ := (isCompact_range hγ).isBounded.subset_closedBall (0 : ℂ)
  have hbound : ∀ z ∈ range γ, ‖z‖ ≤ M := by
    intro z hz
    have := hM hz
    simpa [Metric.mem_closedBall, dist_eq_norm] using this
  have hsub : FlatConfig γ d ⊆ Metric.closedBall (0 : ℂ) M ×ˢ
      (Metric.closedBall (0 : ℂ) M ×ˢ Metric.closedBall (0 : ℂ) M) := by
    rintro p ⟨-, -, h1, h2, h3, h4⟩
    have hZ : ‖p.1‖ ≤ M := by
      have key : 2 * ‖p.1‖ ≤ 2 * M := by
        calc 2 * ‖p.1‖ = ‖(p.1 + p.2.1) + (p.1 - p.2.1)‖ := by
              rw [show (p.1 + p.2.1) + (p.1 - p.2.1) = 2 * p.1 from by ring]
              simp [norm_mul]
          _ ≤ ‖p.1 + p.2.1‖ + ‖p.1 - p.2.1‖ := norm_add_le _ _
          _ ≤ M + M := add_le_add (hbound _ h1) (hbound _ h2)
          _ = 2 * M := by ring
      linarith
    have hV : ‖p.2.1‖ ≤ M := by
      have key : 2 * ‖p.2.1‖ ≤ 2 * M := by
        calc 2 * ‖p.2.1‖ = ‖(p.1 + p.2.1) - (p.1 - p.2.1)‖ := by
              rw [show (p.1 + p.2.1) - (p.1 - p.2.1) = 2 * p.2.1 from by ring]
              simp [norm_mul]
          _ ≤ ‖p.1 + p.2.1‖ + ‖p.1 - p.2.1‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hbound _ h1) (hbound _ h2)
          _ = 2 * M := by ring
      linarith
    have hW : ‖p.2.2‖ ≤ M := by
      have key : 2 * ‖p.2.2‖ ≤ 2 * M := by
        calc 2 * ‖p.2.2‖ = ‖(p.1 + p.2.2) - (p.1 - p.2.2)‖ := by
              rw [show (p.1 + p.2.2) - (p.1 - p.2.2) = 2 * p.2.2 from by ring]
              simp [norm_mul]
          _ ≤ ‖p.1 + p.2.2‖ + ‖p.1 - p.2.2‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hbound _ h3) (hbound _ h4)
          _ = 2 * M := by ring
      linarith
    exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hZ,
      by simpa [Metric.mem_closedBall, dist_eq_norm] using hV,
      by simpa [Metric.mem_closedBall, dist_eq_norm] using hW⟩
  exact ((isCompact_closedBall (0 : ℂ) M).prod
    ((isCompact_closedBall (0 : ℂ) M).prod
      (isCompact_closedBall (0 : ℂ) M))).of_isClosed_subset
    (isClosed_flatConfig hγ d) hsub

/-! ## Direction on the compactification -/

/-- Unnormalized direction vector `V - iW`.  For a non-flat
configuration `W = r • iV` this is `(1 + r) • V`, so its
direction is the first diagonal's; at the flat boundary it is
`V` (if `W = 0`) or `-iW` (if `V = 0`). -/
def dirVec (p : ℂ × ℂ × ℂ) : ℂ := p.2.1 - Complex.I * p.2.2

theorem continuous_dirVec : Continuous dirVec := by
  unfold dirVec
  exact (continuous_fst.comp continuous_snd).sub
    (continuous_const.mul (continuous_snd.comp continuous_snd))

/-- The direction vector never vanishes at a positive diameter
floor: `V = iW` forces `‖V‖ = ‖W‖`, and then the polynomial
relation gives `‖V‖ • W = -‖V‖ • W` with `‖V‖ ≥ d > 0`, so
`W = 0` and `V = 0`, contradicting the floor. -/
theorem dirVec_ne_zero_of_mem_flatConfig {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    dirVec p ≠ 0 := by
  intro hzero
  obtain ⟨hmax, heq, -⟩ := hp
  have hVW : p.2.1 = Complex.I * p.2.2 := by
    have h : p.2.1 - Complex.I * p.2.2 = 0 := hzero
    exact sub_eq_zero.mp h
  have hnorm : ‖p.2.1‖ = ‖p.2.2‖ := by
    rw [hVW]
    simp
  have hVpos : 0 < ‖p.2.1‖ := by
    have h := hmax
    rw [← hnorm, max_self] at h
    exact lt_of_lt_of_le hd h
  have hW0 : p.2.2 = 0 := by
    have h1 : (‖p.2.1‖ : ℂ) * p.2.2 =
        -((‖p.2.1‖ : ℂ) * p.2.2) := by
      calc (‖p.2.1‖ : ℂ) * p.2.2
          = (‖p.2.2‖ : ℂ) * Complex.I * p.2.1 := heq
        _ = (‖p.2.1‖ : ℂ) * Complex.I * (Complex.I * p.2.2) := by
            rw [← hnorm, hVW]
        _ = -((‖p.2.1‖ : ℂ) * p.2.2) := by
            linear_combination ((‖p.2.1‖ : ℂ) * p.2.2) * Complex.I_sq
    have h2 : (‖p.2.1‖ : ℂ) * p.2.2 = 0 := by
      linear_combination h1 / 2
    have hVne : (‖p.2.1‖ : ℂ) ≠ 0 := by exact_mod_cast hVpos.ne'
    exact (mul_eq_zero.mp h2).resolve_left hVne
  rw [hW0] at hVW
  simp at hVW
  exact hVpos.ne' (by rw [hVW]; simp)

/-- Normalized direction `(V - iW) / ‖V - iW‖`, a unit complex
number on `FlatConfig γ d` for `d > 0`. -/
def flatDir (p : ℂ × ℂ × ℂ) : ℂ :=
  (‖dirVec p‖ : ℂ)⁻¹ * dirVec p

theorem norm_flatDir {d : ℝ} (hd : 0 < d) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ FlatConfig γ d) : ‖flatDir p‖ = 1 := by
  have hpos : 0 < ‖dirVec p‖ :=
    norm_pos_iff.mpr (dirVec_ne_zero_of_mem_flatConfig hd hp)
  simp [flatDir, abs_of_pos hpos, hpos.ne']

theorem continuousOn_flatDir {d : ℝ} (hd : 0 < d) :
    ContinuousOn flatDir (FlatConfig γ d) := by
  unfold flatDir
  apply ContinuousOn.mul
  · apply ContinuousOn.inv₀
    · exact Complex.continuous_ofReal.comp_continuousOn
        continuous_dirVec.norm.continuousOn
    · intro p hp
      have hpos : 0 < ‖dirVec p‖ :=
        norm_pos_iff.mpr (dirVec_ne_zero_of_mem_flatConfig hd hp)
      exact_mod_cast hpos.ne'
  · exact continuous_dirVec.continuousOn

/-- The quarter-turn rotates the direction by `i`, flat boundary
included: `dirVec (step p) = i • dirVec p`. -/
theorem flatDir_step (p : ℂ × ℂ × ℂ) :
    flatDir (step p) = Complex.I * flatDir p := by
  have hvec : dirVec (step p) = Complex.I * dirVec p := by
    show p.2.2 - Complex.I * (-p.2.1) =
      Complex.I * (p.2.1 - Complex.I * p.2.2)
    linear_combination p.2.2 * Complex.I_sq
  unfold flatDir
  rw [hvec]
  simp only [norm_mul, Complex.norm_I, one_mul]
  ring


/-! ## Winding parity via square-root lifts -/

/-- A direction loop has **odd winding parity** when it has no
continuous square root.  For a loop of genuine integer degree
this is exactly odd degree; the parity formulation is what the
`H_cyc` argument needs, and it is provable with the available
API (Mathlib v4.20.0 has no circle degree and no covering-map
structure on `Circle.exp`). -/
def OddWinding (F : Circle → Circle) : Prop :=
  ¬ ∃ g : Circle → Circle, Continuous g ∧ ∀ z, g z ^ 2 = F z

theorem not_oddWinding_const (w : Circle) :
    ¬ OddWinding (fun _ => w) := by
  intro hodd
  apply hodd
  refine ⟨fun _ => Circle.exp (Complex.arg (w : ℂ) / 2),
    continuous_const, fun _ => ?_⟩
  rw [pow_two, ← Circle.exp_add]
  have harg : Complex.arg (w : ℂ) / 2 + Complex.arg (w : ℂ) / 2 =
      Complex.arg (w : ℂ) := by ring
  rw [harg, Circle.exp_arg]

/-- Antipode on `Circle` (which has no `Neg` instance). -/
def negCircle (z : Circle) : Circle :=
  ⟨-(z : ℂ), mem_sphere_zero_iff_norm.mpr (by
    simp [mem_sphere_zero_iff_norm.mp z.2])⟩

@[simp] theorem coe_negCircle (z : Circle) :
    (negCircle z : ℂ) = -(z : ℂ) := rfl

theorem negCircle_negCircle (z : Circle) :
    negCircle (negCircle z) = z :=
  Subtype.ext (by simp)

theorem continuous_negCircle : Continuous negCircle :=
  Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _

/-- The identity loop has odd winding parity.  Elementary
proof: a square root `g` of the identity would give
`h z = g (-z) / g z` with `h z ^ 2 = -1`, so `h` takes values
in the discrete set `{i, -i}` and is constant by connectedness,
but `h (-z) = (h z)⁻¹ = -h z`, contradiction. -/
theorem oddWinding_id : OddWinding (fun z : Circle => z) := by
  rintro ⟨g, hg, hg2⟩
  set h : Circle → Circle := fun z => g (negCircle z) / g z with hh
  have hhcont : Continuous h :=
    (hg.comp continuous_negCircle).div' hg
  have hg2' : ∀ z, g z ^ 2 = z := hg2
  have hh2 : ∀ z, h z ^ 2 = negCircle 1 := by
    intro z
    rw [hh]
    simp only [div_pow, hg2']
    apply Subtype.ext
    simp [div_eq_iff (Circle.coe_ne_zero z)]
  have hval : ∀ z, h z = Countermodel.iCircle ∨
      h z = negCircle Countermodel.iCircle := by
    intro z
    have hw2 : ((h z : Circle) : ℂ) ^ 2 = -1 := by
      have h1 := congrArg (fun w : Circle => (w : ℂ)) (hh2 z)
      simpa using h1
    have hfactor : ((h z : ℂ) - Complex.I) * ((h z : ℂ) + Complex.I) = 0 := by
      linear_combination hw2 - Complex.I_sq
    rcases mul_eq_zero.mp hfactor with h1 | h1
    · left
      apply Subtype.ext
      have h2 : (h z : ℂ) = Complex.I := by linear_combination h1
      rw [h2]
      rfl
    · right
      apply Subtype.ext
      have h2 : (h z : ℂ) = -Complex.I := by linear_combination h1
      rw [h2]
      rfl
  have hinv : ∀ z, h (negCircle z) = (h z)⁻¹ := by
    intro z
    show g (negCircle (negCircle z)) / g (negCircle z) =
      (g (negCircle z) / g z)⁻¹
    rw [negCircle_negCircle, inv_div]
  have hi_ne : Countermodel.iCircle ≠ negCircle Countermodel.iCircle := by
    intro hcon
    have h1 := congrArg (fun w : Circle => (w : ℂ)) hcon
    simp only [Countermodel.coe_iCircle, coe_negCircle] at h1
    have h2 := congrArg Complex.im h1
    norm_num at h2
  haveI : ConnectedSpace Circle :=
    Function.Surjective.connectedSpace (f := Circle.exp)
      (fun z => ⟨_, Circle.exp_arg z⟩) Circle.exp.continuous
  have hclopen : IsClopen {z : Circle | h z = Countermodel.iCircle} := by
    constructor
    · exact isClosed_singleton.preimage hhcont
    · rw [← isClosed_compl_iff]
      have heq : {z : Circle | h z = Countermodel.iCircle}ᶜ =
          {z : Circle | h z = negCircle Countermodel.iCircle} := by
        ext z
        simp only [mem_compl_iff, mem_setOf_eq]
        constructor
        · intro hz
          rcases hval z with h1 | h1
          · exact absurd h1 hz
          · exact h1
        · intro hz h1
          rw [hz] at h1
          exact hi_ne h1.symm
      rw [heq]
      exact isClosed_singleton.preimage hhcont
  by_cases h1 : h 1 = Countermodel.iCircle
  · have huniv : {z : Circle | h z = Countermodel.iCircle} = univ :=
      hclopen.eq_univ ⟨1, h1⟩
    have hneg : h (negCircle 1) = Countermodel.iCircle := by
      have hmem : negCircle 1 ∈
          {z : Circle | h z = Countermodel.iCircle} := by
        rw [huniv]; exact mem_univ _
      exact hmem
    have h2 := hinv 1
    rw [h1, hneg] at h2
    apply hi_ne
    have hinv_i : Countermodel.iCircle⁻¹ =
        negCircle Countermodel.iCircle :=
      Subtype.ext (by simp)
    exact h2.trans hinv_i
  · have h1' : h 1 = negCircle Countermodel.iCircle := by
      rcases hval 1 with h' | h'
      · exact absurd h' h1
      · exact h'
    have hempty : {z : Circle | h z = Countermodel.iCircle} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z hz
      have huniv := hclopen.eq_univ ⟨z, hz⟩
      have hmem : (1 : Circle) ∈
          {z : Circle | h z = Countermodel.iCircle} := by
        rw [huniv]; exact mem_univ _
      exact h1 hmem
    have hneg : h (negCircle 1) = negCircle Countermodel.iCircle := by
      rcases hval (negCircle 1) with h' | h'
      · exfalso
        have hmem : negCircle 1 ∈
            {z : Circle | h z = Countermodel.iCircle} := h'
        rw [hempty] at hmem
        exact hmem
      · exact h'
    have h2 := hinv 1
    rw [h1', hneg] at h2
    apply hi_ne
    have hinv_neg_i : (negCircle Countermodel.iCircle)⁻¹ =
        Countermodel.iCircle :=
      Subtype.ext (by simp)
    exact (h2.trans hinv_neg_i).symm

/-- Multiplying a direction loop by a constant does not change
winding parity: a square root of the constant corrects either
way.  In particular the quarter-turn rotation of the direction
preserves parity. -/
theorem oddWinding_const_mul_iff (c : Circle) (F : Circle → Circle) :
    OddWinding (fun z => c * F z) ↔ OddWinding F := by
  set c0 : Circle := Circle.exp (Complex.arg (c : ℂ) / 2) with hc0
  have hc02 : c0 ^ 2 = c := by
    rw [hc0, pow_two, ← Circle.exp_add]
    have : Complex.arg (c : ℂ) / 2 + Complex.arg (c : ℂ) / 2 =
        Complex.arg (c : ℂ) := by ring
    rw [this, Circle.exp_arg]
  constructor
  · intro hodd ⟨g, hg, hg2⟩
    apply hodd
    refine ⟨fun z => c0 * g z, continuous_const.mul hg, fun z => ?_⟩
    rw [mul_pow, hc02, hg2]
  · intro hodd ⟨g, hg, hg2⟩
    apply hodd
    refine ⟨fun z => c0⁻¹ * g z, continuous_const.mul hg, fun z => ?_⟩
    rw [mul_pow, inv_pow, hc02, hg2, ← mul_assoc, inv_mul_cancel,
      one_mul]

/-- **Winding parity is homotopy invariant.**  The proof is the
clopen/correction argument of `RelativePhase.essential_homotopy`
with square roots in place of real lifts: near a fixed parameter
the quotient of the two direction loops is slit-plane-valued,
hence has a continuous square root correcting one loop to the
other, so existence of a square root is locally constant in the
homotopy parameter, and `I` is connected. -/
theorem oddWinding_homotopy {F G : Circle → Circle}
    (H : I × Circle → Circle) (hH : Continuous H)
    (hF : ∀ z, H (0, z) = F z) (hG : ∀ z, H (1, z) = G z) :
    OddWinding F ↔ OddWinding G := by
  have hcoe : Continuous (fun w : Circle => (w : ℂ)) :=
    continuous_subtype_val
  set S := {t : I | OddWinding (fun z => H (t, z))} with hS
  have local_eq (t : I) : ∃ U : Set I, IsOpen U ∧ t ∈ U ∧
      ∀ s ∈ U, (t ∈ S ↔ s ∈ S) := by
    let Q := fun p : I × Circle => H p / H (t, p.2)
    have hQ : Continuous Q :=
      hH.div' (hH.comp (continuous_const.prodMk continuous_snd))
    let V := {p : I × Circle | (Q p : ℂ) ∈ Complex.slitPlane}
    have hV : IsOpen V :=
      Complex.isOpen_slitPlane.preimage (hcoe.comp hQ)
    have hsub : ({t} : Set I) ×ˢ (univ : Set Circle) ⊆ V := by
      rintro ⟨s, x⟩ ⟨hs, -⟩
      have he : s = t := hs
      subst s
      change ((H (t, x) / H (t, x) : Circle) : ℂ) ∈ Complex.slitPlane
      rw [div_self', Circle.coe_one]
      exact Complex.one_mem_slitPlane
    obtain ⟨U, W, ho, -, ht, hw, hi⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hV hsub
    refine ⟨U, ho, ht (mem_singleton t), ?_⟩
    intro s hs
    have hcQ : Continuous (fun z => Q (s, z)) :=
      hQ.comp (continuous_const.prodMk continuous_id)
    have hsl : ∀ z, (Q (s, z) : ℂ) ∈ Complex.slitPlane :=
      fun z => hi (show (s, z) ∈ U ×ˢ W from ⟨hs, hw (mem_univ z)⟩)
    have harg : Continuous (fun z => Complex.arg (Q (s, z) : ℂ)) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact ContinuousAt.comp'
        (f := fun w => ((Q (s, w) : Circle) : ℂ)) (x := z)
        (Complex.continuousAt_arg (hsl z))
        (hcoe.comp hcQ).continuousAt
    -- The correcting square root of the quotient loop.
    set hcorr : Circle → Circle :=
      fun z => Circle.exp (Complex.arg (Q (s, z) : ℂ) / 2) with hhcorr
    have hhcont : Continuous hcorr :=
      Circle.exp.continuous.comp (harg.div_const 2)
    have hh2 : ∀ z, hcorr z ^ 2 = Q (s, z) := by
      intro z
      rw [hhcorr, pow_two, ← Circle.exp_add]
      have harg2 : Complex.arg (Q (s, z) : ℂ) / 2 +
          Complex.arg (Q (s, z) : ℂ) / 2 =
          Complex.arg (Q (s, z) : ℂ) := by ring
      rw [harg2, Circle.exp_arg]
    have hQs : ∀ z, Q (s, z) * H (t, z) = H (s, z) := by
      intro z
      show H (s, z) / H (t, z) * H (t, z) = H (s, z)
      exact div_mul_cancel _ _
    constructor
    · intro htodd hsodd
      apply htodd
      obtain ⟨g, hg, hg2⟩ := hsodd
      refine ⟨fun z => (hcorr z)⁻¹ * g z,
        (hhcont.inv).mul hg, fun z => ?_⟩
      show ((hcorr z)⁻¹ * g z) ^ 2 = H (t, z)
      have hg2' : ∀ w, g w ^ 2 = H (s, w) := hg2
      rw [mul_pow, inv_pow, hh2, hg2', ← hQs z, inv_mul_cancel_left]
    · intro hsodd htodd
      apply hsodd
      obtain ⟨g, hg, hg2⟩ := htodd
      refine ⟨fun z => hcorr z * g z, hhcont.mul hg, fun z => ?_⟩
      show (hcorr z * g z) ^ 2 = H (s, z)
      have hg2' : ∀ w, g w ^ 2 = H (t, w) := hg2
      rw [mul_pow, hh2, hg2']
      exact hQs z
  have hcl : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_forall_mem_open.mpr
      intro t ht
      obtain ⟨U, ho, hu, he⟩ := local_eq t
      exact ⟨U, fun s hs h => ht ((he s hs).mpr h), ho, hu⟩
    · apply isOpen_iff_forall_mem_open.mpr
      intro t ht
      obtain ⟨U, ho, hu, he⟩ := local_eq t
      exact ⟨U, fun s hs => (he s hs).mp ht, ho, hu⟩
  constructor
  · intro hFodd
    have h0 : (0 : I) ∈ S := by
      change OddWinding (fun z => H (0, z))
      rw [funext hF]
      exact hFodd
    have h1 : (1 : I) ∈ S := by
      rw [hcl.eq_univ ⟨0, h0⟩]
      exact mem_univ 1
    change OddWinding (fun z => H (1, z)) at h1
    rwa [funext hG] at h1
  · intro hGodd
    have h1 : (1 : I) ∈ S := by
      change OddWinding (fun z => H (1, z))
      rw [funext hG]
      exact hGodd
    have h0 : (0 : I) ∈ S := by
      rw [hcl.eq_univ ⟨1, h1⟩]
      exact mem_univ 0
    change OddWinding (fun z => H (0, z)) at h0
    rwa [funext hF] at h0


/-! ## Loops in the compactification and their direction parity -/

/-- Direction loop of a loop in `FlatConfig γ d`. -/
def dirLoop {d : ℝ} (hd : 0 < d)
    (l : Circle → ↥(FlatConfig γ d)) : Circle → Circle :=
  fun z => ⟨flatDir (l z).1,
    mem_sphere_zero_iff_norm.mpr (norm_flatDir hd (l z).2)⟩

theorem continuous_dirLoop {d : ℝ} (hd : 0 < d)
    {l : Circle → ↥(FlatConfig γ d)} (hl : Continuous l) :
    Continuous (dirLoop hd l) :=
  Continuous.subtype_mk
    ((continuousOn_flatDir hd).comp_continuous
      (continuous_subtype_val.comp hl) (fun z => (l z).2)) _

/-- Quarter-turn of a loop, pointwise. -/
def stepLoop {d : ℝ} (l : Circle → ↥(FlatConfig γ d)) :
    Circle → ↥(FlatConfig γ d) :=
  fun z => ⟨step (l z).1, step_mem_flatConfig (l z).2⟩

theorem continuous_stepLoop {d : ℝ}
    {l : Circle → ↥(FlatConfig γ d)} (hl : Continuous l) :
    Continuous (stepLoop l) :=
  Continuous.subtype_mk
    (continuous_step.comp (continuous_subtype_val.comp hl)) _

/-- The direction loop of the quarter-turned loop is the
direction loop rotated by `i`. -/
theorem dirLoop_stepLoop {d : ℝ} (hd : 0 < d)
    (l : Circle → ↥(FlatConfig γ d)) :
    dirLoop hd (stepLoop l) =
      fun z => Countermodel.iCircle * dirLoop hd l z := by
  funext z
  apply Subtype.ext
  show flatDir (step (l z).1) =
    ((Countermodel.iCircle * dirLoop hd l z : Circle) : ℂ)
  rw [flatDir_step]
  simp [dirLoop]

theorem oddWinding_dirLoop_stepLoop {d : ℝ} (hd : 0 < d)
    (l : Circle → ↥(FlatConfig γ d)) :
    OddWinding (dirLoop hd (stepLoop l)) ↔
      OddWinding (dirLoop hd l) := by
  rw [dirLoop_stepLoop]
  exact oddWinding_const_mul_iff _ _

/-- Homotopy of loops through the diameter-floored
compactification. -/
def LoopHomotopic {d : ℝ} (l m : Circle → ↥(FlatConfig γ d)) :
    Prop :=
  ∃ H : I × Circle → ↥(FlatConfig γ d), Continuous H ∧
    (∀ z, H (0, z) = l z) ∧ ∀ z, H (1, z) = m z

/-- Direction winding parity is invariant under loop homotopy
through `FlatConfig`. -/
theorem oddWinding_dirLoop_of_homotopic {d : ℝ} (hd : 0 < d)
    {l m : Circle → ↥(FlatConfig γ d)}
    (hhom : LoopHomotopic l m) :
    OddWinding (dirLoop hd l) ↔ OddWinding (dirLoop hd m) := by
  obtain ⟨H, hH, h0, h1⟩ := hhom
  let Hdir : I × Circle → Circle :=
    fun p => ⟨flatDir (H p).1,
      mem_sphere_zero_iff_norm.mpr (norm_flatDir hd (H p).2)⟩
  have hHdir : Continuous Hdir :=
    Continuous.subtype_mk
      ((continuousOn_flatDir hd).comp_continuous
        (continuous_subtype_val.comp hH) (fun p => (H p).2)) _
  apply oddWinding_homotopy Hdir hHdir
  · intro z
    apply Subtype.ext
    show flatDir (H (0, z)).1 = flatDir (l z).1
    rw [h0]
  · intro z
    apply Subtype.ext
    show flatDir (H (1, z)).1 = flatDir (m z).1
    rw [h1]

/-- Imbalance sign is constant along a path in `FlatConfig`
under square exclusion, since the imbalance never vanishes
there (flat boundary included). -/
theorem imbalance_pos_iff_of_homotopic {d : ℝ} (hd : 0 < d)
    (miss : ¬ SquarePeg.Exchange.HasCenteredSquare (range γ))
    {l m : Circle → ↥(FlatConfig γ d)}
    (hhom : LoopHomotopic l m) (z : Circle) :
    0 < imbalance (l z).1 ↔ 0 < imbalance (m z).1 := by
  obtain ⟨H, hH, h0, h1⟩ := hhom
  set φ : I → ℝ := fun t => imbalance (H (t, z)).1 with hφ
  have hφcont : Continuous φ :=
    continuous_imbalance.comp
      (continuous_subtype_val.comp
        (hH.comp (continuous_id.prodMk continuous_const)))
  have hφne : ∀ t, φ t ≠ 0 :=
    fun t => imbalance_ne_zero_of_no_square hd miss (H (t, z)).2
  have hsign : (0 < φ 0) ↔ 0 < φ 1 := by
    constructor <;> intro hpos
    · by_contra hnot
      have hneg : φ 1 < 0 :=
        lt_of_le_of_ne (le_of_not_gt hnot) (hφne 1)
      obtain ⟨t, -, ht0⟩ :=
        isPreconnected_univ.intermediate_value (mem_univ 1)
          (mem_univ 0) hφcont.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0) from
            ⟨le_of_lt hneg, le_of_lt hpos⟩)
      exact hφne t ht0
    · by_contra hnot
      have hneg : φ 0 < 0 :=
        lt_of_le_of_ne (le_of_not_gt hnot) (hφne 0)
      obtain ⟨t, -, ht0⟩ :=
        isPreconnected_univ.intermediate_value (mem_univ 0)
          (mem_univ 1) hφcont.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (φ 0) (φ 1) from
            ⟨le_of_lt hneg, le_of_lt hpos⟩)
      exact hφne t ht0
  have e0 : φ 0 = imbalance (l z).1 := by
    show imbalance (H (0, z)).1 = imbalance (l z).1
    rw [h0]
  have e1 : φ 1 = imbalance (m z).1 := by
    show imbalance (H (1, z)).1 = imbalance (m z).1
    rw [h1]
  rwa [e0, e1] at hsign

/-! ## The `H_cyc` hypothesis and the conditional -/

/-- **`H_cyc`**: finitely many loops in the diameter-floored
compactification `FlatConfig γ d`, permuted up to homotopy by
the quarter-turn, with odd total direction winding parity.

No alternating restriction, no disjointness, no coverage of
`FlatConfig` is assumed — this is the weakest form recorded in
the research note.  Realizability for an arbitrary continuous
Jordan curve is open and would imply Toeplitz
(`square_of_hcyc`). -/
def HCyc (γ : Circle → ℂ) {d : ℝ} (hd : 0 < d) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (l : ι → Circle → ↥(FlatConfig γ d)) (perm : Equiv.Perm ι),
    (∀ i, Continuous (l i)) ∧
    (∀ i, LoopHomotopic (stepLoop (l i)) (l (perm i))) ∧
    ∃ s : Finset ι,
      (∀ i, i ∈ s ↔ OddWinding (dirLoop hd (l i))) ∧ Odd s.card


/-- **`H_cyc` implies a square.**  Under square exclusion each
loop has a definite imbalance sign (the imbalance never
vanishes on `FlatConfig`, flat boundary included); the
quarter-turn flips the sign; homotopy through `FlatConfig`
preserves both the sign and the direction winding parity.  So
the permutation pairs odd-winding positive loops with
odd-winding negative loops, the total odd count is even, and
`H_cyc`'s oddness is contradicted.

This is a conditional: realizability of `H_cyc` for an
arbitrary continuous Jordan curve is open and would imply
Toeplitz.  C4/ROOT remain open. -/
theorem square_of_hcyc {d : ℝ} (hd : 0 < d) (h : HCyc γ hd) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) := by
  classical
  by_contra miss
  obtain ⟨ι, _, _, l, perm, -, hperm, s, hs, hodd⟩ := h
  -- Sign of each loop, read at the basepoint `1 : Circle`.
  set pos : ι → Prop := fun i => 0 < imbalance (l i 1).1 with hpos_def
  have hne : ∀ i, imbalance (l i 1).1 ≠ 0 :=
    fun i => imbalance_ne_zero_of_no_square hd miss (l i 1).2
  have hsign_flip : ∀ i, pos (perm i) ↔ ¬ pos i := by
    intro i
    have hsign := imbalance_pos_iff_of_homotopic hd miss
      (hperm i) (1 : Circle)
    -- `hsign : 0 < imbalance (stepLoop (l i) 1).1 ↔ pos (perm i)`
    have hstep : imbalance (stepLoop (l i) 1).1 =
        -imbalance (l i 1).1 := imbalance_step _
    constructor
    · intro hposi hposi'
      have : 0 < imbalance (stepLoop (l i) 1).1 := hsign.mpr hposi
      rw [hstep] at this
      exact absurd hposi' (not_lt.mpr (le_of_lt (by linarith : imbalance (l i 1).1 < 0)))
    · intro hnot
      apply hsign.mp
      rw [hstep]
      have hneg : imbalance (l i 1).1 < 0 :=
        lt_of_le_of_ne (le_of_not_gt hnot) (hne i)
      linarith
  have hodd_pres : ∀ i,
      OddWinding (dirLoop hd (l (perm i))) ↔
        OddWinding (dirLoop hd (l i)) :=
    fun i => (oddWinding_dirLoop_of_homotopic hd (hperm i)).symm.trans
      (oddWinding_dirLoop_stepLoop hd (l i))
  -- Partition the odd-winding index set by sign; `perm` swaps
  -- the two parts.
  set A := s.filter (fun i => pos i) with hA
  set B := s.filter (fun i => ¬ pos i) with hB
  have hcardAB : A.card = B.card := by
    apply Finset.card_bij (fun i _ => perm i)
    · intro i hi
      simp only [hA, Finset.mem_filter] at hi
      simp only [hB, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hs] at hi ⊢
        exact (hodd_pres i).mpr hi.1
      · exact fun hposi => (hsign_flip i).mp hposi hi.2
    · intro i _ j _ hij
      exact perm.injective hij
    · intro j hj
      simp only [hB, Finset.mem_filter] at hj
      refine ⟨perm.symm j, ?_, by simp⟩
      simp only [hA, Finset.mem_filter]
      constructor
      · rw [hs] at hj ⊢
        have h1 := (hodd_pres (perm.symm j)).mp
        simp only [Equiv.apply_symm_apply] at h1
        exact h1 hj.1
      · by_cases hposi : pos (perm.symm j)
        · exact hposi
        · exfalso
          have h2 : pos j := by
            have h3 := (hsign_flip (perm.symm j)).mpr hposi
            rwa [Equiv.apply_symm_apply] at h3
          exact hj.2 h2
  have hcard : s.card = A.card + B.card := by
    rw [hA, hB]
    exact (Finset.filter_card_add_filter_neg_card_eq_card
      (s := s) (p := fun i => pos i)).symm
  obtain ⟨k, hk⟩ := hodd
  omega

/-- The countermodel's sign-class loops each have odd winding
and are exchanged by `τ`, with total odd count `2`: the oddness
in `H_cyc` is essential extra input, not a consequence of the
abstract direction/sign data. -/
theorem countermodel_oddWinding_dir_loop (b : Bool) :
    OddWinding (fun z : Circle =>
      (⟨Countermodel.dir (z, b), by
        simp [Countermodel.dir]⟩ : Circle)) :=
  oddWinding_id


/-- `H_cyc` is not vacuous: it holds for the unit circle itself
(where squares of course exist), via the single loop
`z ↦ (0, z, iz)`, whose direction loop is the identity and
whose quarter-turn is the same loop rotated by `i`, hence
homotopic to it through rotations. -/
theorem hcyc_unit_circle :
    HCyc (fun z : Circle => (z : ℂ)) (d := 1) one_pos := by
  have hmem : ∀ z : Circle,
      (0, (z : ℂ), Complex.I * (z : ℂ)) ∈
        FlatConfig (fun w : Circle => (w : ℂ)) 1 := by
    intro z
    have hz : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    refine ⟨by simp [hz], by simp [hz], ⟨z, by simp⟩,
      ⟨negCircle z, by simp⟩, ⟨Countermodel.iCircle * z, by simp⟩,
      ⟨negCircle (Countermodel.iCircle * z), by simp⟩⟩
  set l : Circle → ↥(FlatConfig (fun w : Circle => (w : ℂ)) 1) :=
    fun z => ⟨(0, (z : ℂ), Complex.I * (z : ℂ)), hmem z⟩ with hl
  have hlcont : Continuous l :=
    Continuous.subtype_mk
      (continuous_const.prodMk
        (continuous_subtype_val.prodMk
          (continuous_const.mul continuous_subtype_val))) _
  have hdir : dirLoop one_pos l = fun z : Circle => z := by
    funext z
    apply Subtype.ext
    show flatDir (0, (z : ℂ), Complex.I * (z : ℂ)) = (z : ℂ)
    have hz : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hvec : dirVec (0, (z : ℂ), Complex.I * (z : ℂ)) =
        2 * (z : ℂ) := by
      show (z : ℂ) - Complex.I * (Complex.I * (z : ℂ)) = 2 * (z : ℂ)
      linear_combination (-(z : ℂ)) * Complex.I_sq
    unfold flatDir
    rw [hvec]
    simp [hz]
  refine ⟨Unit, inferInstance, inferInstance, fun _ => l, 1,
    fun _ => hlcont, ?_, {()}, ?_, by simp⟩
  · intro _
    refine ⟨fun p => l (Circle.exp ((1 - (p.1 : ℝ)) * (Real.pi / 2)) * p.2),
      ?_, ?_, ?_⟩
    · apply hlcont.comp
      exact (Circle.exp.continuous.comp
        (((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).mul
          continuous_const))).mul continuous_snd
    · intro z
      have hexp : Circle.exp ((1 - ((0 : I) : ℝ)) * (Real.pi / 2)) =
          Countermodel.iCircle := by
        apply Subtype.ext
        simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
      show l (Circle.exp ((1 - ((0 : I) : ℝ)) * (Real.pi / 2)) * z) =
        stepLoop l z
      rw [hexp]
      apply Subtype.ext
      show (0, ((Countermodel.iCircle * z : Circle) : ℂ),
          Complex.I * ((Countermodel.iCircle * z : Circle) : ℂ)) =
        step (0, (z : ℂ), Complex.I * (z : ℂ))
      simp only [step, Circle.coe_mul, Countermodel.coe_iCircle]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      rw [← mul_assoc, Complex.I_mul_I]
      simp
    · intro z
      have hexp : Circle.exp ((1 - ((1 : I) : ℝ)) * (Real.pi / 2)) = 1 := by
        simp
      show l (Circle.exp ((1 - ((1 : I) : ℝ)) * (Real.pi / 2)) * z) = l z
      rw [hexp, one_mul]
  · intro i
    cases i
    simp only [Finset.mem_singleton]
    constructor
    · intro _
      rw [hdir]
      exact oddWinding_id
    · intro _
      trivial

end SquarePeg.FlatCycle
end
