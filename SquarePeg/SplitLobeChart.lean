import SquarePeg.SplitLobe
import SquarePeg.RhoAlphaConstruction
import SquarePeg.LiftRedundancy
import SquarePeg.ChordDegree

/-!
# Chart-bundle lift existence for the split-lobe polygon

Fifty-first pass (December 25).  Collin chose "Chart-bundle
lift existence for split-lobe".  Pass 49 gave the split-lobe
polygon an unconditional `Reading`; pass 44 reduced
`ChartData`, given the curve hypotheses, to `TwoLifts` (an
`α` extension paired with the `χ`/`ψ` lifts, `ρ =
windingRho` constructed); pass 43 showed `α` exists iff
there is a winding-`1` point; pass 46 named the three
filling identities (`ChordDegreeOne`, `ExteriorFilling`,
`InteriorFilling`) that `TwoLifts` implies.

Pass criteria, stated in advance.  Close: `ChartData` /
`TwoLifts` constructed for the split-lobe `γ` (first
explicit polygon with `Sectors + Calibrated`).  Kill: a lift
field or monodromy identity fails exactly.  Conditional:
the maximal subset constructed, with the remaining exact
identities named.

Outcome: conditional.  The winding-`1` points are
constructed (`winding_P`, `winding_P_mul_Rsl`), hence the
`α` extension exists (`alphaExtension_splitLobe`) and both
predictions are strictly interior for `windingRho`
(`windingRho_P_pos`, `windingRho_P_mul_Rsl_pos`).  The
`χ`/`ψ` lifts are not constructed: they are the Jordan
content (interior contraction / exterior collar), and
`chartData_splitLobe_iff_twoLifts` names the exact
remainder.  The chord degree identity is verified exactly
in the script only, not formalized here.

Method for the winding computations: quadrant tracking.  On an affine segment avoiding the origin the
argument change has the sign of the endpoint determinant
and magnitude `< π`; at each vertex the argument lies in a
known quadrant interval of length `π/2`.  Those two facts
determine the integer copy of the lift at the next vertex
uniquely, so the total change is read off an exact
`ℤ[√3]` sign table (mirrored in
`research/2026-12-25-split-lobe-chart.py`).

Route (2), C4, and ROOT remain open.  Split-lobe still
fails `NoExtra` and `T`-joining, so no `UnitPair`
promotion follows from anything here.
-/

noncomputable section
namespace SquarePeg.SplitLobeChart
open Set Real Mirror Encounter ChartBundle PolygonChart
  RhoAlphaConstruction LiftRedundancy ChordDegree SplitLobe
  AlignedIncidence
  Topology Filter
open scoped unitInterval ComplexConjugate

/-! ## Affine segment argument change -/

private theorem coe_bearing' {z : ℂ} (hz : z ≠ 0) :
    (bearing z : ℂ) = z / (‖z‖ : ℂ) := by
  apply (eq_div_iff
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).2
  rw [mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Sine of the lift difference along a clear path is the
normalized determinant against the starting point. -/
private theorem sin_lift_sub {u : I → ℂ} {l : I → ℝ}
    (hl : Reads u l) (hu : ∀ s, u s ≠ 0) (s : I) :
    Real.sin (l s - l 0)
      = det2 (u 0) (u s) / (‖u 0‖ * ‖u s‖) := by
  have hu0 : u 0 ≠ 0 := hu 0
  have hus : u s ≠ 0 := hu s
  have hexp : Circle.exp (l s - l 0)
      = bearing (u s) / bearing (u 0) := by
    rw [Circle.exp_sub, hl.2, hl.2]
  have h := congrArg (fun z : Circle => (z : ℂ).im) hexp
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h
  rw [h, Circle.coe_div, coe_bearing' hus, coe_bearing' hu0]
  have h0 : (0 : ℝ) < ‖u 0‖ := norm_pos_iff.mpr hu0
  have hs' : (0 : ℝ) < ‖u s‖ := norm_pos_iff.mpr hus
  rw [eq_div_iff (mul_pos h0 hs').ne']
  have hn0 : Complex.normSq (u 0) = ‖u 0‖ ^ 2 :=
    Complex.normSq_eq_norm_sq _
  have hns : Complex.normSq (u s) = ‖u s‖ ^ 2 :=
    Complex.normSq_eq_norm_sq _
  simp [det2, Complex.div_re, Complex.div_im,
    Complex.normSq_div, Complex.normSq_ofReal, hn0, hns]
  field_simp
  ring

/-- On an affine segment avoiding the origin, the argument
change lies in `(0, π)` when the endpoint determinant is
positive: the sine of the lift difference keeps that sign,
so the difference cannot cross `0` or `π`. -/
theorem change_affine_mem_Ioo_of_det_pos {a b : ℂ}
    (hclear : ∀ s : I, (1 - (s : ℝ)) • a + (s : ℝ) • b ≠ 0)
    (hdet : 0 < det2 a b) :
    change (fun s : I => (1 - (s : ℝ)) • a + (s : ℝ) • b)
      ∈ Ioo 0 π := by
  set u : I → ℂ := fun s => (1 - (s : ℝ)) • a + (s : ℝ) • b with hu
  have hucont : Continuous u := by
    unfold u
    fun_prop
  obtain ⟨l, hl⟩ := Clear.lift ⟨hucont, hclear⟩
  have ha : a ≠ 0 := by
    have h := hclear 0
    simpa [u] using h
  have hsin : ∀ s : I, 0 < s → 0 < Real.sin (l s - l 0) := by
    intro s hs
    rw [sin_lift_sub hl hclear s]
    have hu0 : u 0 = a := by simp [u]
    have hdet' : det2 (u 0) (u s) = (s : ℝ) * det2 a b := by
      rw [hu0]
      show det2 a ((1 - (s : ℝ)) • a + (s : ℝ) • b)
        = (s : ℝ) * det2 a b
      rw [det2_add_right, det2_smul_right, det2_smul_right,
        det2_self]
      simp
    rw [hdet', hu0]
    apply div_pos (mul_pos hs hdet)
    exact mul_pos (norm_pos_iff.mpr ha)
      (norm_pos_iff.mpr (hclear s))
  have hdcont : Continuous (fun s : I => l s - l 0) :=
    hl.1.sub continuous_const
  have hchange : change u = l 1 - l 0 := hl.eval
  rw [show change (fun s : I => (1 - (s : ℝ)) • a + (s : ℝ) • b)
      = change u from rfl, hchange]
  constructor
  · -- Positivity: near `0` the difference is positive (sine
    -- positive, difference small), and it cannot return to
    -- `0` without sine vanishing.
    by_contra hle
    push_neg at hle
    have hnear : ∃ s : I, 0 < s ∧ s < 1 ∧ 0 < l s - l 0 := by
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp
        hdcont.continuousAt (π / 2) (by positivity)
      set s : I := ⟨min (δ / 2) (1 / 2), by
        constructor
        · positivity
        · have hle2 : min (δ / 2) (1 / 2) ≤ 1 / 2 :=
            min_le_right _ _
          linarith⟩ with hs
      have hspos : (0 : I) < s := by
        show (0 : ℝ) < min (δ / 2) (1 / 2)
        positivity
      have hsdist : dist s 0 < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        simp only [show ((0 : I) : ℝ) = 0 from rfl, sub_zero]
        have h1 : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
        rw [abs_of_pos (by positivity :
          (0 : ℝ) < min (δ / 2) (1 / 2))]
        linarith
      have hsmall := hδ hsdist
      rw [Real.dist_eq] at hsmall
      have hd0 : l 0 - l 0 = 0 := sub_self _
      rw [hd0, sub_zero] at hsmall
      refine ⟨s, hspos, ?_, ?_⟩
      · show min (δ / 2) (1 / 2) < 1
        have hle2 : min (δ / 2) (1 / 2) ≤ 1 / 2 :=
          min_le_right _ _
        linarith
      · by_contra hnonpos
        push_neg at hnonpos
        have hsin' := hsin s hspos
        rcases eq_or_lt_of_le hnonpos with h | h
        · rw [h] at hsin'
          simp at hsin'
        · have hgt : -π < l s - l 0 := by
            have habs := abs_lt.mp hsmall
            linarith [Real.pi_pos]
          have := Real.sin_neg_of_neg_of_neg_pi_lt h hgt
          linarith
    obtain ⟨s, hspos, hs1, hslt⟩ := hnear
    rcases eq_or_lt_of_le hle with h1 | h1
    · have hsin1 := hsin 1 one_pos
      rw [h1] at hsin1
      simp at hsin1
    · obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc'
        (le_of_lt hs1) hdcont.continuousOn
        (show (0 : ℝ) ∈ Icc (l 1 - l 0) (l s - l 0) from
          ⟨hle, hslt.le⟩)
      have hxpos : 0 < x := lt_of_lt_of_le hspos hx.1
      have hsinx := hsin x hxpos
      change l x - l 0 = 0 at hxy
      rw [hxy] at hsinx
      simp at hsinx
  · -- Upper bound: crossing `π` would vanish sine.
    by_contra hge
    push_neg at hge
    have hmem : π ∈ Icc (l 0 - l 0) (l 1 - l 0) :=
      ⟨by simp [Real.pi_pos.le], hge⟩
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc
      (zero_le_one) hdcont.continuousOn hmem
    have hxpos : 0 < x := by
      rcases eq_or_lt_of_le hx.1 with h | h
      · exfalso
        change l x - l 0 = π at hxy
        rw [← h] at hxy
        simp at hxy
        linarith [Real.pi_pos]
      · exact h
    have hsinx := hsin x hxpos
    change l x - l 0 = π at hxy
    rw [hxy] at hsinx
    simp at hsinx

/-- Negative-determinant companion, by reversal. -/
theorem change_affine_mem_Ioo_of_det_neg {a b : ℂ}
    (hclear : ∀ s : I, (1 - (s : ℝ)) • a + (s : ℝ) • b ≠ 0)
    (hdet : det2 a b < 0) :
    change (fun s : I => (1 - (s : ℝ)) • a + (s : ℝ) • b)
      ∈ Ioo (-π) 0 := by
  have hclear' : ∀ s : I, (1 - (s : ℝ)) • b + (s : ℝ) • a ≠ 0 := by
    intro s
    have h := hclear ⟨1 - (s : ℝ), by
      constructor <;> linarith [s.2.1, s.2.2]⟩
    convert h using 1
    simp only []
    rw [show (1 - ((⟨1 - (s : ℝ), by
        constructor <;> linarith [s.2.1, s.2.2]⟩ : I) : ℝ))
        = (s : ℝ) by simp]
    module
  have hpos := change_affine_mem_Ioo_of_det_pos hclear'
    (by rw [det2_antisymm]; linarith)
  have hrev : change (fun s : I => (1 - (s : ℝ)) • b + (s : ℝ) • a)
      = -change (fun s : I => (1 - (s : ℝ)) • a + (s : ℝ) • b) := by
    have hu : Clear (fun s : I =>
        (1 - (s : ℝ)) • a + (s : ℝ) • b) :=
      ⟨by fun_prop, hclear⟩
    have h := change_reverse hu
    rw [← h]
    congr 1
    funext s
    show (1 - (s : ℝ)) • b + (s : ℝ) • a
      = (1 - ((⟨1 - (s : ℝ), by
          constructor <;> linarith [s.2.1, s.2.2]⟩ : I) : ℝ)) • a
        + ((⟨1 - (s : ℝ), by
          constructor <;> linarith [s.2.1, s.2.2]⟩ : I) : ℝ) • b
    simp only []
    module
  rw [hrev] at hpos
  constructor <;> linarith [hpos.1, hpos.2]

/-! ## Quadrant tracking -/

/-- Quadrant interval for `arg` from coordinate signs.  The
strictness on the `q = -2` and `q = 1` sides is essential:
`arg (-1) = π`, not `-π`. -/
theorem arg_mem_Icc_of_quad_signs {z : ℂ} {q : ℤ}
    (hq : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1)
    (hre : (q = -2 ∨ q = 1) → z.re ≤ 0)
    (hre' : (q = -1 ∨ q = 0) → 0 ≤ z.re)
    (him : (q = -2 ∨ q = -1) → z.im ≤ 0)
    (him' : (q = 0 ∨ q = 1) → 0 ≤ z.im)
    (hstrict : (q = -2 → z.im < 0) ∧ (q = 1 → z.re < 0)) :
    Complex.arg z ∈ Icc (q * π / 2) ((q + 1) * π / 2) := by
  rcases hq with rfl | rfl | rfl | rfl
  · have hre0 := hre (Or.inl rfl)
    have him0 := hstrict.1 rfl
    constructor
    · have h := Complex.neg_pi_lt_arg z
      push_cast
      linarith
    · by_contra hgt
      push_neg at hgt
      have h := Complex.neg_pi_div_two_lt_arg_iff.mp (by
        push_cast at hgt
        linarith [Real.pi_pos] : -(π / 2) < Complex.arg z)
      rcases h with h | h <;> linarith
  · have hre0 := hre' (Or.inl rfl)
    have him0 := him (Or.inr rfl)
    constructor
    · have h := Complex.neg_pi_div_two_le_arg_iff.mpr
        (Or.inl hre0)
      push_cast
      linarith
    · by_contra hgt
      push_neg at hgt
      rcases eq_or_lt_of_le him0 with h | h
      · -- `im = 0`, `re ≥ 0`: arg is `0`.
        have hz : z = (z.re : ℂ) := by
          apply Complex.ext <;> simp [← h]
        rw [hz] at hgt
        rw [Complex.arg_ofReal_of_nonneg hre0] at hgt
        simp at hgt
      · have := Complex.arg_neg_iff.mpr h
        push_cast at hgt
        linarith
  · have hre0 := hre' (Or.inr rfl)
    have him0 := him' (Or.inl rfl)
    constructor
    · have h := Complex.arg_nonneg_iff.mpr him0
      push_cast
      linarith
    · have h := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hre0)
      push_cast
      linarith
  · have hre0 := hstrict.2 rfl
    have him0 := him' (Or.inr rfl)
    constructor
    · by_contra hlt
      push_neg at hlt
      have h := Complex.arg_lt_pi_div_two_iff.mp (by
        push_cast at hlt
        linarith [Real.pi_pos] : Complex.arg z < π / 2)
      rcases h with h | h | h
      · linarith
      · linarith
      · rw [h] at hre0
        simp at hre0
    · have h := Complex.arg_le_pi z
      push_cast
      linarith

/-- Compatibility of quadrant indices, propagation increment
`d`, and determinant sign: the interval arithmetic that
forces the lift copy at the next vertex. -/
def TrackCompat (q0 q1 d sgn : ℤ) : Prop :=
  (sgn = 1 → -(q1 - q0 + 1) ≥ 4 * d - 4
    ∧ 3 - (q1 - q0) ≤ 4 * d + 4) ∧
  (sgn = -1 → -((q1 - q0) + 3) ≥ 4 * d - 4
    ∧ -((q1 - q0) - 1) ≤ 4 * d + 4)

/-- Point at fraction `s` of the `i`-th parameter interval. -/
def segPoint {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (i : ℕ) (s : I) : I :=
  ⟨t i + (s : ℝ) * (t (i + 1) - t i), by
    have h1 := ht i
    have h2 := ht (i + 1)
    constructor <;> nlinarith [s.2.1, s.2.2, h1.1, h1.2,
      h2.1, h2.2]⟩

theorem segPoint_zero {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (i : ℕ) : segPoint ht i 0 = ⟨t i, ht i⟩ := by
  apply Subtype.ext
  simp [segPoint]

theorem segPoint_one {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (i : ℕ) : segPoint ht i 1 = ⟨t (i + 1), ht (i + 1)⟩ := by
  apply Subtype.ext
  simp [segPoint]

/-- Quadrant tracking over a piecewise-affine clear path:
given quadrant intervals at the breakpoints, determinant
signs on the pieces, and compatible propagation increments,
the total argument change is the endpoint argument
difference plus `2π` times the sum of increments. -/
theorem change_eq_of_quadrant_tracking {n : ℕ}
    {t : ℕ → ℝ} {w : ℕ → ℂ} {q d sgn : ℕ → ℤ}
    {u : I → ℂ} (hu : Clear u)
    (htmem : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (ht0 : t 0 = 0) (htn : t n = 1)
    (hval : ∀ i ≤ n, u ⟨t i, htmem i⟩ = w i)
    (haffine : ∀ i < n, ∀ s : I,
      u (segPoint htmem i s)
        = (1 - (s : ℝ)) • w i + (s : ℝ) • w (i + 1))
    (hquad : ∀ i ≤ n,
      Complex.arg (w i) ∈ Icc (q i * π / 2) ((q i + 1) * π / 2))
    (hdet : ∀ i < n,
      (sgn i = 1 ∧ 0 < det2 (w i) (w (i + 1)))
        ∨ (sgn i = -1 ∧ det2 (w i) (w (i + 1)) < 0))
    (hcompat : ∀ i < n, TrackCompat (q i) (q (i + 1)) (d i)
      (sgn i)) :
    change u = (Complex.arg (w n) - Complex.arg (w 0))
      + (∑ i ∈ Finset.range n, d i) * (2 * π) := by
  obtain ⟨l, hl⟩ := hu.lift
  have hk : ∀ i, ∃ k : ℤ, i ≤ n →
      l ⟨t i, htmem i⟩ = Complex.arg (w i) + k * (2 * π) := by
    intro i
    by_cases hi : i ≤ n
    · have hexp : Circle.exp (l ⟨t i, htmem i⟩)
          = Circle.exp (Complex.arg (w i)) := by
        rw [hl.2, hval i hi]
        rfl
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hexp
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose k hk using hk
  have hstep : ∀ i < n, k (i + 1) = k i + d i := by
    intro i hi
    have hclear : ∀ s : I,
        (1 - (s : ℝ)) • w i + (s : ℝ) • w (i + 1) ≠ 0 := by
      intro s
      rw [← haffine i hi s]
      exact hu.2 _
    have hΔ : (sgn i = 1 →
          l ⟨t (i + 1), htmem (i + 1)⟩ - l ⟨t i, htmem i⟩
            ∈ Ioo 0 π)
        ∧ (sgn i = -1 →
          l ⟨t (i + 1), htmem (i + 1)⟩ - l ⟨t i, htmem i⟩
            ∈ Ioo (-π) 0) := by
      have hreads : Reads
          (fun s : I => (1 - (s : ℝ)) • w i + (s : ℝ) • w (i + 1))
          (fun s : I => l (segPoint htmem i s)) := by
        refine ⟨?_, fun s => ?_⟩
        · apply hl.1.comp
          apply Continuous.subtype_mk
          show Continuous fun s : I =>
            t i + (s : ℝ) * (t (i + 1) - t i)
          fun_prop
        · rw [hl.2, haffine i hi s]
      have heval := hreads.eval
      rw [segPoint_one, segPoint_zero] at heval
      constructor
      · intro hsgn
        rcases hdet i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← heval]
          exact change_affine_mem_Ioo_of_det_pos hclear h2
        · rw [hsgn] at h1
          norm_num at h1
      · intro hsgn
        rcases hdet i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hsgn] at h1
          norm_num at h1
        · rw [← heval]
          exact change_affine_mem_Ioo_of_det_neg hclear h2
    have hqi := hquad i (by omega)
    have hqi1 := hquad (i + 1) (by omega)
    have hli := hk i (by omega)
    have hli1 := hk (i + 1) (by omega)
    have hcomp := hcompat i hi
    have hsgn : sgn i = 1 ∨ sgn i = -1 := by
      rcases hdet i hi with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    set m : ℤ := k (i + 1) - k i - d i with hm
    have hbound : |(m : ℝ)| < 1 := by
      have hπ := Real.pi_pos
      have hm_eq : 2 * π * (m : ℝ)
          = (l ⟨t (i + 1), htmem (i + 1)⟩ - l ⟨t i, htmem i⟩)
            - (Complex.arg (w (i + 1)) - Complex.arg (w i))
            - 2 * π * d i := by
        rw [hli1, hli]
        simp only [hm]
        push_cast
        ring
      have harg_lo : (q (i + 1) - q i - 1 : ℤ) * π / 2
          ≤ Complex.arg (w (i + 1)) - Complex.arg (w i) := by
        push_cast
        linarith [hqi.1, hqi.2, hqi1.1, hqi1.2]
      have harg_hi : Complex.arg (w (i + 1)) - Complex.arg (w i)
          ≤ (q (i + 1) - q i + 1 : ℤ) * π / 2 := by
        push_cast
        linarith [hqi.1, hqi.2, hqi1.1, hqi1.2]
      have h2π : -(2 * π) < 2 * π * (m : ℝ)
          ∧ 2 * π * (m : ℝ) < 2 * π := by
        rcases hsgn with hsgn | hsgn
        · obtain ⟨hc1, hc2⟩ := hcomp.1 hsgn
          have hΔ' := hΔ.1 hsgn
          have hc1' : (-(q (i + 1) - q i + 1 : ℤ) : ℝ) * (π / 2)
              ≥ (4 * d i - 4 : ℤ) * (π / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hc1
          have hc2' : (3 - (q (i + 1) - q i : ℤ) : ℝ) * (π / 2)
              ≤ (4 * d i + 4 : ℤ) * (π / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hc2
          constructor <;> rw [hm_eq] <;> push_cast at * <;>
            linarith [hΔ'.1, hΔ'.2, harg_lo, harg_hi, hc1', hc2',
              hπ]
        · obtain ⟨hc1, hc2⟩ := hcomp.2 hsgn
          have hΔ' := hΔ.2 hsgn
          have hc1' : (-((q (i + 1) - q i : ℤ) + 3) : ℝ) * (π / 2)
              ≥ (4 * d i - 4 : ℤ) * (π / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hc1
          have hc2' : (-((q (i + 1) - q i : ℤ) - 1) : ℝ) * (π / 2)
              ≤ (4 * d i + 4 : ℤ) * (π / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hc2
          constructor <;> rw [hm_eq] <;> push_cast at * <;>
            linarith [hΔ'.1, hΔ'.2, harg_lo, harg_hi, hc1', hc2',
              hπ]
      rw [abs_lt]
      constructor <;> nlinarith [h2π.1, h2π.2, hπ]
    have hm0 : m = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hne
      linarith
    omega
  have hsum : ∀ i ≤ n, k i = k 0 + ∑ j ∈ Finset.range i, d j := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i < n := by omega
      have h1 := ih (by omega)
      have h2 := hstep i hi'
      rw [Finset.sum_range_succ]
      omega
  have hkn := hsum n le_rfl
  rw [hl.eval]
  have hln : l 1 = Complex.arg (w n) + k n * (2 * π) := by
    have h := hk n le_rfl
    have hsub : (⟨t n, htmem n⟩ : I) = 1 := Subtype.ext htn
    rw [hsub] at h
    exact h
  have hl0 : l 0 = Complex.arg (w 0) + k 0 * (2 * π) := by
    have h := hk 0 (by omega)
    have hsub : (⟨t 0, htmem 0⟩ : I) = 0 := Subtype.ext ht0
    rw [hsub] at h
    exact h
  rw [hln, hl0, hkn]
  push_cast
  ring

/-! ## Winding around `P` by quadrant tracking -/

/-- Quadrant index of `V i - P`. -/
def qP : ℕ → ℤ
  | 0 => -2 | 1 => -2 | 2 => -1 | 3 => -2 | 4 => -2
  | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => -2
  | 10 => -2 | 11 => -2 | 12 => -2 | 13 => -2 | 14 => -1
  | 15 => 0 | 16 => 1 | 17 => 1 | 18 => -2 | 19 => -1
  | 20 => -1 | 21 => -2 | _ => 0

/-- Determinant sign of consecutive `V i - P`. -/
def sgnP (i : ℕ) : ℤ :=
  if i ∈ [1, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  then 1 else -1

/-- Propagation increments for the winding tracking. -/
def dP (i : ℕ) : ℤ :=
  if i = 4 then -1 else if i = 8 ∨ i = 17 then 1 else 0

theorem quadP : ∀ i ≤ 21, Complex.arg (V i - P)
    ∈ Icc (qP i * π / 2) ((qP i + 1) * π / 2) := by
  intro i hi
  interval_cases i <;>
    apply arg_mem_Icc_of_quad_signs (q := qP _) <;>
    norm_num [qP, V, VZ, zeval, P] <;>
    nlinarith [sqrt3_pos, sqrt3_lt_two, sqrt3_sq]

theorem detP : ∀ i < 21,
    (sgnP i = 1 ∧ 0 < det2 (V i - P) (V (i + 1) - P))
      ∨ (sgnP i = -1 ∧ det2 (V i - P) (V (i + 1) - P) < 0) := by
  intro i hi
  interval_cases i <;>
    norm_num [sgnP, det2, V, VZ, zeval, P] <;>
    ring_nf <;>
    nlinarith [sqrt3_pos, sqrt3_lt_two, sqrt3_sq,
      sq_nonneg (Real.sqrt 3 - 17 / 10),
      sq_nonneg (Real.sqrt 3 - 7 / 4)]


theorem τ_mem_Icc : ∀ i, τ i ∈ Icc (0 : ℝ) 1 := by
  intro i
  by_cases hi : i ≤ 21
  · interval_cases i <;> norm_num [τ]
  · have hτ : τ i = 1 := by
      unfold τ
      split <;> norm_num at * <;> omega
    rw [hτ]
    norm_num

theorem γ_at_τ {i : ℕ} (hi : i ≤ 21) : γ (τ i) = V i := by
  rcases eq_or_lt_of_le hi with rfl | hi'
  · rw [show τ 21 = 1 from rfl, γ_one, V_twentyone]
  · have h := γ_eq_seg hi' (t := τ i)
      ⟨le_rfl, by
        have := τ_gap_pos hi'
        linarith⟩
      (by interval_cases i <;> norm_num [τ])
    rw [h, seg_left hi']

/-- Winding `1` around any point avoided by `γ`, from
quadrant tracking data over the 21 segments. -/
theorem winding_eq_one_of_tracking {Z : ℂ} {q d sgn : ℕ → ℤ}
    (hZ : ∀ t, γ t ≠ Z)
    (hquad : ∀ i ≤ 21, Complex.arg (V i - Z)
      ∈ Icc (q i * π / 2) ((q i + 1) * π / 2))
    (hdet : ∀ i < 21,
      (sgn i = 1 ∧ 0 < det2 (V i - Z) (V (i + 1) - Z))
        ∨ (sgn i = -1 ∧ det2 (V i - Z) (V (i + 1) - Z) < 0))
    (hcompat : ∀ i < 21, TrackCompat (q i) (q (i + 1)) (d i)
      (sgn i))
    (hsum : (∑ i ∈ Finset.range 21, d i) = 1) :
    winding γ Z = 1 := by
  have hu : Clear (fun s : I => γ (s : ℝ) - Z) :=
    ⟨continuous_γ.comp continuous_subtype_val |>.sub
      continuous_const,
     fun s => sub_ne_zero.mpr (hZ _)⟩
  have haffine : ∀ i < 21, ∀ s : I,
      (fun s : I => γ (s : ℝ) - Z) (segPoint τ_mem_Icc i s)
        = (1 - (s : ℝ)) • (V i - Z)
          + (s : ℝ) • (V (i + 1) - Z) := by
    intro i hi s
    set t : ℝ := τ i + (s : ℝ) * (τ (i + 1) - τ i) with ht
    have htmem : t ∈ Icc (τ i) (τ (i + 1)) := by
      have hg := τ_gap_pos hi
      constructor <;> nlinarith [s.2.1, s.2.2, hg]
    have hcoe : ((segPoint τ_mem_Icc i s : I) : ℝ) = t := rfl
    show γ t - Z = _
    by_cases ht1 : t < 1
    · rw [γ_eq_seg hi htmem ht1, seg_eq_combo]
      have hfrac : frac i t = (s : ℝ) := by
        unfold frac
        rw [ht]
        have hg := (τ_gap_pos hi).ne'
        field_simp
      rw [hfrac]
      simp only [smul_sub]
      module
    · have ht_eq : t = 1 := by
        have hle : t ≤ 1 := le_trans htmem.2 (τ_mem_Icc (i + 1)).2
        linarith
      have hs1 : (s : ℝ) = 1 := by
        by_contra hsne
        have hslt : (s : ℝ) < 1 := by
          rcases eq_or_lt_of_le s.2.2 with h | h
          · exact absurd h hsne
          · exact h
        have hg := τ_gap_pos hi
        have : t < τ (i + 1) := by
          rw [ht]
          nlinarith [mul_pos (sub_pos.mpr hslt) hg]
        have hle := (τ_mem_Icc (i + 1)).2
        linarith
      have hi20 : i = 20 := by
        have hτor : τ (i + 1) < 1 ∨ i = 20 := by
          interval_cases i <;> norm_num [τ]
        rcases hτor with hτ | h
        · linarith [htmem.2]
        · exact h
      subst hi20
      rw [ht_eq, γ_one, hs1]
      simp [V_twentyone]
  have hchange := change_eq_of_quadrant_tracking (n := 21)
    (t := τ) (w := fun i => V i - Z) (q := q) (d := d)
    (sgn := sgn) hu τ_mem_Icc rfl rfl
    (fun i hi => by rw [γ_at_τ hi])
    haffine hquad hdet hcompat
  rw [hsum] at hchange
  dsimp only at hchange
  rw [V_twentyone, V_zero] at hchange
  unfold winding
  rw [hchange]
  field_simp


/-- The split-lobe curve winds once around the prediction
`P = 1 + i`. -/
theorem winding_P : winding γ P = 1 :=
  winding_eq_one_of_tracking (q := qP) (d := dP) (sgn := sgnP)
    (fun t => (γ_avoid t).1) quadP detP
    (fun i hi => by
      interval_cases i <;> norm_num [qP, dP, sgnP, TrackCompat])
    (by decide)

/-- Quadrant index of `V i - P * Rsl`. -/
def qPR : ℕ → ℤ
  | 0 => -1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => -1
  | 5 => -1 | 6 => 0 | 7 => -2 | 8 => -1 | 9 => -2
  | 10 => -2 | 11 => -2 | 12 => -2 | 13 => -1 | 14 => -1
  | 15 => 0 | 16 => 0 | 17 => -1 | 18 => -1 | 19 => -1
  | 20 => -1 | 21 => -1 | _ => 0

/-- Determinant sign of consecutive `V i - P * Rsl`. -/
def sgnPR (i : ℕ) : ℤ :=
  if i ∈ [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15]
  then 1 else -1

/-- Propagation increments for the `P * Rsl` tracking. -/
def dPR (i : ℕ) : ℤ := if i = 6 then 1 else 0

theorem P_mul_Rsl_eq : P * Rsl
    = ⟨(1 - Real.sqrt 3) / 2, (1 + Real.sqrt 3) / 2⟩ := by
  unfold P Rsl
  apply Complex.ext <;> simp <;> ring

set_option maxHeartbeats 1600000 in
theorem quadPR : ∀ i ≤ 21, Complex.arg (V i - P * Rsl)
    ∈ Icc (qPR i * π / 2) ((qPR i + 1) * π / 2) := by
  intro i hi
  rw [P_mul_Rsl_eq]
  interval_cases i <;>
    apply arg_mem_Icc_of_quad_signs (q := qPR _) <;>
    norm_num [qPR, V, VZ, zeval] <;>
    nlinarith [sqrt3_pos, sqrt3_lt_two, sqrt3_sq]

set_option maxHeartbeats 1600000 in
theorem detPR : ∀ i < 21,
    (sgnPR i = 1 ∧ 0 < det2 (V i - P * Rsl)
        (V (i + 1) - P * Rsl))
      ∨ (sgnPR i = -1 ∧ det2 (V i - P * Rsl)
        (V (i + 1) - P * Rsl) < 0) := by
  intro i hi
  rw [P_mul_Rsl_eq]
  interval_cases i <;>
    norm_num [sgnPR, det2, V, VZ, zeval] <;>
    ring_nf <;>
    nlinarith [sqrt3_pos, sqrt3_lt_two, sqrt3_sq,
      sq_nonneg (Real.sqrt 3 - 17 / 10),
      sq_nonneg (Real.sqrt 3 - 7 / 4)]

/-- The split-lobe curve winds once around the rotated
prediction `P * Rsl`. -/
theorem winding_P_mul_Rsl : winding γ (P * Rsl) = 1 :=
  winding_eq_one_of_tracking (q := qPR) (d := dPR) (sgn := sgnPR)
    (fun t => (γ_avoid t).2) quadPR detPR
    (fun i hi => by
      interval_cases i <;>
        norm_num [qPR, dPR, sgnPR, TrackCompat])
    (by decide)


/-! ## What is constructed, and the exact remainder -/

theorem P_notMem_range : P ∉ range γ := by
  rintro ⟨t, ht⟩
  exact (γ_avoid t).1 ht

theorem P_mul_Rsl_notMem_range : P * Rsl ∉ range γ := by
  rintro ⟨t, ht⟩
  exact (γ_avoid t).2 ht

/-- The calibrated phase extension exists for split-lobe:
`α` continuous on `{windingRho γ ≤ 0}` with
`α (γ t) = exp (2π t)`.  This is the `α` component of
`TwoLifts`, constructed from the winding-`1` point `P`;
pairing it with a future `χ` is a separate step (the
collar construction produces its own `α`). -/
theorem alphaExtension_splitLobe : AlphaExtension γ :=
  alphaExtension_of_winding_one continuous_γ γ_periodic
    (fun _u _v h1 h2 => γ_inj h1 h2)
    P_notMem_range winding_P

private theorem windingRho_pos_of_winding_one {Z : ℂ}
    (hZ : Z ∉ range γ) (hw : winding γ Z = 1) :
    0 < windingRho γ Z := by
  unfold windingRho
  rw [if_pos hw, one_mul]
  exact (Metric.infDist_pos_iff_notMem_closure
    (s := range γ) ⟨γ 0, 0, rfl⟩).mp
    (fun hmem => hZ
      ((isClosed_range continuous_γ γ_periodic
          (fun _u _v h1 h2 => γ_inj h1 h2)).closure_subset
        hmem))

/-- Both predictions are strictly interior for the
constructed signed test `windingRho γ`. -/
theorem windingRho_P_pos : 0 < windingRho γ P :=
  windingRho_pos_of_winding_one P_notMem_range winding_P

theorem windingRho_P_mul_Rsl_pos :
    0 < windingRho γ (P * Rsl) :=
  windingRho_pos_of_winding_one P_mul_Rsl_notMem_range
    winding_P_mul_Rsl

/-- The exact remainder for split-lobe: `ChartData` is
equivalent to `TwoLifts` (an `α` paired with `χ`/`ψ`
lifts), with no dichotomy assumed.  The `α` component
exists by `alphaExtension_splitLobe`; the lifts are the
Jordan content (interior contraction for `ψ`, exterior
collar for `χ` paired with its `α`), not constructed here. -/
theorem chartData_splitLobe_iff_twoLifts :
    Nonempty (ChartData γ) ↔ Nonempty (TwoLifts γ) :=
  chartData_iff_twoLifts continuous_γ γ_periodic
    (fun _u _v h1 h2 => γ_inj h1 h2)

/-- Conditional assembly: from `TwoLifts` for split-lobe,
the full `Sectors + Calibrated` bundle. -/
theorem sectors_calibrated_of_twoLifts (L : TwoLifts γ) :
    ∃ a : SidePasting.Sectors γ, SidePasting.Calibrated a :=
  let D := chartData_of_twoLifts continuous_γ γ_periodic
    (fun _u _v h1 h2 => γ_inj h1 h2) L
  ⟨D.sectors, D.calibrated⟩


end SquarePeg.SplitLobeChart
end
