import SquarePeg.SplitLobeChart
import SquarePeg.SignIdentification
import Mathlib.Data.Real.Irrational

/-!
# Triangle winding lemma and the split-lobe dichotomy

Fifty-second pass (December 25).  Collin chose "Triangle winding
lemma + split-lobe dichotomy".  Pass 51 constructed the winding-`1`
points and the `α` extension for the split-lobe polygon; the
`χ`/`ψ` lifts remained, gated on a winding dichotomy for the
polygon via explicit triangulation.

Pass criteria, stated in advance.  Close: a triangle winding
formula in Lean plus exact triangulation certificates giving
`WindingDichotomy γ` for the split-lobe `γ` unconditionally, with
the `{ρ > 0}` interior identified.  Kill: a sign or edge-case
obstruction in the triangle formula, or failing certificates.
Conditional: the lemma proved with the dichotomy modulo a named
triangulation-validity hypothesis.

Method.  For a CCW triangle and a point `Z` off its boundary, the
three directed segment argument changes have the signs of the
three edge determinants `det (b - a) (Z - a)` etc., each has
magnitude `< π`, and their sum is a multiple of `2π` (the bearing
ratios telescope).  The determinants sum to twice the signed area,
so they cannot all be nonpositive: either all are positive (`Z`
strictly inside, sum `2π`) or the signs are mixed (sum in
`(-2π, 2π)`, hence `0`).  No Jordan theorem is used; this is
angle bookkeeping.  Ear clipping the split-lobe polygon (exact
script `research/2026-12-25-triangle-winding.py`) gives 19 CCW
triangles whose boundary directed edges are exactly the polygon
edges and whose interior edges cancel in reversed pairs, so the
winding of `γ` around `Z` is the sum of the 19 triangle
indicators.  Pairwise separating-edge certificates show at most
one indicator is `1`.  Points on a diagonal are handled by
perturbing along a generic direction, using segment constancy of
winding (pass 48).

Route (2), C4, and ROOT remain open.  Split-lobe still fails
`NoExtra` and `T`-joining, so no `UnitPair` promotion follows;
the `χ`/`ψ` lifts are still not constructed.  What this pass
removes is the dichotomy gate for this one explicit polygon.
-/

noncomputable section
namespace SquarePeg.TriangleWinding
open Set Real Mirror Encounter ChartBundle PolygonChart
  RhoAlphaConstruction SignIdentification SplitLobe
  SplitLobeChart AlignedIncidence Topology Filter
open scoped unitInterval ComplexConjugate

/-! ## Segment argument change -/

/-- Argument change of the directed segment `a → b` seen from
`Z`.  Junk value `0` if `Z` lies on the segment (the path is not
clear then); every lemma assumes clearance. -/
def segChange (a b Z : ℂ) : ℝ :=
  change (fun s : I => (1 - (s : ℝ)) • (a - Z) + (s : ℝ) • (b - Z))

/-- Clearance: `Z` does not lie on the segment `a → b`. -/
def SegClear (a b Z : ℂ) : Prop :=
  ∀ s : I, (1 - (s : ℝ)) • a + (s : ℝ) • b ≠ Z

theorem segClear_iff {a b Z : ℂ} :
    SegClear a b Z ↔
      ∀ s : I, (1 - (s : ℝ)) • (a - Z) + (s : ℝ) • (b - Z) ≠ 0 := by
  constructor <;> intro h s
  · have hs := h s
    intro h0
    apply hs
    have h1 : (1 - (s : ℝ)) • a + (s : ℝ) • b - Z = 0 := by
      have : (1 - (s : ℝ)) • (a - Z) + (s : ℝ) • (b - Z)
          = (1 - (s : ℝ)) • a + (s : ℝ) • b - Z := by
        module
      rw [← this]
      exact h0
    exact sub_eq_zero.mp h1
  · have hs := h s
    intro h0
    apply hs
    have : (1 - (s : ℝ)) • (a - Z) + (s : ℝ) • (b - Z)
        = (1 - (s : ℝ)) • a + (s : ℝ) • b - Z := by
      module
    rw [this, h0, sub_self]

theorem segChange_clear {a b Z : ℂ} (h : SegClear a b Z) :
    Clear (fun s : I =>
      (1 - (s : ℝ)) • (a - Z) + (s : ℝ) • (b - Z)) :=
  ⟨by fun_prop, segClear_iff.mp h⟩

/-- The determinant identity behind the triangle lemma:
`det (a - Z) (b - Z) = det (b - a) (Z - a)`. -/
theorem det2_sub_sub (a b Z : ℂ) :
    det2 (a - Z) (b - Z) = det2 (b - a) (Z - a) := by
  simp only [det2, Complex.sub_re, Complex.sub_im]
  ring

theorem det2_add_left (a b c : ℂ) :
    det2 (a + b) c = det2 a c + det2 b c := by
  simp [det2]; ring

theorem det2_sub_left (a b c : ℂ) :
    det2 (a - b) c = det2 a c - det2 b c := by
  simp [det2]; ring

theorem det2_sub_right (a b c : ℂ) :
    det2 a (b - c) = det2 a b - det2 a c := by
  simp [det2]; ring

/-- Collinearity from vanishing determinant, first vector
nonzero: the second is a real multiple of the first. -/
theorem exists_real_smul_of_det2_eq_zero {x y : ℂ} (hx : x ≠ 0)
    (h : det2 x y = 0) : ∃ c : ℝ, y = c • x := by
  by_cases hre : x.re = 0
  · have him : x.im ≠ 0 := by
      intro hi
      exact hx (Complex.ext hre hi)
    refine ⟨y.im / x.im, ?_⟩
    have hyre : y.re = 0 := by
      have hprod : x.im * y.re = 0 := by
        have h' : x.re * y.im - x.im * y.re = 0 := h
        rw [hre] at h'
        simpa using h'.symm
      rcases mul_eq_zero.mp hprod with h1 | h1
      · exact absurd h1 him
      · exact h1
    apply Complex.ext
    · simp [hre, hyre]
    · simp [div_mul_cancel₀ _ him]
  · refine ⟨y.re / x.re, ?_⟩
    apply Complex.ext
    · simp [div_mul_cancel₀ _ hre]
    · simp
      rw [div_mul_eq_mul_div, eq_div_iff hre]
      have : x.re * y.im - x.im * y.re = 0 := h
      linarith

/-- Segment change sign and magnitude: the sign is the sign of
`det (a - Z) (b - Z)`, and the magnitude is `< π` under
clearance. -/
theorem segChange_mem_Ioo_of_det_pos {a b Z : ℂ}
    (h : SegClear a b Z) (hdet : 0 < det2 (a - Z) (b - Z)) :
    segChange a b Z ∈ Ioo 0 π :=
  change_affine_mem_Ioo_of_det_pos (segClear_iff.mp h) hdet

theorem segChange_mem_Ioo_of_det_neg {a b Z : ℂ}
    (h : SegClear a b Z) (hdet : det2 (a - Z) (b - Z) < 0) :
    segChange a b Z ∈ Ioo (-π) 0 :=
  change_affine_mem_Ioo_of_det_neg (segClear_iff.mp h) hdet

theorem segChange_eq_zero_of_det_eq_zero {a b Z : ℂ}
    (h : SegClear a b Z) (hdet : det2 (a - Z) (b - Z) = 0) :
    segChange a b Z = 0 := by
  have ha : a - Z ≠ 0 := by
    have := segClear_iff.mp h 0
    simpa using this
  obtain ⟨c, hc⟩ := exists_real_smul_of_det2_eq_zero ha hdet
  have hcpos : 0 < c := by
    by_contra hle
    push_neg at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp at hc
      have := segClear_iff.mp h 1
      simp [hc] at this
    · -- The segment crosses `Z` at `s = 1 / (1 - c) ∈ (0, 1)`.
      set s : I := ⟨1 / (1 - c), by
        constructor
        · exact div_nonneg zero_le_one (by linarith)
        · rw [div_le_one (by linarith)]
          linarith⟩ with hs
      have hcross := segClear_iff.mp h s
      have h1c : (1 - c) ≠ 0 := by linarith
      have hcoef : (1 - 1 / (1 - c)) + (1 / (1 - c)) * c = 0 := by
        field_simp
      apply hcross
      have hsval : (s : ℝ) = 1 / (1 - c) := rfl
      rw [hsval, hc, smul_smul, ← add_smul, hcoef, zero_smul]
  -- The path stays on the open ray through `a - Z`: constant
  -- bearing, constant lift.
  have hreads : Reads
      (fun s : I => (1 - (s : ℝ)) • (a - Z) + (s : ℝ) • (b - Z))
      (fun _ => Complex.arg (a - Z)) := by
    refine ⟨continuous_const, fun s => ?_⟩
    have hcoef : 0 < (1 - (s : ℝ)) + (s : ℝ) * c := by
      have hs0 : (0:ℝ) ≤ s := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      rcases eq_or_lt_of_le hs1 with h1 | h1
      · rw [h1]
        simp [hcpos]
      · have hsc : (0:ℝ) ≤ (s : ℝ) * c := mul_nonneg hs0 hcpos.le
        linarith
    have hpath : (1 - (s : ℝ)) • (a - Z) + (s : ℝ) • (b - Z)
        = ((1 - (s : ℝ)) + (s : ℝ) * c) • (a - Z) := by
      rw [hc, smul_smul, add_smul]
    show Circle.exp (Complex.arg (a - Z))
        = bearing ((1 - (s : ℝ)) • (a - Z) + (s : ℝ) • (b - Z))
    rw [hpath]
    unfold bearing
    rw [Complex.real_smul, Complex.arg_real_mul _ hcoef]
  unfold segChange
  rw [hreads.eval, sub_self]

/-- Trichotomy packaging: sign of `segChange` is the sign of the
edge determinant, magnitude `< π`. -/
theorem segChange_abs_lt_pi {a b Z : ℂ} (h : SegClear a b Z) :
    |segChange a b Z| < π := by
  rcases lt_trichotomy (det2 (a - Z) (b - Z)) 0 with hd | hd | hd
  · have := segChange_mem_Ioo_of_det_neg h hd
    rw [abs_lt]
    constructor <;> linarith [this.1, this.2, Real.pi_pos]
  · rw [segChange_eq_zero_of_det_eq_zero h hd]
    simp [Real.pi_pos]
  · have := segChange_mem_Ioo_of_det_pos h hd
    rw [abs_lt]
    constructor <;> linarith [this.1, this.2, Real.pi_pos]

theorem segChange_pos_iff {a b Z : ℂ} (h : SegClear a b Z) :
    0 < segChange a b Z ↔ 0 < det2 (a - Z) (b - Z) := by
  constructor
  · intro hpos
    rcases lt_trichotomy (det2 (a - Z) (b - Z)) 0 with hd | hd | hd
    · have := segChange_mem_Ioo_of_det_neg h hd
      linarith [this.2]
    · rw [segChange_eq_zero_of_det_eq_zero h hd] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact hd
  · intro hd
    exact (segChange_mem_Ioo_of_det_pos h hd).1

theorem segChange_nonpos_of_det_nonpos {a b Z : ℂ}
    (h : SegClear a b Z) (hd : det2 (a - Z) (b - Z) ≤ 0) :
    segChange a b Z ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  have := (segChange_pos_iff h).mp hpos
  linarith

/-- Bearing ratio of a segment change. -/
theorem exp_segChange {a b Z : ℂ} (h : SegClear a b Z) :
    Circle.exp (segChange a b Z)
      = bearing (b - Z) / bearing (a - Z) := by
  have hexp := (segChange_clear h).exp
  simpa [segChange] using hexp

/-- Reversing a segment negates its change. -/
theorem segChange_antisymm {a b Z : ℂ} (h : SegClear a b Z) :
    segChange b a Z = -segChange a b Z := by
  have hfun : (fun s : I => (1 - (s : ℝ)) • (b - Z)
        + (s : ℝ) • (a - Z))
      = (fun s : I =>
          (fun t : I => (1 - (t : ℝ)) • (a - Z)
            + (t : ℝ) • (b - Z))
            ⟨1 - s, by constructor <;> linarith [s.2.1, s.2.2]⟩) := by
    funext s
    show (1 - (s : ℝ)) • (b - Z) + (s : ℝ) • (a - Z)
        = (1 - (1 - (s : ℝ))) • (a - Z)
          + (1 - (s : ℝ)) • (b - Z)
    module
  unfold segChange
  rw [hfun, change_reverse (segChange_clear h)]

/-! ## The triangle winding lemma -/

/-- Strict interior of the CCW triangle `a b c`, as the three
edge-determinant signs. -/
def TriInside (a b c Z : ℂ) : Prop :=
  0 < det2 (b - a) (Z - a) ∧ 0 < det2 (c - b) (Z - b)
    ∧ 0 < det2 (a - c) (Z - c)

/-- Triangle indicator: `1` strictly inside, `0` otherwise. -/
def triInd (a b c Z : ℂ) : ℝ :=
  @ite ℝ (TriInside a b c Z) (Classical.propDecidable _) 1 0

/-- **Triangle winding lemma.**  For a CCW triangle and `Z` off
its boundary, the three directed segment changes sum to `2π` if
`Z` is strictly inside and to `0` otherwise. -/
theorem triangle_segChange_sum {a b c Z : ℂ}
    (hccw : 0 < det2 (b - a) (c - a))
    (hab : SegClear a b Z) (hbc : SegClear b c Z)
    (hca : SegClear c a Z) :
    segChange a b Z + segChange b c Z + segChange c a Z
      = 2 * π * triInd a b c Z := by
  classical
  -- Edge determinants in the two guises.
  have hd1 : det2 (a - Z) (b - Z) = det2 (b - a) (Z - a) :=
    det2_sub_sub a b Z
  have hd2 : det2 (b - Z) (c - Z) = det2 (c - b) (Z - b) :=
    det2_sub_sub b c Z
  have hd3 : det2 (c - Z) (a - Z) = det2 (a - c) (Z - c) :=
    det2_sub_sub c a Z
  -- The three determinants sum to twice the signed area.
  have hdsum : det2 (b - a) (Z - a) + det2 (c - b) (Z - b)
      + det2 (a - c) (Z - c) = det2 (b - a) (c - a) := by
    simp only [det2, Complex.sub_re, Complex.sub_im]
    ring
  -- The sum of changes is a multiple of `2π`.
  have hexp : Circle.exp
      (segChange a b Z + segChange b c Z + segChange c a Z) = 1 := by
    rw [Circle.exp_add, Circle.exp_add, exp_segChange hab,
      exp_segChange hbc, exp_segChange hca]
    field_simp
    rw [div_eq_one]
    ac_rfl
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hexp
  -- Magnitude bounds on each term.
  have hb1 := segChange_abs_lt_pi hab
  have hb2 := segChange_abs_lt_pi hbc
  have hb3 := segChange_abs_lt_pi hca
  rw [abs_lt] at hb1 hb2 hb3
  by_cases hins : TriInside a b c Z
  · have htri : triInd a b c Z = 1 := by
      unfold triInd
      rw [if_pos hins]
    obtain ⟨hi1, hi2, hi3⟩ := hins
    have hp1 : 0 < segChange a b Z :=
      (segChange_pos_iff hab).mpr (by rw [hd1]; exact hi1)
    have hp2 : 0 < segChange b c Z :=
      (segChange_pos_iff hbc).mpr (by rw [hd2]; exact hi2)
    have hp3 : 0 < segChange c a Z :=
      (segChange_pos_iff hca).mpr (by rw [hd3]; exact hi3)
    have hsum : segChange a b Z + segChange b c Z
        + segChange c a Z = 2 * π := by
      have hpi := Real.pi_pos
      have h2pi : (0:ℝ) < 2 * π := by linarith
      have hgt : (0:ℝ) < n := by
        have h : (0:ℝ) * (2 * π) < n * (2 * π) := by
          rw [zero_mul, ← hn]
          linarith [hp1, hp2, hp3]
        exact (mul_lt_mul_right h2pi).mp h
      have hlt : (n:ℝ) < 3 / 2 := by
        have h : (n:ℝ) * (2 * π) < (3 / 2) * (2 * π) := by
          rw [← hn]
          linarith [hb1.2, hb2.2, hb3.2]
        exact (mul_lt_mul_right h2pi).mp h
      have hn1 : n = 1 := by
        have h1 : 0 < n := by exact_mod_cast hgt
        have h2 : n < 2 := by
          by_contra hcon
          push_neg at hcon
          have : (2:ℝ) ≤ n := by exact_mod_cast hcon
          linarith
        omega
      rw [hn, hn1]
      norm_num
    rw [hsum, htri]
    ring
  · -- Mixed signs: some determinant nonpositive, some positive.
    have htri : triInd a b c Z = 0 := by
      unfold triInd
      rw [if_neg hins]
    have hsome_nonpos : det2 (b - a) (Z - a) ≤ 0
        ∨ det2 (c - b) (Z - b) ≤ 0
        ∨ det2 (a - c) (Z - c) ≤ 0 := by
      rcases lt_or_ge 0 (det2 (b - a) (Z - a)) with hd1' | hd1'
      · rcases lt_or_ge 0 (det2 (c - b) (Z - b)) with hd2' | hd2'
        · rcases lt_or_ge 0 (det2 (a - c) (Z - c)) with hd3' | hd3'
          · exact absurd ⟨hd1', hd2', hd3'⟩ hins
          · exact Or.inr (Or.inr hd3')
        · exact Or.inr (Or.inl hd2')
      · exact Or.inl hd1'
    have hsome_pos : 0 < det2 (b - a) (Z - a)
        ∨ 0 < det2 (c - b) (Z - b)
        ∨ 0 < det2 (a - c) (Z - c) := by
      rcases lt_or_ge 0 (det2 (b - a) (Z - a)) with hd1' | hd1'
      · exact Or.inl hd1'
      · rcases lt_or_ge 0 (det2 (c - b) (Z - b)) with hd2' | hd2'
        · exact Or.inr (Or.inl hd2')
        · rcases lt_or_ge 0 (det2 (a - c) (Z - c)) with hd3' | hd3'
          · exact Or.inr (Or.inr hd3')
          · linarith [hdsum, hccw, hd1', hd2', hd3']
    have hupper : segChange a b Z + segChange b c Z
        + segChange c a Z < 2 * π := by
      rcases hsome_nonpos with hd | hd | hd
      · have := segChange_nonpos_of_det_nonpos hab (by rw [hd1]; exact hd)
        linarith [hb2.2, hb3.2, this]
      · have := segChange_nonpos_of_det_nonpos hbc (by rw [hd2]; exact hd)
        linarith [hb1.2, hb3.2, this]
      · have := segChange_nonpos_of_det_nonpos hca (by rw [hd3]; exact hd)
        linarith [hb1.2, hb2.2, this]
    have hlower : -(2 * π) < segChange a b Z + segChange b c Z
        + segChange c a Z := by
      rcases hsome_pos with hd | hd | hd
      · have : 0 < segChange a b Z :=
          (segChange_pos_iff hab).mpr (by rw [hd1]; exact hd)
        linarith [hb2.1, hb3.1, this]
      · have : 0 < segChange b c Z :=
          (segChange_pos_iff hbc).mpr (by rw [hd2]; exact hd)
        linarith [hb1.1, hb3.1, this]
      · have : 0 < segChange c a Z :=
          (segChange_pos_iff hca).mpr (by rw [hd3]; exact hd)
        linarith [hb1.1, hb2.1, this]
    have hsum : segChange a b Z + segChange b c Z
        + segChange c a Z = 0 := by
      have hpi := Real.pi_pos
      have h2pi : (0:ℝ) < 2 * π := by linarith
      have hlt : (n:ℝ) < 1 := by
        have h : (n:ℝ) * (2 * π) < 1 * (2 * π) := by
          rw [one_mul, ← hn]
          exact hupper
        exact (mul_lt_mul_right h2pi).mp h
      have hgt : (-1:ℝ) < n := by
        have h : (-1:ℝ) * (2 * π) < n * (2 * π) := by
          rw [← hn]
          linarith [hlower]
        exact (mul_lt_mul_right h2pi).mp h
      have hn0 : n = 0 := by
        have h1 : n < 1 := by exact_mod_cast hlt
        have h2 : -1 < n := by exact_mod_cast hgt
        omega
      rw [hn, hn0]
      norm_num
    rw [hsum, htri]
    ring


/-! ## Sign reflection for `zsign` -/

theorem zsign_mem (q : Z3) :
    zsign q = -1 ∨ zsign q = 0 ∨ zsign q = 1 := by
  unfold zsign
  split_ifs <;> simp

theorem irrational_sqrt_three : Irrational (Real.sqrt 3) := by
  have h := (irrational_sqrt_natCast_iff (n := 3)).mpr (by decide)
  simpa using h

/-- `a + b√3 = 0` with integer coefficients forces `a = b = 0`. -/
theorem zeval_eq_zero_iff {q : Z3} : zeval q = 0 ↔ q = (0, 0) := by
  constructor
  · intro h
    by_cases hb : q.2 = 0
    · have ha : q.1 = 0 := by
        have h' : (q.1 : ℝ) = 0 := by simpa [zeval, hb] using h
        exact_mod_cast h'
      exact Prod.ext ha hb
    · exfalso
      apply irrational_sqrt_three
      refine ⟨-q.1 / q.2, ?_⟩
      have hb' : (q.2 : ℝ) ≠ 0 := by exact_mod_cast hb
      have h' : (q.1 : ℝ) + q.2 * Real.sqrt 3 = 0 := h
      push_cast
      rw [div_eq_iff hb']
      linarith [h']
  · rintro rfl
    simp [zeval]

theorem zsign_eq_zero_imp {q : Z3} (h : zsign q = 0) :
    zeval q = 0 := by
  unfold zsign at h
  by_cases hc1 : 0 < q.1 ∧ 0 ≤ q.2
  · rw [if_pos hc1] at h; omega
  by_cases hc2 : q.1 < 0 ∧ q.2 ≤ 0
  · rw [if_neg hc1, if_pos hc2] at h; omega
  by_cases hc3 : q.1 = 0 ∧ q.2 = 0
  · simp [zeval, hc3.1, hc3.2]
  by_cases hc4 : 3 * q.2 ^ 2 < q.1 ^ 2
  · rw [if_neg hc1, if_neg hc2, if_neg hc3, if_pos hc4] at h
    by_cases hc5 : 0 < q.1
    · rw [if_pos hc5] at h; omega
    · rw [if_neg hc5] at h; omega
  by_cases hc6 : q.1 ^ 2 < 3 * q.2 ^ 2
  · rw [if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4,
      if_pos hc6] at h
    by_cases hc7 : 0 < q.2
    · rw [if_pos hc7] at h; omega
    · rw [if_neg hc7] at h; omega
  -- Final branch: `q.1 ^ 2 = 3 * q.2 ^ 2`.
  have hsq : q.1 ^ 2 = 3 * q.2 ^ 2 := by omega
  by_cases hb : q.2 = 0
  · have ha : q.1 = 0 := by
      rw [hb] at hsq
      simp at hsq
      exact hsq
    simp [zeval, ha, hb]
  · exfalso
    apply irrational_sqrt_three
    refine ⟨|q.1 / q.2|, ?_⟩
    have hb' : (q.2 : ℝ) ≠ 0 := by exact_mod_cast hb
    have hsq' : (Real.sqrt 3) ^ 2 = ((q.1 : ℝ) / q.2) ^ 2 := by
      rw [sqrt3_sq, div_pow]
      have hcast : (q.1 : ℝ) ^ 2 = 3 * (q.2 : ℝ) ^ 2 := by
        exact_mod_cast hsq
      rw [hcast]
      field_simp
    have habs : Real.sqrt 3 = |(q.1 : ℝ) / q.2| := by
      have h := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq'
      rwa [abs_of_pos sqrt3_pos] at h
    push_cast
    exact habs.symm

/-- Nonpositive sign reflection, needed for separating-edge
certificates where shared vertices give determinant `0`. -/
theorem zsign_nonpos {q : Z3} (h : zsign q ≤ 0) :
    zeval q ≤ 0 := by
  rcases zsign_mem q with h1 | h1 | h1
  · exact (zsign_neg h1).le
  · rw [zsign_eq_zero_imp h1]
  · omega

/-! ## The split-lobe triangulation -/

/-- The 19 ear-clipping triangles, as vertex index triples.
Mirrored in `research/2026-12-25-triangle-winding.py`. -/
def tri : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 2, 3)
  | 1 => (1, 3, 4)
  | 2 => (1, 4, 5)
  | 3 => (5, 6, 7)
  | 4 => (5, 7, 8)
  | 5 => (1, 5, 8)
  | 6 => (1, 8, 9)
  | 7 => (0, 1, 9)
  | 8 => (0, 9, 10)
  | 9 => (0, 10, 11)
  | 10 => (0, 11, 12)
  | 11 => (20, 0, 12)
  | 12 => (20, 12, 13)
  | 13 => (20, 13, 14)
  | 14 => (20, 14, 15)
  | 15 => (15, 16, 17)
  | 16 => (15, 17, 18)
  | 17 => (15, 18, 19)
  | 18 => (15, 19, 20)
  | _ => (0, 0, 0)

/-- The 18 interior diagonals, as unordered vertex pairs. -/
def diagPairs : List (ℕ × ℕ) :=
  [(0, 9), (0, 10), (0, 11), (0, 12), (1, 3), (1, 4), (1, 5),
   (1, 8), (1, 9), (5, 7), (5, 8), (12, 20), (13, 20),
   (14, 20), (15, 17), (15, 18), (15, 19), (15, 20)]

def triEdges (t : ℕ × ℕ × ℕ) : List (ℕ × ℕ) :=
  [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

def triVerts (t : ℕ × ℕ × ℕ) : List ℕ := [t.1, t.2.1, t.2.2]

/-- CCW certificate for all 19 triangles. -/
def triCcwCheck : Bool :=
  (List.range 19).all fun k =>
    zsign (detZ (psub (VZ (tri k).2.1) (VZ (tri k).1))
      (psub (VZ (tri k).2.2) (VZ (tri k).1))) == 1

theorem triCcwCheck_true : triCcwCheck = true := by decide

theorem tri_ccw {k : ℕ} (hk : k < 19) :
    0 < det2 (V (tri k).2.1 - V (tri k).1)
      (V (tri k).2.2 - V (tri k).1) := by
  have h := triCcwCheck_true
  unfold triCcwCheck at h
  rw [List.all_eq_true] at h
  specialize h k (List.mem_range.mpr hk)
  simp only [beq_iff_eq] at h
  rw [det2_vertex_sub]
  exact div_pos (zsign_pos h) (by norm_num)

/-- Separating-edge check for a pair of triangles: some directed
edge of one has all vertices of the other on its outer side. -/
def sepTriOk (k j : ℕ) : Bool :=
  ((triEdges (tri k)).any fun e =>
    (triVerts (tri j)).all fun v =>
      zsign (detZ (psub (VZ e.2) (VZ e.1))
        (psub (VZ v) (VZ e.1))) ≤ 0)
  || ((triEdges (tri j)).any fun e =>
    (triVerts (tri k)).all fun v =>
      zsign (detZ (psub (VZ e.2) (VZ e.1))
        (psub (VZ v) (VZ e.1))) ≤ 0)

def sepTriCheck : Bool :=
  (List.range 19).all fun k => (List.range 19).all fun j =>
    k == j || sepTriOk k j

theorem sepTriCheck_true : sepTriCheck = true := by decide

theorem sepTriOk_of {k j : ℕ} (hk : k < 19) (hj : j < 19)
    (hkj : k ≠ j) : sepTriOk k j = true := by
  have h := sepTriCheck_true
  unfold sepTriCheck at h
  rw [List.all_eq_true] at h
  specialize h k (List.mem_range.mpr hk)
  rw [List.all_eq_true] at h
  specialize h j (List.mem_range.mpr hj)
  simpa [hkj] using h

/-! ## Barycentric coordinates and disjoint interiors -/

/-- Strictly inside a CCW triangle, `Z` is a positive convex
combination of the vertices. -/
theorem triInside_barycentric {a b c Z : ℂ}
    (hccw : 0 < det2 (b - a) (c - a))
    (h : TriInside a b c Z) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1
      ∧ Z = α • a + β • b + γ • c := by
  obtain ⟨hi1, hi2, hi3⟩ := h
  set D : ℝ := det2 (b - a) (c - a) with hD
  have hdsum : det2 (b - a) (Z - a) + det2 (c - b) (Z - b)
      + det2 (a - c) (Z - c) = D := by
    simp only [hD, det2, Complex.sub_re, Complex.sub_im]
    ring
  refine ⟨det2 (c - b) (Z - b) / D, det2 (a - c) (Z - c) / D,
    det2 (b - a) (Z - a) / D,
    div_pos hi2 hccw, div_pos hi3 hccw, div_pos hi1 hccw, ?_, ?_⟩
  · field_simp
    linarith [hdsum]
  · have hDne : D ≠ 0 := ne_of_gt hccw
    apply Complex.ext <;>
      simp only [det2, Complex.real_smul, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im] <;>
      field_simp [hDne] <;>
      rw [hD] <;>
      simp only [det2, Complex.sub_re, Complex.sub_im] <;>
      ring

/-- If `Z` is strictly inside triangle `t` and `e` is a directed
edge of `t`, the edge determinant at `Z` is positive. -/
theorem det_pos_of_triInside_edge {t : ℕ × ℕ × ℕ} {Z : ℂ}
    (h : TriInside (V t.1) (V t.2.1) (V t.2.2) Z)
    {e : ℕ × ℕ} (he : e ∈ triEdges t) :
    0 < det2 (V e.2 - V e.1) (Z - V e.1) := by
  obtain ⟨hi1, hi2, hi3⟩ := h
  simp only [triEdges, List.mem_cons, List.mem_nil_iff,
    or_false, Prod.mk.injEq] at he
  rcases he with rfl | rfl | rfl
  · exact hi1
  · exact hi2
  · exact hi3

/-- Separating-edge contradiction: `Z` cannot be strictly inside
both triangles of a separated pair. -/
theorem not_triInside_both_of_sep {k j : ℕ} (hk : k < 19)
    (hj : j < 19) {Z : ℂ}
    (hsep : (∃ e ∈ triEdges (tri k),
        ∀ v ∈ triVerts (tri j),
          zsign (detZ (psub (VZ e.2) (VZ e.1))
            (psub (VZ v) (VZ e.1))) ≤ 0)
      ∨ (∃ e ∈ triEdges (tri j),
        ∀ v ∈ triVerts (tri k),
          zsign (detZ (psub (VZ e.2) (VZ e.1))
            (psub (VZ v) (VZ e.1))) ≤ 0)) :
    ¬ (TriInside (V (tri k).1) (V (tri k).2.1) (V (tri k).2.2) Z
      ∧ TriInside (V (tri j).1) (V (tri j).2.1)
        (V (tri j).2.2) Z) := by
  -- One direction, applied twice by symmetry.
  have aux : ∀ {m n : ℕ}, m < 19 → n < 19 →
      (∃ e ∈ triEdges (tri m),
        ∀ v ∈ triVerts (tri n),
          zsign (detZ (psub (VZ e.2) (VZ e.1))
            (psub (VZ v) (VZ e.1))) ≤ 0) →
      TriInside (V (tri m).1) (V (tri m).2.1) (V (tri m).2.2) Z →
      TriInside (V (tri n).1) (V (tri n).2.1) (V (tri n).2.2) Z →
      False := by
    intro m n hm hn hsep hm_in hn_in
    obtain ⟨e, he_edge, he_sep⟩ := hsep
    have hpos : 0 < det2 (V e.2 - V e.1) (Z - V e.1) :=
      det_pos_of_triInside_edge hm_in he_edge
    have hle : ∀ v ∈ triVerts (tri n),
        det2 (V e.2 - V e.1) (V v - V e.1) ≤ 0 := by
      intro v hv
      rw [det2_vertex_sub]
      exact div_nonpos_of_nonpos_of_nonneg
        (zsign_nonpos (he_sep v hv)) (by norm_num)
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hZ⟩ :=
      triInside_barycentric (tri_ccw hn) hn_in
    have hverts : (tri n).1 ∈ triVerts (tri n)
        ∧ (tri n).2.1 ∈ triVerts (tri n)
        ∧ (tri n).2.2 ∈ triVerts (tri n) := by
      simp [triVerts]
    have hd1 := hle _ hverts.1
    have hd2 := hle _ hverts.2.1
    have hd3 := hle _ hverts.2.2
    have hdecomp : Z - V e.1
        = α • (V (tri n).1 - V e.1)
          + β • (V (tri n).2.1 - V e.1)
          + γ • (V (tri n).2.2 - V e.1) := by
      rw [hZ]
      have hone : (α + β + γ) • V e.1 = V e.1 := by
        rw [hsum, one_smul]
      calc α • V (tri n).1 + β • V (tri n).2.1
            + γ • V (tri n).2.2 - V e.1
          = α • V (tri n).1 + β • V (tri n).2.1
            + γ • V (tri n).2.2 - (α + β + γ) • V e.1 := by
            rw [hone]
        _ = α • (V (tri n).1 - V e.1)
            + β • (V (tri n).2.1 - V e.1)
            + γ • (V (tri n).2.2 - V e.1) := by module
    have hdet_eq : det2 (V e.2 - V e.1) (Z - V e.1)
        = α * det2 (V e.2 - V e.1) (V (tri n).1 - V e.1)
          + β * det2 (V e.2 - V e.1) (V (tri n).2.1 - V e.1)
          + γ * det2 (V e.2 - V e.1)
            (V (tri n).2.2 - V e.1) := by
      rw [hdecomp, det2_add_right, det2_add_right,
        det2_smul_right, det2_smul_right, det2_smul_right]
    have hnonpos : det2 (V e.2 - V e.1) (Z - V e.1) ≤ 0 := by
      rw [hdet_eq]
      have t1 : α * det2 (V e.2 - V e.1)
          (V (tri n).1 - V e.1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hα.le hd1
      have t2 : β * det2 (V e.2 - V e.1)
          (V (tri n).2.1 - V e.1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hβ.le hd2
      have t3 : γ * det2 (V e.2 - V e.1)
          (V (tri n).2.2 - V e.1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hγ.le hd3
      linarith
    linarith
  rintro ⟨hk_in, hj_in⟩
  rcases hsep with hsep | hsep
  · exact aux hk hj hsep hk_in hj_in
  · exact aux hj hk hsep hj_in hk_in

/-- No point is strictly inside two distinct triangulation
triangles. -/
theorem not_triInside_both {k j : ℕ} (hk : k < 19) (hj : j < 19)
    (hkj : k ≠ j) {Z : ℂ} :
    ¬ (TriInside (V (tri k).1) (V (tri k).2.1) (V (tri k).2.2) Z
      ∧ TriInside (V (tri j).1) (V (tri j).2.1)
        (V (tri j).2.2) Z) := by
  apply not_triInside_both_of_sep hk hj
  have h := sepTriOk_of hk hj hkj
  unfold sepTriOk at h
  simp only [Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr h

/-! ## The indicator sum -/

/-- Sum of the 19 triangle indicators at `Z`. -/
def indSum (Z : ℂ) : ℝ :=
  ∑ k ∈ Finset.range 19,
    triInd (V (tri k).1) (V (tri k).2.1) (V (tri k).2.2) Z

theorem triInd_eq_one_iff {a b c Z : ℂ} :
    triInd a b c Z = 1 ↔ TriInside a b c Z := by
  classical
  unfold triInd
  by_cases h : TriInside a b c Z
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨fun h01 => by norm_num at h01, fun h' => absurd h' h⟩

theorem triInd_eq_zero_of_not_inside {a b c Z : ℂ}
    (h : ¬ TriInside a b c Z) : triInd a b c Z = 0 := by
  classical
  unfold triInd
  rw [if_neg h]

/-- The indicator sum is `0` or `1`: at most one triangle
contains `Z` strictly. -/
theorem indSum_eq_zero_or_one (Z : ℂ) :
    indSum Z = 0 ∨ indSum Z = 1 := by
  classical
  by_cases hex : ∃ k < 19,
      TriInside (V (tri k).1) (V (tri k).2.1) (V (tri k).2.2) Z
  · obtain ⟨k, hk, hk_in⟩ := hex
    right
    unfold indSum
    rw [Finset.sum_eq_single k]
    · exact triInd_eq_one_iff.mpr hk_in
    · intro j hj hjk
      apply triInd_eq_zero_of_not_inside
      intro hj_in
      exact not_triInside_both hk (Finset.mem_range.mp hj)
        (Ne.symm hjk) ⟨hk_in, hj_in⟩
    · intro hcon
      exact absurd (Finset.mem_range.mpr hk) hcon
  · left
    unfold indSum
    apply Finset.sum_eq_zero
    intro k hk
    apply triInd_eq_zero_of_not_inside
    intro hk_in
    exact hex ⟨k, Finset.mem_range.mp hk, hk_in⟩


/-! ## Segment points lie on the curve -/

theorem τ_mem_Icc {i : ℕ} (hi : i ≤ 21) : τ i ∈ Icc (0:ℝ) 1 := by
  interval_cases i <;> norm_num [τ]

/-- A point of polygon segment `i` is a value of `γ`. -/
theorem seg_point_mem_range {i : ℕ} (hi : i < 21) (s : I) :
    (1 - (s : ℝ)) • V i + (s : ℝ) • V (i + 1) ∈ range γ := by
  set t : ℝ := τ i + (s : ℝ) * (τ (i + 1) - τ i) with ht
  have hgap : 0 < τ (i + 1) - τ i := τ_gap_pos hi
  have ht_mem : t ∈ Icc (τ i) (τ (i + 1)) := by
    constructor
    · have : (0:ℝ) ≤ (s : ℝ) * (τ (i + 1) - τ i) :=
        mul_nonneg s.2.1 hgap.le
      linarith
    · have : (s : ℝ) * (τ (i + 1) - τ i) ≤ τ (i + 1) - τ i := by
        have h := mul_le_mul_of_nonneg_right s.2.2 hgap.le
        simpa using h
      linarith
  have hγt : γ t = (1 - (s : ℝ)) • V i + (s : ℝ) • V (i + 1) := by
    have hseg : SplitLobe.seg i t
        = (1 - (s : ℝ)) • V i + (s : ℝ) • V (i + 1) := by
      rw [seg_eq_combo]
      have hfrac : frac i t = (s : ℝ) := by
        unfold frac
        rw [ht]
        field_simp
      rw [hfrac]
    by_cases ht1 : t < 1
    · rw [γ_eq_seg hi ht_mem ht1, hseg]
    · have ht_eq : t = 1 := by
        have hle : t ≤ 1 := le_trans ht_mem.2 (τ_mem_Icc (by omega)).2
        linarith
      have hτ1 : τ (i + 1) = 1 := by
        have hle : τ (i + 1) ≤ 1 := (τ_mem_Icc (by omega)).2
        linarith [ht_mem.2, ht_eq]
      have hVi1 : V (i + 1) = 0 := by
        have h := γ_at_τ (i := i + 1) (by omega)
        rw [hτ1, γ_one] at h
        exact h.symm
      rw [← hseg, ht_eq, γ_one, seg_eq_combo]
      have hfrac : frac i 1 = 1 := by
        unfold frac
        rw [hτ1]
        exact div_self (sub_ne_zero.mpr (ne_of_gt
          (by linarith [τ_gap_pos hi] : (1:ℝ) > τ i)))
      rw [hfrac, hVi1]
      module
  exact ⟨t, hγt⟩

/-- Polygon edges are clear of any point off the curve. -/
theorem segClear_polygon_edge {i : ℕ} (hi : i < 21) {Z : ℂ}
    (hZ : Z ∉ range γ) : SegClear (V i) (V (i + 1)) Z := by
  intro s hs
  apply hZ
  have hmem := seg_point_mem_range hi s
  rwa [hs] at hmem

theorem V_twentyone_eq_V_zero : V 21 = V 0 := by
  rw [V_twentyone, V_zero]

theorem segClear_edge_20_0 {Z : ℂ} (hZ : Z ∉ range γ) :
    SegClear (V 20) (V 0) Z := by
  have h := segClear_polygon_edge (i := 20) (by norm_num) hZ
  rwa [show (20 + 1 : ℕ) = 21 from rfl, V_twentyone_eq_V_zero] at h

/-- Clearance is symmetric in the segment endpoints. -/
theorem segClear_symm {a b Z : ℂ} (h : SegClear a b Z) :
    SegClear b a Z := by
  intro s hs
  apply h ⟨1 - (s : ℝ), by constructor <;> linarith [s.2.1, s.2.2]⟩
  show (1 - (1 - (s : ℝ))) • a + (1 - (s : ℝ)) • b = Z
  have heq : (1 - (1 - (s : ℝ))) • a + (1 - (s : ℝ)) • b
      = (1 - (s : ℝ)) • b + (s : ℝ) • a := by module
  rw [heq]
  exact hs

theorem segChange_add_antisymm {a b Z : ℂ} (h : SegClear a b Z) :
    segChange a b Z + segChange b a Z = 0 := by
  rw [segChange_antisymm h]
  ring

/-! ## Winding as a sum of segment changes -/

theorem sum_range_sub_telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The winding of the split-lobe curve is the sum of its 21
directed segment changes, divided by `2π`. -/
theorem winding_eq_sum_segChange {Z : ℂ} (hZ : Z ∉ range γ) :
    winding γ Z
      = (∑ i ∈ Finset.range 21,
          segChange (V i) (V (i + 1)) Z) / (2 * π) := by
  have hclear : Clear (fun s : I => γ s - Z) :=
    ⟨continuous_γ.comp continuous_subtype_val |>.sub continuous_const,
      fun s => sub_ne_zero.mpr (fun h => hZ ⟨s, by simpa using h⟩)⟩
  obtain ⟨l, hl⟩ := hclear.lift
  -- Lift values at vertex parameters.
  set f : ℕ → ℝ := fun i =>
    if h : i ≤ 21 then l ⟨τ i, τ_mem_Icc h⟩ else l 1 with hf
  have hf21 : f 21 = l 1 := by
    simp only [hf, dif_pos le_rfl]
    congr 1
  have hf0 : f 0 = l 0 := by
    simp only [hf, dif_pos (by norm_num : (0:ℕ) ≤ 21)]
    congr 1
  have hpiece : ∀ i < 21,
      segChange (V i) (V (i + 1)) Z = f (i + 1) - f i := by
    intro i hi
    have hgap : 0 < τ (i + 1) - τ i := τ_gap_pos hi
    -- The reparametrized lift on segment `i`.
    set l' : I → ℝ := fun s =>
      l ⟨τ i + (s : ℝ) * (τ (i + 1) - τ i), by
        constructor
        · have h1 : (0:ℝ) ≤ τ i := (τ_mem_Icc (by omega)).1
          have h2 : (0:ℝ) ≤ (s : ℝ) * (τ (i + 1) - τ i) :=
            mul_nonneg s.2.1 hgap.le
          linarith
        · have h1 : τ (i + 1) ≤ 1 := (τ_mem_Icc (by omega)).2
          have h2 : (s : ℝ) * (τ (i + 1) - τ i)
              ≤ τ (i + 1) - τ i := by
            have h := mul_le_mul_of_nonneg_right s.2.2 hgap.le
            simpa using h
          linarith⟩ with hl'
    have hreads : Reads
        (fun s : I => (1 - (s : ℝ)) • (V i - Z)
          + (s : ℝ) • (V (i + 1) - Z)) l' := by
      constructor
      · apply hl.1.comp
        apply Continuous.subtype_mk
        fun_prop
      · intro s
        have hmem := seg_point_mem_range hi s
        obtain ⟨t, ht⟩ := hmem
        -- The affine point is `γ` at the reparametrized time.
        have hγt : γ (τ i + (s : ℝ) * (τ (i + 1) - τ i))
            = (1 - (s : ℝ)) • V i + (s : ℝ) • V (i + 1) := by
          have ht_mem : τ i + (s : ℝ) * (τ (i + 1) - τ i)
              ∈ Icc (τ i) (τ (i + 1)) := by
            constructor
            · have h2 : (0:ℝ) ≤ (s : ℝ) * (τ (i + 1) - τ i) :=
                mul_nonneg s.2.1 hgap.le
              linarith
            · have h2 : (s : ℝ) * (τ (i + 1) - τ i)
                  ≤ τ (i + 1) - τ i := by
                have h := mul_le_mul_of_nonneg_right s.2.2 hgap.le
                simpa using h
              linarith
          by_cases ht1 : τ i + (s : ℝ) * (τ (i + 1) - τ i) < 1
          · rw [γ_eq_seg hi ht_mem ht1, seg_eq_combo]
            have hfrac : frac i (τ i + (s : ℝ) * (τ (i + 1) - τ i))
                = (s : ℝ) := by
              unfold frac
              field_simp
            rw [hfrac]
          · have ht_eq : τ i + (s : ℝ) * (τ (i + 1) - τ i) = 1 := by
              have hle : τ i + (s : ℝ) * (τ (i + 1) - τ i) ≤ 1 :=
                le_trans ht_mem.2 (τ_mem_Icc (by omega)).2
              linarith
            have hτ1 : τ (i + 1) = 1 := by
              have hle : τ (i + 1) ≤ 1 := (τ_mem_Icc (by omega)).2
              linarith [ht_mem.2, ht_eq]
            have hVi1 : V (i + 1) = 0 := by
              have h := γ_at_τ (i := i + 1) (by omega)
              rw [hτ1, γ_one] at h
              exact h.symm
            have hs1 : (s : ℝ) = 1 := by
              by_cases hsne : (s : ℝ) = 1
              · exact hsne
              · exfalso
                have hslt : (s : ℝ) < 1 :=
                  lt_of_le_of_ne s.2.2 hsne
                have hlt : (s : ℝ) * (τ (i + 1) - τ i)
                    < τ (i + 1) - τ i :=
                  mul_lt_of_lt_one_left hgap hslt
                linarith [ht_eq, hτ1]
            rw [ht_eq, γ_one, hs1, hVi1]
            simp
        have haffine : (1 - (s : ℝ)) • (V i - Z)
            + (s : ℝ) • (V (i + 1) - Z)
            = γ (τ i + (s : ℝ) * (τ (i + 1) - τ i)) - Z := by
          rw [hγt]
          module
        show Circle.exp (l' s)
          = bearing ((1 - (s : ℝ)) • (V i - Z)
            + (s : ℝ) • (V (i + 1) - Z))
        rw [haffine]
        exact hl.2 _
    have hchange : segChange (V i) (V (i + 1)) Z
        = l' 1 - l' 0 := hreads.eval
    rw [hchange]
    have h1 : l' 1 = f (i + 1) := by
      simp only [hl', hf, dif_pos (by omega : i + 1 ≤ 21)]
      congr 1
      apply Subtype.ext
      show τ i + ((1 : I) : ℝ) * (τ (i + 1) - τ i) = τ (i + 1)
      simp
    have h0 : l' 0 = f i := by
      simp only [hl', hf, dif_pos (by omega : i ≤ 21)]
      congr 1
      apply Subtype.ext
      show τ i + ((0 : I) : ℝ) * (τ (i + 1) - τ i) = τ i
      simp
    rw [h1, h0]
  unfold winding
  rw [hl.eval]
  congr 1
  rw [← hf21, ← hf0, ← sum_range_sub_telescope f 21]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hpiece i (Finset.mem_range.mp hi)]

/-! ## Edge pairing: triangle sums equal the polygon sum -/

/-- Every triangle edge is clear, given the point is off the
curve and off every diagonal. -/
theorem tri_edge_clear {Z : ℂ} (hZ : Z ∉ range γ)
    (hdiag : ∀ i j : ℕ, (i, j) ∈ diagPairs →
      SegClear (V i) (V j) Z)
    {k : ℕ} (hk : k < 19) :
    SegClear (V (tri k).1) (V (tri k).2.1) Z
      ∧ SegClear (V (tri k).2.1) (V (tri k).2.2) Z
      ∧ SegClear (V (tri k).2.2) (V (tri k).1) Z := by
  interval_cases k <;> refine ⟨?_, ?_, ?_⟩ <;>
    first
      | exact segClear_polygon_edge (by decide) hZ
      | exact segClear_edge_20_0 hZ
      | exact hdiag _ _ (by decide)
      | exact segClear_symm (hdiag _ _ (by decide))

/-- Sum of the 19 triangle boundary changes equals the polygon
segment-change sum: interior diagonals cancel in reversed
pairs, boundary edges are exactly the polygon edges. -/
theorem sum_tri_segChange {Z : ℂ}
    (hclear : ∀ k < 19,
      SegClear (V (tri k).1) (V (tri k).2.1) Z
        ∧ SegClear (V (tri k).2.1) (V (tri k).2.2) Z
        ∧ SegClear (V (tri k).2.2) (V (tri k).1) Z) :
    (∑ k ∈ Finset.range 19,
        (segChange (V (tri k).1) (V (tri k).2.1) Z
          + segChange (V (tri k).2.1) (V (tri k).2.2) Z
          + segChange (V (tri k).2.2) (V (tri k).1) Z))
      = ∑ i ∈ Finset.range 21, segChange (V i) (V (i + 1)) Z := by
  have hp09 : segChange (V 0) (V 9) Z + segChange (V 9) (V 0) Z
      = 0 :=
    segChange_add_antisymm (hclear 8 (by norm_num)).1
  have hp010 : segChange (V 0) (V 10) Z
      + segChange (V 10) (V 0) Z = 0 :=
    segChange_add_antisymm (hclear 9 (by norm_num)).1
  have hp011 : segChange (V 0) (V 11) Z
      + segChange (V 11) (V 0) Z = 0 :=
    segChange_add_antisymm (hclear 10 (by norm_num)).1
  have hp012 : segChange (V 0) (V 12) Z
      + segChange (V 12) (V 0) Z = 0 :=
    segChange_add_antisymm (hclear 11 (by norm_num)).2.1
  have hp13 : segChange (V 1) (V 3) Z + segChange (V 3) (V 1) Z
      = 0 :=
    segChange_add_antisymm (hclear 1 (by norm_num)).1
  have hp14 : segChange (V 1) (V 4) Z + segChange (V 4) (V 1) Z
      = 0 :=
    segChange_add_antisymm (hclear 2 (by norm_num)).1
  have hp15 : segChange (V 1) (V 5) Z + segChange (V 5) (V 1) Z
      = 0 :=
    segChange_add_antisymm (hclear 5 (by norm_num)).1
  have hp18 : segChange (V 1) (V 8) Z + segChange (V 8) (V 1) Z
      = 0 :=
    segChange_add_antisymm (hclear 6 (by norm_num)).1
  have hp19 : segChange (V 1) (V 9) Z + segChange (V 9) (V 1) Z
      = 0 :=
    segChange_add_antisymm (hclear 7 (by norm_num)).2.1
  have hp57 : segChange (V 5) (V 7) Z + segChange (V 7) (V 5) Z
      = 0 :=
    segChange_add_antisymm (hclear 4 (by norm_num)).1
  have hp58 : segChange (V 5) (V 8) Z + segChange (V 8) (V 5) Z
      = 0 :=
    segChange_add_antisymm (hclear 5 (by norm_num)).2.1
  have hp1220 : segChange (V 12) (V 20) Z
      + segChange (V 20) (V 12) Z = 0 :=
    segChange_add_antisymm (hclear 11 (by norm_num)).2.2
  have hp1320 : segChange (V 13) (V 20) Z
      + segChange (V 20) (V 13) Z = 0 :=
    segChange_add_antisymm (hclear 12 (by norm_num)).2.2
  have hp1420 : segChange (V 14) (V 20) Z
      + segChange (V 20) (V 14) Z = 0 :=
    segChange_add_antisymm (hclear 13 (by norm_num)).2.2
  have hp1517 : segChange (V 15) (V 17) Z
      + segChange (V 17) (V 15) Z = 0 :=
    segChange_add_antisymm (hclear 16 (by norm_num)).1
  have hp1518 : segChange (V 15) (V 18) Z
      + segChange (V 18) (V 15) Z = 0 :=
    segChange_add_antisymm (hclear 17 (by norm_num)).1
  have hp1519 : segChange (V 15) (V 19) Z
      + segChange (V 19) (V 15) Z = 0 :=
    segChange_add_antisymm (hclear 18 (by norm_num)).1
  have hp1520 : segChange (V 15) (V 20) Z
      + segChange (V 20) (V 15) Z = 0 :=
    segChange_add_antisymm (hclear 14 (by norm_num)).2.2
  have hV : segChange (V 20) (V 21) Z
      = segChange (V 20) (V 0) Z := by
    rw [V_twentyone_eq_V_zero]
  have hexpL : (∑ k ∈ Finset.range 19,
        (segChange (V (tri k).1) (V (tri k).2.1) Z
          + segChange (V (tri k).2.1) (V (tri k).2.2) Z
          + segChange (V (tri k).2.2) (V (tri k).1) Z))
      = (segChange (V 1) (V 2) Z + segChange (V 2) (V 3) Z + segChange (V 3) (V 1) Z) + ((segChange (V 1) (V 3) Z + segChange (V 3) (V 4) Z + segChange (V 4) (V 1) Z) + ((segChange (V 1) (V 4) Z + segChange (V 4) (V 5) Z + segChange (V 5) (V 1) Z) + ((segChange (V 5) (V 6) Z + segChange (V 6) (V 7) Z + segChange (V 7) (V 5) Z) + ((segChange (V 5) (V 7) Z + segChange (V 7) (V 8) Z + segChange (V 8) (V 5) Z) + ((segChange (V 1) (V 5) Z + segChange (V 5) (V 8) Z + segChange (V 8) (V 1) Z) + ((segChange (V 1) (V 8) Z + segChange (V 8) (V 9) Z + segChange (V 9) (V 1) Z) + ((segChange (V 0) (V 1) Z + segChange (V 1) (V 9) Z + segChange (V 9) (V 0) Z) + ((segChange (V 0) (V 9) Z + segChange (V 9) (V 10) Z + segChange (V 10) (V 0) Z) + ((segChange (V 0) (V 10) Z + segChange (V 10) (V 11) Z + segChange (V 11) (V 0) Z) + ((segChange (V 0) (V 11) Z + segChange (V 11) (V 12) Z + segChange (V 12) (V 0) Z) + ((segChange (V 20) (V 0) Z + segChange (V 0) (V 12) Z + segChange (V 12) (V 20) Z) + ((segChange (V 20) (V 12) Z + segChange (V 12) (V 13) Z + segChange (V 13) (V 20) Z) + ((segChange (V 20) (V 13) Z + segChange (V 13) (V 14) Z + segChange (V 14) (V 20) Z) + ((segChange (V 20) (V 14) Z + segChange (V 14) (V 15) Z + segChange (V 15) (V 20) Z) + ((segChange (V 15) (V 16) Z + segChange (V 16) (V 17) Z + segChange (V 17) (V 15) Z) + ((segChange (V 15) (V 17) Z + segChange (V 17) (V 18) Z + segChange (V 18) (V 15) Z) + ((segChange (V 15) (V 18) Z + segChange (V 18) (V 19) Z + segChange (V 19) (V 15) Z) + ((segChange (V 15) (V 19) Z + segChange (V 19) (V 20) Z + segChange (V 20) (V 15) Z) + 0)))))))))))))))))) := rfl
  have hexpR : (∑ i ∈ Finset.range 21,
        segChange (V i) (V (i + 1)) Z)
      = segChange (V 0) (V 1) Z + (segChange (V 1) (V 2) Z + (segChange (V 2) (V 3) Z + (segChange (V 3) (V 4) Z + (segChange (V 4) (V 5) Z + (segChange (V 5) (V 6) Z + (segChange (V 6) (V 7) Z + (segChange (V 7) (V 8) Z + (segChange (V 8) (V 9) Z + (segChange (V 9) (V 10) Z + (segChange (V 10) (V 11) Z + (segChange (V 11) (V 12) Z + (segChange (V 12) (V 13) Z + (segChange (V 13) (V 14) Z + (segChange (V 14) (V 15) Z + (segChange (V 15) (V 16) Z + (segChange (V 16) (V 17) Z + (segChange (V 17) (V 18) Z + (segChange (V 18) (V 19) Z + (segChange (V 19) (V 20) Z + (segChange (V 20) (V 21) Z + 0)))))))))))))))))))) := rfl
  rw [hexpL, hexpR]
  linear_combination hp09 + hp010 + hp011 + hp012 + hp13 + hp14
    + hp15 + hp18 + hp19 + hp57 + hp58 + hp1220 + hp1320
    + hp1420 + hp1517 + hp1518 + hp1519 + hp1520 - hV


/-! ## Perturbing off the diagonals -/

/-- Perturbation direction; transverse to every diagonal. -/
def pertDir : ℂ := ⟨10, 1⟩

theorem pertDir_ne_zero : pertDir ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [pertDir] at hre

theorem pertDir_norm_pos : 0 < ‖pertDir‖ :=
  norm_pos_iff.mpr pertDir_ne_zero

/-- Certificate: every diagonal direction has nonzero
determinant against the perturbation direction. -/
def diagDetCheck : Bool :=
  diagPairs.all fun e =>
    zsign (detZ (psub (VZ e.2) (VZ e.1))
      (psub ((200, 0), (20, 0)) (VZ 0))) != 0

theorem diagDetCheck_true : diagDetCheck = true := by decide

theorem det2_diag_pertDir_ne {e : ℕ × ℕ} (he : e ∈ diagPairs) :
    det2 (V e.2 - V e.1) pertDir ≠ 0 := by
  have hcheck := List.all_eq_true.mp diagDetCheck_true e he
  simp only [diagDetCheck, bne_iff_ne, ne_eq] at hcheck
  have hdet := det2_point_sub (VZ e.2) ((200, 0), (20, 0)) e.1 0
  have hpoint : point ((200, 0), (20, 0)) = pertDir := by
    apply Complex.ext <;> simp [point, zeval, pertDir] <;> norm_num
  rw [← V_eq_point, hpoint, V_zero, sub_zero] at hdet
  rw [hdet]
  exact div_ne_zero (zsign_ne_zero hcheck) (by norm_num)

/-- Any point off the curve can be perturbed a little, without
changing the winding, to a point off every diagonal. -/
theorem exists_perturb_off_diagonals {Z : ℂ} (hZ : Z ∉ range γ) :
    ∃ Z' : ℂ, winding γ Z' = winding γ Z ∧ Z' ∉ range γ
      ∧ ∀ i j : ℕ, (i, j) ∈ diagPairs →
        SegClear (V i) (V j) Z' := by
  have hclosed : IsClosed (range γ) :=
    RhoAlphaConstruction.isClosed_range continuous_γ γ_periodic
      (fun u v h1 h2 => γ_inj h1 h2)
  have hopen : IsOpen (range γ)ᶜ := hclosed.isOpen_compl
  obtain ⟨δ, hδpos, hball⟩ :=
    Metric.isOpen_iff.mp hopen Z hZ
  -- Bad parameters along the perturbation ray, per diagonal.
  set bad : ℕ × ℕ → Set ℝ := fun e =>
    {t | ∃ s : I, (1 - (s : ℝ)) • V e.1 + (s : ℝ) • V e.2
      = Z + t • pertDir} with hbad
  have hbad_sub : ∀ e ∈ diagPairs, (bad e).Subsingleton := by
    intro e he t₁ ht₁ t₂ ht₂
    obtain ⟨s₁, hs₁⟩ := ht₁
    obtain ⟨s₂, hs₂⟩ := ht₂
    have hdiff : ((s₁ : ℝ) - s₂) • (V e.2 - V e.1)
        = (t₁ - t₂) • pertDir := by
      have h1 : (1 - (s₁ : ℝ)) • V e.1 + (s₁ : ℝ) • V e.2
          - ((1 - (s₂ : ℝ)) • V e.1 + (s₂ : ℝ) • V e.2)
          = ((s₁ : ℝ) - s₂) • (V e.2 - V e.1) := by module
      have h2 : (Z + t₁ • pertDir) - (Z + t₂ • pertDir)
          = (t₁ - t₂) • pertDir := by module
      rw [hs₁, hs₂, h2] at h1
      exact h1.symm
    have hdet := congrArg (det2 (V e.2 - V e.1)) hdiff
    rw [det2_smul_right, det2_self, mul_zero, det2_smul_right]
      at hdet
    have hne := det2_diag_pertDir_ne he
    have : t₁ - t₂ = 0 := by
      by_cases htd : t₁ - t₂ = 0
      · exact htd
      · exfalso
        apply hne
        have h := mul_eq_zero.mp hdet.symm
        rcases h with h | h
        · exact absurd h htd
        · exact h
    linarith
  set B : Set ℝ := ⋃ e ∈ diagPairs.toFinset, bad e with hB
  have hBfin : B.Finite := by
    apply Set.Finite.biUnion (Finset.finite_toSet _)
    intro e he
    exact (hbad_sub e (List.mem_toFinset.mp he)).finite
  obtain ⟨t, htIoo, htB⟩ :=
    (Set.Ioo_infinite (show (0:ℝ) < δ / (‖pertDir‖ + 1) from
      div_pos hδpos (by linarith [pertDir_norm_pos]))).exists_notMem_finset
      hBfin.toFinset
  have htB' : t ∉ B := by
    intro hmem
    exact htB (hBfin.mem_toFinset.mpr hmem)
  refine ⟨Z + t • pertDir, ?_, ?_, ?_⟩
  · -- Winding unchanged along the perturbation segment.
    have hseg_avoid : ∀ u ∈ Icc (0:ℝ) 1,
        (1 - u) • Z + u • (Z + t • pertDir) ∉ range γ := by
      intro u hu hmem
      have hpoint : (1 - u) • Z + u • (Z + t • pertDir)
          = Z + (u * t) • pertDir := by module
      have hdist : dist ((1 - u) • Z + u • (Z + t • pertDir)) Z
          < δ := by
        rw [hpoint, dist_eq_norm]
        have hnorm : ‖Z + (u * t) • pertDir - Z‖
            = |u * t| * ‖pertDir‖ := by
          have heq : Z + (u * t) • pertDir - Z
              = (u * t) • pertDir := by module
          rw [heq, norm_smul, Real.norm_eq_abs]
        rw [hnorm]
        have hut : |u * t| ≤ t := by
          rw [abs_mul, abs_of_nonneg hu.1, abs_of_pos htIoo.1]
          have h := mul_le_mul_of_nonneg_right hu.2 htIoo.1.le
          simpa using h
        have h1 : |u * t| * ‖pertDir‖ ≤ t * ‖pertDir‖ :=
          mul_le_mul_of_nonneg_right hut (norm_nonneg _)
        have h2 : t * ‖pertDir‖ < δ := by
          have htlt : t < δ / (‖pertDir‖ + 1) := htIoo.2
          have hpos : (0:ℝ) < ‖pertDir‖ + 1 := by
            linarith [pertDir_norm_pos]
          rw [lt_div_iff₀ hpos] at htlt
          have h3 : t * ‖pertDir‖ < t * (‖pertDir‖ + 1) := by
            have h := mul_lt_mul_of_pos_left
              (show ‖pertDir‖ < ‖pertDir‖ + 1 by linarith)
              htIoo.1
            simpa using h
          linarith
        linarith
      exact hball hdist hmem
    exact (SignIdentification.winding_eq_on_segment continuous_γ
      γ_periodic (fun u v h1 h2 => γ_inj h1 h2)
      hseg_avoid).symm
  · -- The perturbed point is off the curve.
    intro hmem
    have hdist : dist (Z + t • pertDir) Z < δ := by
      rw [dist_eq_norm]
      have heq : Z + t • pertDir - Z = t • pertDir := by module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos htIoo.1]
      have htlt : t < δ / (‖pertDir‖ + 1) := htIoo.2
      have hpos : (0:ℝ) < ‖pertDir‖ + 1 := by
        linarith [pertDir_norm_pos]
      rw [lt_div_iff₀ hpos] at htlt
      have h3 : t * ‖pertDir‖ < t * (‖pertDir‖ + 1) := by
        have h := mul_lt_mul_of_pos_left
          (show ‖pertDir‖ < ‖pertDir‖ + 1 by linarith) htIoo.1
        simpa using h
      linarith
    exact hball hdist hmem
  · -- And off every diagonal.
    intro i j hij s hs
    apply htB'
    apply Set.mem_biUnion (List.mem_toFinset.mpr hij)
    exact ⟨s, hs⟩

/-! ## Assembly: winding equals the indicator sum -/

/-- Off the curve and off every diagonal, the winding is the
sum of the 19 triangle indicators. -/
theorem winding_eq_indSum_of_clear {Z : ℂ} (hZ : Z ∉ range γ)
    (hdiag : ∀ i j : ℕ, (i, j) ∈ diagPairs →
      SegClear (V i) (V j) Z) :
    winding γ Z = indSum Z := by
  have hclear : ∀ k < 19,
      SegClear (V (tri k).1) (V (tri k).2.1) Z
        ∧ SegClear (V (tri k).2.1) (V (tri k).2.2) Z
        ∧ SegClear (V (tri k).2.2) (V (tri k).1) Z :=
    fun k hk => tri_edge_clear hZ hdiag hk
  have htri : ∀ k < 19,
      segChange (V (tri k).1) (V (tri k).2.1) Z
        + segChange (V (tri k).2.1) (V (tri k).2.2) Z
        + segChange (V (tri k).2.2) (V (tri k).1) Z
      = 2 * π * triInd (V (tri k).1) (V (tri k).2.1)
          (V (tri k).2.2) Z :=
    fun k hk => triangle_segChange_sum (tri_ccw hk)
      (hclear k hk).1 (hclear k hk).2.1 (hclear k hk).2.2
  rw [winding_eq_sum_segChange hZ, ← sum_tri_segChange hclear]
  rw [Finset.sum_congr rfl (fun k hk =>
    htri k (Finset.mem_range.mp hk))]
  unfold indSum
  rw [← Finset.mul_sum]
  field_simp

/-- **Winding dichotomy for the split-lobe curve,
unconditional**: off the curve, the winding is `0` or `1`. -/
theorem windingDichotomy_splitLobe : WindingDichotomy γ := by
  intro Z hZ
  obtain ⟨Z', hw, hZ', hdiag⟩ := exists_perturb_off_diagonals hZ
  rw [← hw, winding_eq_indSum_of_clear hZ' hdiag]
  exact indSum_eq_zero_or_one Z'

/-- The winding is the indicator sum at every point off the
curve (perturbation removes the diagonal condition). -/
theorem winding_eq_indSum {Z : ℂ} (hZ : Z ∉ range γ) :
    ∃ Z' : ℂ, winding γ Z = indSum Z' ∧ Z' ∉ range γ
      ∧ ∀ i j : ℕ, (i, j) ∈ diagPairs →
        SegClear (V i) (V j) Z' := by
  obtain ⟨Z', hw, hZ', hdiag⟩ := exists_perturb_off_diagonals hZ
  refine ⟨Z', ?_, hZ', hdiag⟩
  rw [← hw]
  exact winding_eq_indSum_of_clear hZ' hdiag

/-! ## The `{ρ > 0}` disk identification -/

theorem infDist_range_pos {Z : ℂ} (hZ : Z ∉ range γ) :
    0 < Metric.infDist Z (range γ) := by
  have hclosed : IsClosed (range γ) :=
    RhoAlphaConstruction.isClosed_range continuous_γ γ_periodic
      (fun u v h1 h2 => γ_inj h1 h2)
  have hne : (range γ).Nonempty := ⟨γ 0, ⟨0, rfl⟩⟩
  apply (Metric.infDist_pos_iff_notMem_closure hne).mp
  rwa [hclosed.closure_eq]

/-- Off the curve, `ρ > 0` exactly at winding `1`. -/
theorem windingRho_pos_iff {Z : ℂ} (hZ : Z ∉ range γ) :
    0 < windingRho γ Z ↔ winding γ Z = 1 := by
  unfold windingRho
  by_cases hw : winding γ Z = 1
  · rw [if_pos hw]
    constructor
    · intro _; exact hw
    · intro _
      simpa using infDist_range_pos hZ
  · rw [if_neg hw]
    constructor
    · intro hpos
      exfalso
      have h := infDist_range_pos hZ
      nlinarith
    · intro h1
      exact absurd h1 hw

/-- Off the curve, `ρ < 0` exactly at winding `0`. -/
theorem windingRho_neg_iff {Z : ℂ} (hZ : Z ∉ range γ) :
    windingRho γ Z < 0 ↔ winding γ Z = 0 := by
  have hdich := windingDichotomy_splitLobe Z hZ
  unfold windingRho
  rcases hdich with hw | hw
  · rw [if_neg (by rw [hw]; norm_num)]
    constructor
    · intro _; exact hw
    · intro _
      have h := infDist_range_pos hZ
      nlinarith
  · rw [if_pos hw]
    constructor
    · intro hneg
      exfalso
      have h := infDist_range_pos hZ
      simp at hneg
      linarith
    · intro h0
      rw [hw] at h0
      norm_num at h0

/-- Interior characterization: off the curve and off every
diagonal, winding `1` exactly when the point lies strictly
inside exactly one triangulation triangle. -/
theorem winding_eq_one_iff_exists_triInside {Z : ℂ}
    (hZ : Z ∉ range γ)
    (hdiag : ∀ i j : ℕ, (i, j) ∈ diagPairs →
      SegClear (V i) (V j) Z) :
    winding γ Z = 1
      ↔ ∃ k < 19, TriInside (V (tri k).1) (V (tri k).2.1)
          (V (tri k).2.2) Z := by
  rw [winding_eq_indSum_of_clear hZ hdiag]
  constructor
  · intro hsum
    by_contra hnone
    push_neg at hnone
    have : indSum Z = 0 := by
      unfold indSum
      apply Finset.sum_eq_zero
      intro k hk
      exact triInd_eq_zero_of_not_inside
        (hnone k (Finset.mem_range.mp hk))
    rw [this] at hsum
    norm_num at hsum
  · rintro ⟨k, hk, hinside⟩
    unfold indSum
    rw [Finset.sum_eq_single k]
    · exact triInd_eq_one_iff.mpr hinside
    · intro j hj hjk
      apply triInd_eq_zero_of_not_inside
      intro hjinside
      exact not_triInside_both hk (Finset.mem_range.mp hj)
        (Ne.symm hjk) ⟨hinside, hjinside⟩
    · intro hk'
      exact absurd (Finset.mem_range.mpr hk) hk'

/-- Exterior characterization: off the curve and off every
diagonal, winding `0` exactly when the point lies in no
triangulation triangle. -/
theorem winding_eq_zero_iff_forall_not_triInside {Z : ℂ}
    (hZ : Z ∉ range γ)
    (hdiag : ∀ i j : ℕ, (i, j) ∈ diagPairs →
      SegClear (V i) (V j) Z) :
    winding γ Z = 0
      ↔ ∀ k < 19, ¬ TriInside (V (tri k).1) (V (tri k).2.1)
          (V (tri k).2.2) Z := by
  have hdich := windingDichotomy_splitLobe Z hZ
  have hone := winding_eq_one_iff_exists_triInside hZ hdiag
  constructor
  · intro hw k hk hinside
    have : winding γ Z = 1 := hone.mpr ⟨k, hk, hinside⟩
    rw [hw] at this
    norm_num at this
  · intro hnone
    rcases hdich with hw | hw
    · exact hw
    · exfalso
      obtain ⟨k, hk, hinside⟩ := hone.mp hw
      exact hnone k hk hinside

end SquarePeg.TriangleWinding
