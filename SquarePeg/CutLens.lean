import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clearance along a cut and the two adjacent corners

The only separation input is the empty lens inside the closed unit disk.
The bounds are relative to distance from the cut endpoint and allow
collapse at that endpoint.
-/

noncomputable section
namespace SquarePeg.CutLens
open scoped ComplexConjugate

variable {G : Set ℂ} {A B Z W : ℂ}

/-- The common part of two open disks of radius AB misses the curve
after clipping to the closed unit disk. -/
def EmptyLens (G : Set ℂ) (A B : ℂ) : Prop :=
  ∀ W ∈ G, ‖W‖ ≤ 1 → ‖W - A‖ < ‖B - A‖ → ‖W - B‖ < ‖B - A‖ → False

/-- The squared radial deficit on the cut bounds the product of the
two distances to its endpoints. -/
theorem chord_bounds (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hz : Z ∈ segment ℝ A B) :
    ‖Z - B‖ = ‖B - A‖ - ‖Z - A‖ ∧
    ‖Z - A‖ * (‖B - A‖ - ‖Z - A‖) ≤ 1 - ‖Z‖ ^ 2 := by
  rw [segment_eq_image'] at hz
  obtain ⟨s, ⟨hs, hs'⟩, rfl⟩ := hz
  have hza : ‖A + s • (B - A) - A‖ = s * ‖B - A‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  rw [hza]
  constructor
  · have hzb : A + s • (B - A) - B = (s - 1) • (B - A) := by
      rw [sub_smul, one_smul]
      abel
    rw [hzb, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs')]
    ring
  · have he : ‖A + s • (B - A)‖ ^ 2 + s * (1 - s) * ‖B - A‖ ^ 2 =
        (1 - s) * ‖A‖ ^ 2 + s * ‖B‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.sub_re, Complex.sub_im]
      ring
    have ha' : ‖A‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) ha 2
    have hb' : ‖B‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hb 2
    linarith only [he, mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hs'),
      mul_le_mul_of_nonneg_left hb' hs]

/-- A curve point closer than the nearer endpoint must escape the disk. -/
theorem escape (h : EmptyLens G A B) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hz : Z ∈ segment ℝ A B) (ht : ‖Z - A‖ ≤ ‖B - A‖ / 2)
    (hw : W ∈ G) (hd : ‖W - Z‖ < ‖Z - A‖) : 1 < ‖W‖ := by
  apply lt_of_not_ge
  intro hw'
  apply h W hw hw'
  · have h₁ := norm_add_le (W - Z) (Z - A)
    rw [sub_add_sub_cancel] at h₁
    linarith
  · have h₂ := norm_add_le (W - Z) (Z - B)
    rw [sub_add_sub_cancel, (chord_bounds ha hb hz).1] at h₂
    linarith

/-- Relative clearance from every curve point, including at the disk rim. -/
theorem clearance (h : EmptyLens G A B) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hz : Z ∈ segment ℝ A B) (ht : ‖Z - A‖ ≤ ‖B - A‖ / 2) (hw : W ∈ G) :
    ‖B - A‖ * ‖Z - A‖ / 4 ≤ ‖W - Z‖ := by
  rcases lt_or_ge ‖W - Z‖ ‖Z - A‖ with hd | hd
  · have hw' := escape h ha hb hz ht hw hd
    have he := norm_add_le (W - Z) Z
    rw [sub_add_cancel] at he
    linarith only [he, hw', (chord_bounds ha hb hz).2,
      sq_nonneg (1 - ‖Z‖), mul_le_mul_of_nonneg_right ht (norm_nonneg (Z - A))]
  · have hδ : ‖B - A‖ ≤ 2 := by linarith [norm_sub_le B A]
    linarith only [hd, norm_nonneg (Z - A),
      mul_le_mul_of_nonneg_right hδ (norm_nonneg (Z - A))]

/-- Sum both squared distances before taking the Cauchy bound. -/
private theorem corner_sum (X : ℂ) {u v : ℂ} (heq : ‖v‖ = ‖u‖)
    (hdiag : ‖u + v‖ = Real.sqrt 2 * ‖u‖) :
    ‖X + u‖ ^ 2 + ‖X + v‖ ^ 2 ≤
      2 * (‖X‖ ^ 2 + ‖u‖ ^ 2 + ‖X‖ * (Real.sqrt 2 * ‖u‖)) := by
  have hdot := Complex.re_le_norm (X * conj (u + v))
  rw [norm_mul, Complex.norm_conj, hdiag, map_add, mul_add, Complex.add_re] at hdot
  rw [Complex.sq_norm, Complex.sq_norm (X + v), Complex.normSq_add, Complex.normSq_add,
    Complex.normSq_eq_norm_sq X, Complex.normSq_eq_norm_sq u, Complex.normSq_eq_norm_sq v, heq]
  linarith only [hdot]

/-- When both adjacent vertices escape, their joint radial projection
gives the coefficient √2. The diagonal length encodes orthogonality. -/
theorem adjacent_bound (h : EmptyLens G A B) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hz : Z ∈ segment ℝ A B) (ht : ‖Z - A‖ ≤ ‖B - A‖ / 2)
    {u v : ℂ} (hu : Z + u ∈ G) (hv : Z + v ∈ G)
    (heq : ‖v‖ = ‖u‖) (hdiag : ‖u + v‖ = Real.sqrt 2 * ‖u‖)
    (hnear : ‖u‖ < ‖Z - A‖) :
    ‖Z - A‖ * (‖B - A‖ - ‖Z - A‖) < ‖u‖ ^ 2 + Real.sqrt 2 * ‖u‖ := by
  have h₁ := escape h ha hb hz ht hu (by rw [add_sub_cancel_left]; exact hnear)
  have h₂ := escape h ha hb hz ht hv (by rw [add_sub_cancel_left, heq]; exact hnear)
  have h₃ : 1 < ‖Z + u‖ ^ 2 := by linarith only [h₁, sq_nonneg (1 - ‖Z + u‖)]
  have h₄ : 1 < ‖Z + v‖ ^ 2 := by linarith only [h₂, sq_nonneg (1 - ‖Z + v‖)]
  have hdef := (chord_bounds ha hb hz).2
  have hunit : ‖Z‖ ≤ 1 := by
    have hp : 0 ≤ ‖B - A‖ - ‖Z - A‖ := by linarith [norm_nonneg (Z - A)]
    linarith only [hdef, mul_nonneg (norm_nonneg (Z - A)) hp, sq_nonneg (1 - ‖Z‖)]
  have hmul := mul_le_of_le_one_left (norm_nonneg (u + v)) hunit
  rw [hdiag] at hmul
  linarith only [hmul, corner_sum Z heq hdiag, h₃, h₄, hdef]

/-- Including the case when the leg is at least the nearer distance. -/
theorem adjacent_bound_of_short_cut (h : EmptyLens G A B) (ha : ‖A‖ ≤ 1)
    (hb : ‖B‖ ≤ 1) (hδ : ‖B - A‖ ≤ 1)
    (hz : Z ∈ segment ℝ A B) (ht : ‖Z - A‖ ≤ ‖B - A‖ / 2)
    {u v : ℂ} (hu : Z + u ∈ G) (hv : Z + v ∈ G)
    (heq : ‖v‖ = ‖u‖) (hdiag : ‖u + v‖ = Real.sqrt 2 * ‖u‖) :
    ‖Z - A‖ * (‖B - A‖ - ‖Z - A‖) ≤ ‖u‖ ^ 2 + Real.sqrt 2 * ‖u‖ := by
  rcases lt_or_ge ‖u‖ ‖Z - A‖ with hs | hs
  · exact (adjacent_bound h ha hb hz ht hu hv heq hdiag hs).le
  · have hroot : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
    have ht' := norm_nonneg (Z - A)
    linarith only [hs, mul_le_mul_of_nonneg_right hroot (norm_nonneg u),
      mul_le_mul_of_nonneg_right hδ ht', sq_nonneg ‖Z - A‖, sq_nonneg ‖u‖]

/-- For an interior endpoint A, eventually both adjacent vertices lie
in the unit disk and strictly within distance AB of A. Avoidance of the
open disk around B then bounds the inward advance along the chord. -/
theorem interior_bound (h : EmptyLens G A B) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hz : Z ∈ segment ℝ A B) {u v : ℂ} (hu : Z + u ∈ G) (hv : Z + v ∈ G)
    (heq : ‖v‖ = ‖u‖) (hdiag : ‖u + v‖ = Real.sqrt 2 * ‖u‖)
    (hin : ‖Z‖ + ‖u‖ ≤ 1) (hclose : ‖Z - A‖ + ‖u‖ < ‖B - A‖) :
    2 * ‖B - A‖ * ‖Z - A‖ ≤ ‖Z - A‖ ^ 2 + ‖u‖ ^ 2 +
      (‖B - A‖ - ‖Z - A‖) * (Real.sqrt 2 * ‖u‖) := by
  have hout (w : ℂ) (hw : Z + w ∈ G) (he : ‖w‖ = ‖u‖) :
      ‖B - A‖ ^ 2 ≤ ‖Z - B + w‖ ^ 2 := by
    have hd : ‖Z + w‖ ≤ 1 := (norm_add_le Z w).trans (by rw [he]; exact hin)
    have hd' : ‖Z + w - A‖ < ‖B - A‖ := by
      rw [show Z + w - A = Z - A + w by abel]
      exact (norm_add_le _ _).trans_lt (by rw [he]; exact hclose)
    have hh : ‖B - A‖ ≤ ‖Z + w - B‖ := le_of_not_gt (h _ hw hd hd')
    rw [show Z - B + w = Z + w - B by abel]
    exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hsum := corner_sum (Z - B) heq hdiag
  rw [(chord_bounds ha hb hz).1] at hsum
  linarith only [hsum, hout u hu rfl, hout v hv heq]

end SquarePeg.CutLens
