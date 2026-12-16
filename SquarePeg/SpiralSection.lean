import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The unit-span section of two logarithmic spiral arms.
Only the reduction to a middle-vertex test is proved here. The numerical
parameters and interval root counts are treated separately. -/

namespace SquarePeg.SpiralSection
open Complex
open scoped ComplexConjugate
noncomputable section

def phase (t : ℝ) : ℂ := Complex.exp (t * I)

def arm (k δ s : ℝ) : ℂ :=
  (|s| : ℝ) * phase ((if s < 0 then δ else 0) - k * Real.log |s|)

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  rw [phase, ofReal_add, add_mul, exp_add]
  rfl

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  unfold phase
  rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg, mul_neg, neg_mul]

theorem positive_dilation (k δ s : ℝ) {r : ℝ} (hr : 0 < r) :
    arm k δ (r*s) = (r * phase (-k * Real.log r)) * arm k δ s := by
  by_cases hs : s = 0
  · simp [hs, arm]
  unfold arm
  rw [abs_mul, abs_of_pos hr, Real.log_mul hr.ne' (abs_ne_zero.mpr hs), ofReal_mul]
  have neg : r*s < 0 ↔ s < 0 := by simpa using (mul_lt_mul_left hr (b := s) (c := 0))
  simp only [neg]
  rw [show (if s < 0 then δ else 0) - k * (Real.log r + Real.log |s|) =
    -k * Real.log r + ((if s < 0 then δ else 0) - k * Real.log |s|) by ring,
    phase_add]
  ring

theorem reflection (k δ s : ℝ) :
    arm (-k) δ (-s) = phase δ * conj (arm k δ s) := by
  rcases lt_trichotomy s 0 with hs|hs|hs
  · unfold arm
    rw [abs_neg, if_neg (not_lt.mpr (neg_nonneg.mpr hs.le)), if_pos hs, map_mul,
      conj_ofReal, ← phase_neg, mul_left_comm, ← phase_add]
    congr 2
    ring
  · simp [hs, arm]
  · unfold arm
    rw [abs_neg, if_pos (neg_neg_of_pos hs), if_neg (not_lt.mpr hs.le), map_mul,
      conj_ofReal, ← phase_neg, mul_left_comm, ← phase_add]
    congr 2
    ring

/-- The ordered middle-vertex calculation, on one section only. -/
def MiddleFree (k δ : ℝ) : Prop :=
  ∀ a b c q : ℝ, (a < b ∧ b < c ∨ c < b ∧ b < a) → |c - a| = 1 →
    arm k δ b = (1 + I) * arm k δ a - I * arm k δ c →
    arm k δ q ≠ arm k δ b + arm k δ c - arm k δ a

theorem all_spans {k δ : ℝ} (hk : MiddleFree k δ) {a b c q : ℝ}
    (h : a < b ∧ b < c ∨ c < b ∧ b < a)
    (he : arm k δ b = (1 + I) * arm k δ a - I * arm k δ c)
    (hq : arm k δ q = arm k δ b + arm k δ c - arm k δ a) : False := by
  have hca : c ≠ a := h.elim (fun t => (t.1.trans t.2).ne') (fun t => (t.1.trans t.2).ne)
  let r := |c - a|⁻¹
  have hr : 0 < r := inv_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hca))
  apply hk (r*a) (r*b) (r*c) (r*q)
  · simpa only [mul_lt_mul_left hr] using h
  · rw [← mul_sub, abs_mul, abs_of_pos hr, inv_mul_cancel₀ (abs_ne_zero.mpr (sub_ne_zero.mpr hca))]
  · simp only [positive_dilation _ _ _ hr, he]
    ring
  · simp only [positive_dilation _ _ _ hr, hq]
    ring

/-- Geometric order is A,B,Q,C. No parameter order is imposed. -/
def CCW (A B Q C : ℂ) : Prop :=
  A ≠ B ∧ B = (1 + I) * A - I * C ∧ Q = B + C - A

theorem CCW.rotate {A B Q C : ℂ} (p : CCW A B Q C) : CCW B Q C A := by
  obtain ⟨hne, he, hq⟩ := p
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hca : C = A := by
      rw [hq] at h
      exact sub_eq_zero.mp (by linear_combination -h)
    apply hne
    rw [he, hca]
    ring
  · rw [hq, he]
    apply Complex.ext <;> simp <;> ring
  · rw [hq]
    ring

theorem CCW.acute_ne {A B Q C : ℂ} (p : CCW A B Q C) : B ≠ C := by
  intro h
  have hv : (1 + I) * (A - B) = 0 := by
    have he := p.2.1
    rw [← h] at he
    linear_combination -he
  exact p.1 (sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
    (fun k => by simpa using congrArg Complex.re k)))

private theorem first {k δ : ℝ} (hk : MiddleFree k δ) (hn : MiddleFree (-k) δ)
    {a b q c : ℝ} (hab : a ≤ b) (hac : a ≤ c)
    (p : CCW (arm k δ a) (arm k δ b) (arm k δ q) (arm k δ c)) : False := by
  have ab := hab.lt_of_ne (fun e => p.1 (congrArg (arm k δ) e))
  have ac := hac.lt_of_ne (fun e => p.rotate.rotate.rotate.1 (congrArg (arm k δ) e.symm))
  rcases lt_or_gt_of_ne (show b ≠ c from fun e => p.acute_ne (congrArg (arm k δ) e)) with h|h
  · exact all_spans hk (.inl ⟨ab,h⟩) p.2.1 p.2.2
  · have he : arm k δ c = (1 - I) * arm k δ a + I * arm k δ b := by
      rw [p.2.1]
      apply Complex.ext <;> simp <;> ring
    apply all_spans hn (q := -q) (.inr ⟨neg_lt_neg h, neg_lt_neg ac⟩)
    · simp only [reflection, he, map_add, map_mul, map_sub, map_one, conj_I]
      ring
    · simp only [reflection, p.2.2, map_add, map_sub]
      ring

/-- A square anywhere on the two unbounded arms, even with a vertex at
the origin, would be detected by one of the two unit-span calculations. -/
theorem no_square {k δ : ℝ} (hk : MiddleFree k δ) (hn : MiddleFree (-k) δ)
    (a b q c : ℝ) :
    ¬ CCW (arm k δ a) (arm k δ b) (arm k δ q) (arm k δ c) := by
  intro p
  rcases le_total a q with e|e <;> rcases le_total b c with f|f
  · rcases le_total a b with h|h
    · exact first hk hn h (h.trans f) p
    · exact first hk hn (h.trans e) h p.rotate
  · rcases le_total a c with h|h
    · exact first hk hn (h.trans f) h p
    · exact first hk hn h (h.trans e) p.rotate.rotate.rotate
  · rcases le_total q b with h|h
    · exact first hk hn (h.trans f) h p.rotate.rotate
    · exact first hk hn h (h.trans e) p.rotate
  · rcases le_total q c with h|h
    · exact first hk hn h (h.trans f) p.rotate.rotate
    · exact first hk hn (h.trans e) h p.rotate.rotate.rotate

end
end SquarePeg.SpiralSection
