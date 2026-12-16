import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Integer degrees of the two mixed first-hit rectangles

All angles here are in degrees. The inputs are the angular consequences of the
side-cylinder comparisons, not existence of lifts or of any geometric hits.
The backward angles require no continuity in the radius.
-/

namespace SquarePeg.Exchange

/-- On the exceptional forward corner the two backward tests each have an
ordinary edge comparison and an alternative when the backward corner is zero.
In the latter case equal displacements give congruent directions. -/
def BackwardTests (z : ℝ) (d : ℤ) : Prop :=
  ∃ (a b : ℝ → ℝ) (r : ℝ), 0 < r ∧ ∀ R : ℝ, 0 < R → R ≤ r →
    |a R| < 90 ∧ |b R| < 90 ∧
    (|270 - z + a R - b R + 360 * (d : ℝ)| < 180 ∨
      ∃ n : ℤ, b R - a R = 45 + 360 * (n : ℝ)) ∧
    (|-b (R / Real.sqrt 2) - 180 + a R| < 180 ∨
      a R = b (R / Real.sqrt 2))

/-- The forward comparison for a mixed box. The first disjunct is the
strict half-turn bound. At a vanishing corner the lifted difference is
45 degrees modulo a turn and the two backward comparisons are available. -/
def MixedComparison (z : ℝ) (d : ℤ) : Prop :=
  |225 - z + 360 * (d : ℝ)| < 180 ∨
  ((∃ n : ℤ, z = 45 + 360 * (n : ℝ)) ∧ BackwardTests z d)

private theorem turn_zero (n : ℤ) (h : |360 * (n : ℝ)| < 360) : n = 0 := by
  rw [abs_lt] at h
  have lo : (-1 : ℝ) < (n : ℝ) := by linarith
  have hi : (n : ℝ) < 1 := by linarith
  have : (-1 : ℤ) < n := by exact_mod_cast lo
  have : n < 1 := by exact_mod_cast hi
  omega

/-- Four steps at successively smaller radii rule out a gain of a full
quarter of the available angular range at every step. -/
theorem backward_gain_impossible (b : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (bound : ∀ R, 0 < R → R ≤ r → |b R| < 90)
    (gain : ∀ R, 0 < R → R ≤ r → 45 + b (R / Real.sqrt 2) ≤ b R) : False := by
  have hs : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  have step (R : ℝ) (h : 0 < R ∧ R ≤ r) :
      0 < R / Real.sqrt 2 ∧ R / Real.sqrt 2 ≤ r :=
    ⟨div_pos h.1 (by linarith), (div_le_self h.1.le hs.le).trans h.2⟩
  have h₁ := step r ⟨hr, le_rfl⟩
  have h₂ := step _ h₁
  have h₃ := step _ h₂
  have h₄ := step _ h₃
  linarith only [(abs_lt.mp (bound r hr le_rfl)).2, (abs_lt.mp (bound _ h₄.1 h₄.2)).1,
    gain r hr le_rfl, gain _ h₁.1 h₁.2, gain _ h₂.1 h₂.2, gain _ h₃.1 h₃.2]

/-- Even a vanishing forward corner determines the same integer degree. -/
theorem backward_index {z : ℝ} {k d : ℤ}
    (hz : z = 45 + 360 * (k : ℝ)) (test : BackwardTests z d) : d = k - 1 := by
  obtain ⟨a, b, r, hr, h⟩ := test
  by_contra hne
  apply backward_gain_impossible b r hr (fun R hR hrR => (h R hR hrR).2.1)
  intro R hR hrR
  obtain ⟨ha, hb, hD, hJ⟩ := h R hR hrR
  have hba : b (R / Real.sqrt 2) ≤ a R := by
    rcases hJ with hJ | hJ
    · linarith [(abs_lt.mp hJ).1]
    · exact hJ.ge
  suffices 45 + a R ≤ b R by linarith
  rw [abs_lt] at ha hb
  rcases hD with hD | ⟨n, hn⟩
  · rw [abs_lt] at hD
    by_cases hdk : k ≤ d
    · have hdk' : (k : ℝ) ≤ d := by exact_mod_cast hdk
      linarith
    · have hdk' : (d : ℝ) ≤ (k : ℝ) - 2 := by
        exact_mod_cast (show d ≤ k - 2 by omega)
      linarith
  · have hn0 := turn_zero n (abs_lt.mpr (by constructor <;> linarith))
    rw [hn0, Int.cast_zero] at hn
    linarith

/-- The cap fixes a representative to within 45 degrees of a full turn.
The integer degree is one below that turn index. -/
theorem mixed_index {z : ℝ} {k d : ℤ}
    (cap : |z - 360 * (k : ℝ)| ≤ 45) (test : MixedComparison z d) :
    d = k - 1 := by
  rw [abs_le] at cap
  rcases test with edge | ⟨⟨n, hn⟩, back⟩
  · rw [abs_lt] at edge
    have h := turn_zero (d - k + 1) (by
      rw [abs_lt, Int.cast_add, Int.cast_sub, Int.cast_one]
      constructor <;> linarith)
    omega
  · have h := turn_zero (n - k) (by
      rw [abs_lt, Int.cast_sub]
      constructor <;> linarith)
    have : n = k := by omega
    subst n
    exact backward_index hn back

/-- Swapping arms and conjugating preserves the degree convention. The
two resulting degrees sum to minus one, so they cannot be equal. -/
theorem mixed_indices_differ {z w : ℝ} {k l d e : ℤ}
    (low : 90 < z + w) (high : z + w < 630)
    (cap : |z - 360 * (k : ℝ)| ≤ 45) (cap' : |w - 360 * (l : ℝ)| ≤ 45)
    (test : MixedComparison z d) (test' : MixedComparison w e) :
    d + e = -1 ∧ d ≠ e := by
  have hd := mixed_index cap test
  have he := mixed_index cap' test'
  rw [abs_le] at cap cap'
  have h := turn_zero (k + l - 1) (by
    rw [abs_lt, Int.cast_sub, Int.cast_add, Int.cast_one]
    constructor <;> linarith)
  omega

end SquarePeg.Exchange
