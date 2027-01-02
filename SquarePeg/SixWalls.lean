import SquarePeg.SixDeform

/-!
# Comparing the length orders at perpendicular pairs

The three walls record which two chords are perpendicular.
Both closed length orders are strict there by square exclusion.
-/
noncomputable section
namespace SquarePeg.Six
open Set

variable {X : Type*} [MetricSpace X]

def Cut.region (T : Cut X) := {x : X | Balanced (T.u x) (T.v x)}

def Cut.up (T : Cut X) := {x : X |
  (T.u x = -1 ∧ T.a x ≤ 1) ∨ (T.v x = -1 ∧ 1 ≤ T.b x) ∨
  (T.u x = -T.v x ∧ T.a x ≤ T.b x)}

def Cut.down (T : Cut X) := {x : X |
  (T.u x = -1 ∧ 1 ≤ T.a x) ∨ (T.v x = -1 ∧ T.b x ≤ 1) ∨
  (T.u x = -T.v x ∧ T.b x ≤ T.a x)}

theorem Cut.closed_region (T : Cut X) : IsClosed T.region := by
  have e : T.region = ⋂ v : ℂ, {x : X | 0 < v.re ∧
      0 < (v*T.u x).re ∧ 0 < (v*T.v x).re}ᶜ := by
    ext x
    simp [region,Balanced]
  rw [e]
  refine isClosed_iInter fun v => IsOpen.isClosed_compl ?_
  exact (isOpen_lt (continuous_const (y := (0:ℝ))) (continuous_const (y := v.re))).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp ((continuous_const (y := v)).mul T.cu))).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp ((continuous_const (y := v)).mul T.cv))))

theorem Cut.closed_up (T : Cut X) : IsClosed T.up :=
  ((isClosed_eq T.cu continuous_const).inter (isClosed_le T.ca continuous_const)).union
    (((isClosed_eq T.cv continuous_const).inter (isClosed_le continuous_const T.cb)).union
      ((isClosed_eq T.cu T.cv.neg).inter (isClosed_le T.ca T.cb)))

theorem Cut.closed_down (T : Cut X) : IsClosed T.down :=
  ((isClosed_eq T.cu continuous_const).inter (isClosed_le continuous_const T.ca)).union
    (((isClosed_eq T.cv continuous_const).inter (isClosed_le T.cb continuous_const)).union
      ((isClosed_eq T.cu T.cv.neg).inter (isClosed_le T.cb T.ca)))

theorem Cut.orthogonal (T : Cut X) {x : X} (e : T.u x = -1 ∨ T.v x = -1 ∨ T.u x = -T.v x) :
    x ∈ T.region := by
  intro w hw l r
  rcases e with a|a|a
  · rw [a,mul_neg_one,Complex.neg_re] at l
    linarith
  · rw [a,mul_neg_one,Complex.neg_re] at r
    linarith
  rw [a,mul_neg,Complex.neg_re] at l
  linarith

/-- Gaps vanish at the two positive mergers and only there. -/
def tilt (u : ℂ) (a : ℝ) := ‖u-1‖ + |a-1|

theorem tilt_nonneg (u : ℂ) (a : ℝ) : 0 ≤ tilt u a :=
  add_nonneg (norm_nonneg _) (abs_nonneg _)

theorem tilt_pos {u : ℂ} {a : ℝ} (h : ¬ (u = 1 ∧ a = 1)) : 0 < tilt u a := by
  by_cases p : u = 1
  · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (abs_pos.mpr
      (sub_ne_zero.mpr fun k => h ⟨p,k⟩))
  exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr p)) (abs_nonneg _)

end SquarePeg.Six
