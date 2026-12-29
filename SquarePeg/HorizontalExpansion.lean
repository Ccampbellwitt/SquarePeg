import SquarePeg.MidpointMargin

/-! Algebra of the four actual contacts in the horizontal deformation.
A translation and possibly a half-turn put the base at 0 and L. -/

noncomputable section
namespace SquarePeg.HorizontalExpansion
open ChartBundle InvariantFour BalancedContinuum BalancedCoverage MovingDefect
  MidpointMargin Exchange

def P (L a b : ℝ) : ℂ := ⟨-a,L+b⟩
def Q (L a b : ℝ) : ℂ := ⟨L+b,L+a⟩

theorem diagonals (L a b : ℝ) :
    P L a b - (L : ℂ) = Complex.I * (Q L a b - 0) := by
  apply Complex.ext <;> simp [P,Q]
  ring

theorem mismatch (L a b : ℝ) :
    P L a b + (L : ℂ) - Q L a b - 0 = (⟨-(a+b),b-a⟩ : ℂ) := by
  apply Complex.ext <;> simp [P,Q]
  ring

private theorem horiz {x : ℂ} {t : ℝ} (h : t ≤ x.re) : t ≤ ‖x‖ :=
  h.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

private theorem vert {x : ℂ} {t : ℝ} (h : t ≤ x.im) : t ≤ ‖x‖ :=
  h.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))

theorem separated {L a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Separated ((0,(L:ℂ)),Q L a b,P L a b) (2*L) := by
  unfold Separated firstDiag secondDiag
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  · apply horiz; simp
  · apply vert; simp [Q,ha]
  · apply horiz; simp [Q,P]; linarith
  · apply vert; simp [P,hb]
  · apply horiz; simp [Q,hb]
  · apply vert; simp [P,hb]

theorem coincide {L a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    P L a b + (L:ℂ) = Q L a b + 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro e
    have h := congrArg Complex.re e
    simp [P,Q] at h
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    apply Complex.ext <;> simp [P,Q]

end SquarePeg.HorizontalExpansion
