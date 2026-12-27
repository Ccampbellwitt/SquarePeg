import SquarePeg.TurnLabels

/-! # Selecting the zero pair of opposite-edge offsets

The expression (m²−n²)(1+|mn|)+mn is an alternating integer under
the quarter turn (m,n) ↦ (n,−m). It vanishes exactly at (0,0).
The factor in parentheses makes cancellation with the last term
impossible when m² and n² differ.
-/

noncomputable section
namespace SquarePeg.TurnFilter
open Set Real ChartBundle InvariantFour TurnLabels

variable {γ : ℝ → ℂ} {q : Four}

def code (p : ℝ × ℝ) : ℝ :=
  (p.1^2-p.2^2)*(1+|p.1*p.2|)+p.1*p.2

theorem code_neg (m n : ℝ) : code (n,-m) = -code (m,n) := by
  simp only [code, mul_neg, abs_neg, neg_sq, mul_comm n m]
  ring

private theorem int_gap (m : ℤ) (hm : (m:ℝ) ≠ 0) : 1 ≤ |(m:ℝ)| := by
  have ne : m ≠ 0 := by exact_mod_cast hm
  have h : 1 ≤ |m| := by
    have := abs_pos.mpr ne
    omega
  exact_mod_cast h

theorem code_zero (m n : ℤ) :
    code ((m:ℝ),(n:ℝ)) = 0 ↔ ((m:ℝ),(n:ℝ)) = (0,0) := by
  refine ⟨?_,fun e => by rw [e]; simp [code]⟩
  intro e
  change ((m:ℝ)^2-(n:ℝ)^2)*(1+|(m:ℝ)*n|)+(m:ℝ)*n = 0 at e
  have h : (m:ℝ)^2-(n:ℝ)^2 = 0 := by
    by_contra ne
    have gap : 1 ≤ |(m:ℝ)^2-(n:ℝ)^2| := by
      have hi := int_gap (m^2-n^2) (by simpa using ne)
      push_cast at hi
      exact hi
    have equal := congrArg abs (eq_neg_of_add_eq_zero_left e)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1+|(m:ℝ)*n|),abs_neg] at equal
    linarith only [equal,mul_le_mul_of_nonneg_right gap
      (show 0 ≤ 1+|(m:ℝ)*n| by positivity)]
  rw [h, zero_mul, zero_add] at e
  rcases mul_eq_zero.mp e with em|en
  · rw [em] at h ⊢
    have hn : (n:ℝ) = 0 := by nlinarith
    rw [hn]
  · rw [en] at h ⊢
    have hm : (m:ℝ) = 0 := by nlinarith
    rw [hm]

def index (D : ChartData γ) (q : Four) := code (labels D q)

theorem continuous_index (D : ChartData γ) :
    ContinuousOn (index D) {q | Ordered γ q} := by
  have c : Continuous code := by unfold code; fun_prop
  exact c.comp_continuousOn (continuous_labels D)

theorem index_rot (D : ChartData γ) (h : Ordered γ q) :
    index D (rot q) = -index D q := by
  rw [index,labels_rot D h,code_neg,index]

theorem index_zero (D : ChartData γ) (h : Ordered γ q) (hm : Midpoint q) :
    index D q = 0 ↔ labels D q = (0,0) := by
  obtain ⟨m,n,e⟩ := labels_integer D h hm
  rw [index,e,code_zero]

theorem index_gap (D : ChartData γ) (h : Ordered γ q) (hm : Midpoint q)
    (ne : index D q ≠ 0) : 1 ≤ |index D q| := by
  obtain ⟨m,n,e⟩ := labels_integer D h hm
  have eq : index D q = (((m^2-n^2)*(1+|m*n|)+m*n : ℤ):ℝ) := by
    rw [index,e]
    simp only [code]
    push_cast
    rfl
  rw [eq] at ne ⊢
  exact int_gap _ ne

end SquarePeg.TurnFilter
end
