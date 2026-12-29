import SquarePeg.AcuteReturns

/-! A right isosceles triangle whose acute middle mark is approximately
between the origin and one of the other marks. No supporting line is used. -/
noncomputable section
namespace SquarePeg.RayTriangle
open scoped ComplexConjugate

def area (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re
def proj (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

/-- Approximate radial order of B and an outer mark. -/
def Before (B A : ℂ) (ε : ℝ) : Prop :=
  |area B A| ≤ 10*ε ∧ -(10*ε) ≤ proj B (A-B)

/-- Only error relative to the squared side matters. Both choices
of the arm containing the middle contact give the same three signs. -/
theorem ordered_signs {A B C Q : ℂ} {ε : ℝ}
    (pos : 0 < ε) (large : 256 * ε ≤ ‖B-A‖^2)
    (turn : C = A + Complex.I * (B-A)) (close : Q = B + C - A)
    (ord : Before B A ε ∨ Before B C ε) :
    200*ε < area C A ∧ area C Q < -(200*ε) ∧ area A Q < -(200*ε) := by
  subst Q C
  rcases ord with ⟨aa,pa⟩|⟨aa,pa⟩ <;>
    rw [abs_le] at aa <;>
    simp only [area, proj, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im] at * <;>
    obtain ⟨lo,hi⟩ := aa <;> refine ⟨?_,?_,?_⟩ <;> linarith

private theorem area_abs (A B : ℂ) : |area A B| ≤ ‖A‖*‖B‖ := by
  simpa [area,Complex.mul_im,norm_mul,sub_eq_add_neg,add_comm] using
    Complex.abs_im_le_norm (conj A * B)

private theorem proj_abs (A B : ℂ) : |proj A B| ≤ ‖A‖*‖B‖ := by
  simpa [proj,Complex.mul_re,norm_mul] using Complex.abs_re_le_norm (conj A * B)

/-- The metric assumptions suffice even when the arm backtracks
within the approximation tolerance. -/
theorem before_of_close {A B : ℂ} {ε t : ℝ} (pos : 0 < ε)
    (small : ε ≤ 1/4) (bound : ‖A‖ ≤ 2)
    (ht : 0 ≤ t) (le : t ≤ 1) (near : ‖B-(t:ℂ)*A‖ ≤ 2*ε) :
    Before B A ε := by
  let E := B - (t:ℂ)*A
  have e : ‖E‖ ≤ 2*ε := near
  have pa : |proj E A| ≤ 4*ε := (proj_abs E A).trans
    ((mul_le_mul e bound (norm_nonneg _) (by positivity)).trans (by linarith))
  have ea : |area E A| ≤ 4*ε := (area_abs E A).trans
    ((mul_le_mul e bound (norm_nonneg _) (by positivity)).trans (by linarith))
  have ea' : area E A = area B A := by simp [E,area]; ring
  have eq : proj B (A-B) = t*(1-t)*‖A‖^2 + (1-2*t)*proj E A - ‖E‖^2 := by
    simp [E,proj,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
  have bound₂ : |(1-2*t)*proj E A| ≤ 4*ε := by
    rw [abs_mul]
    exact (mul_le_mul (show |1-2*t| ≤ 1 by rw [abs_le]; constructor <;> linarith)
      pa (abs_nonneg _) one_pos.le).trans_eq (one_mul _)
  have esq : ‖E‖^2 ≤ ε := by nlinarith [norm_nonneg E]
  rw [ea'] at ea
  refine ⟨by linarith,?_⟩
  linarith [(abs_le.mp bound₂).1, mul_nonneg (mul_nonneg ht (sub_nonneg.mpr le))
    (sq_nonneg ‖A‖)]

/-- One acute shortcut in an ordered subarc. Adjacent links can be
summed without loss because their parameter interiors are disjoint. -/
theorem shortcut_length {A B C : ℂ}
    (turn : C = A + Complex.I * (B-A)) :
    ‖C-A‖ = ‖B-A‖ ∧ ‖B-A‖ + ‖C-B‖ = (1+Real.sqrt 2) * ‖C-A‖ := by
  have leg : ‖C-A‖ = ‖B-A‖ := by rw [turn,add_sub_cancel_left,norm_mul,Complex.norm_I,one_mul]
  refine ⟨leg,?_⟩
  have hy : ‖C-B‖ = Real.sqrt 2 * ‖B-A‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),turn]
    simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  rw [hy,leg,add_mul,one_mul]

end SquarePeg.RayTriangle
