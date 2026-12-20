import SquarePeg.EncounterSegment

/-! A strict common angle level on one whole half of the scale band. -/
noncomputable section
namespace SquarePeg.Encounter
open Set Real
open scoped ComplexConjugate unitInterval

def P : ℂ := 1 + Complex.I

def Half (R : ℂ) (b : ℝ) : Prop := (0 < b ∧ ‖R‖ ≤ 1) ∨ (b < 0 ∧ 1 ≤ ‖R‖)

theorem im_R (R : ℂ) :
    (cross P (P*R) R).im = ‖R‖^2 - (R.re+R.im) := by
  simp [cross,P,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem im_C (R : ℂ) :
    (cross P (P*R) Complex.I).im = 1 - (R.re+R.im) := by
  simp [cross,P,Complex.mul_re,Complex.mul_im]
  ring

theorem unit_end {R : ℂ} (u : ‖R‖^2 = 1) (a : R.re+R.im = 1) :
    R = 1 ∨ R = Complex.I := by
  rw [Complex.sq_norm,Complex.normSq_apply] at u
  have z : R.re * R.im = 0 := by nlinarith [congrArg (fun x : ℝ => x*x) a]
  rcases mul_eq_zero.mp z with h|h
  · right; apply Complex.ext <;> simp <;> linarith
  left; apply Complex.ext <;> simp <;> linarith

private theorem left_re {z : ℂ} (n : ‖z‖ ≤ 1) (e : z ≠ 1) : (z-1).re < 0 := by
  simp only [Complex.sub_re,Complex.one_re]
  have a := Complex.re_le_norm z
  by_contra! h
  have r : z.re = 1 := by linarith
  have b : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
  rw [Complex.sq_norm,Complex.normSq_apply,r] at b
  apply e
  apply Complex.ext <;> simp [r]
  nlinarith

namespace Readings

variable {X : Type*} [MetricSpace X] {t : X → I} {z w : X → ℂ}
    (l : Readings t z w)

theorem size (x : l.band) : 1/4 < |l.b x| ∧ 1/4 < |l.c x| := by
  have u : ‖w x‖ ≤ 1 := by
    have m := x.property.1.1
    have k := l.norm_pair x
    nlinarith [norm_nonneg (w x)]
  exact ⟨(Spin.of_bearing (l.lb x)).large (left_re x.property.1.2 (l.miss x).1),
    (Spin.of_bearing (l.lc x)).large (left_re u (l.miss x).2)⟩

/-- One half-integer strictly between the endpoint readings can be
used on both arcs. Other levels may also occur. -/
theorem common_level (x : l.band) {R : ℂ} (nr : R ≠ 1) (nc : R ≠ Complex.I)
    {g h : ℝ} (eg : Spin (cross P (P*R) R) g)
    (eh : Spin (cross P (P*R) Complex.I) h)
    (diff : g-h = l.b x + l.c x) (side : Half R (l.b x)) :
    ∃ n : ℤ, (g < 1/2+n ∧ 1/2+(n:ℝ) < h) ∨ (h < 1/2+n ∧ 1/2+(n:ℝ) < g) := by
  obtain ⟨a,b⟩ := l.size x
  have fail (s : ‖R‖^2 = 1) (e : R.re+R.im = 1) : False := (unit_end s e).elim nr nc
  by_contra no
  rcases side with ⟨i,j⟩|⟨i,j⟩
  · have k := pos_of_mul_pos_right (l.sign x) i.le
    rw [abs_of_pos i] at a
    rw [abs_of_pos k] at b
    obtain ⟨m,v⟩ := eh.cut eg (by linarith) (by
      rintro ⟨n,d⟩; exact no ⟨n,.inr d⟩)
    rw [im_R] at v
    rw [im_C] at m
    have l2 : ‖R‖^2 ≤ 1 := by nlinarith [norm_nonneg R]
    exact fail (by linarith) (by linarith)
  · have k := neg_of_mul_pos_right (l.sign x) i.le
    rw [abs_of_neg i] at a
    rw [abs_of_neg k] at b
    obtain ⟨v,m⟩ := eg.cut eh (by linarith) (by
      rintro ⟨n,d⟩; exact no ⟨n,.inl d⟩)
    rw [im_R] at v
    rw [im_C] at m
    have l2 : 1 ≤ ‖R‖^2 := by nlinarith
    exact fail (by linarith) (by linarith)

end Readings
end SquarePeg.Encounter
