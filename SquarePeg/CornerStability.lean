import SquarePeg.MovingVertex

/-! A linear lower bound on corner errors persists as an obstruction
to exact square contacts after a small Lipschitz displacement. -/

noncomputable section
namespace SquarePeg.CornerStability
open Support

def size (z : ℂ) := max |z.re| |z.im|

theorem nonneg (z : ℂ) : 0 ≤ size z :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem turn (z : ℂ) : size (Complex.I * z) = size z := by
  simp [size,max_comm]

theorem triangle (x y : ℂ) : size (x+y) ≤ size x + size y := by
  simp only [size,Complex.add_re,Complex.add_im]
  exact max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem sub (x y : ℂ) : size (x-y) ≤ size x + size y := by
  simpa [sub_eq_add_neg,size] using triangle x (-y)

def error (B U P Q : ℂ) :=
  max (size (P - first B U)) (size (Q - second B U))

private theorem one_corner {B U R X : ℂ} {h : ℂ → ℂ} {ε : ℝ}
    (eq : X + h X = R + h R + Complex.I * ((U + h U) - (B + h B)))
    (lip : size (h X - h R) ≤ ε * size (X - R))
    (base : size (h U - h B) ≤ ε * size (U - B)) (pos : 0 ≤ ε) :
    size (X - (R + Complex.I * (U-B))) ≤
      ε * (size (X - (R + Complex.I * (U-B))) + 2 * size (U-B)) := by
  have e : X - (R + Complex.I * (U-B)) =
      Complex.I * (h U - h B) - (h X - h R) := by linear_combination eq
  have a := sub (Complex.I * (h U - h B)) (h X - h R)
  rw [← e,turn] at a
  have b := triangle (X - (R + Complex.I * (U-B))) (Complex.I * (U-B))
  rw [show X - (R + Complex.I * (U-B)) + Complex.I * (U-B) = X-R by ring,turn] at b
  linarith [mul_le_mul_of_nonneg_left b pos]

theorem obstruction {B U P Q : ℂ} {h : ℂ → ℂ} {ε C : ℝ}
    (margin : size (U-B) ≤ C * error B U P Q)
    (pos : 0 ≤ ε) (small : ε * (1 + 2*C) < 1)
    (lu : size (h U - h B) ≤ ε * size (U-B))
    (lp : size (h P - h B) ≤ ε * size (P-B))
    (lq : size (h Q - h U) ≤ ε * size (Q-U))
    (ep : P + h P = first (B + h B) (U + h U))
    (eq : Q + h Q = second (B + h B) (U + h U)) : U = B := by
  have p := one_corner (R := B) ep lp lu pos
  have q := one_corner (R := U) eq lq lu pos
  have bound : error B U P Q ≤ ε * (error B U P Q + 2 * size (U-B)) := by
    unfold error
    rcases le_total (size (P - first B U)) (size (Q - second B U)) with h|h
    · rw [max_eq_right h]
      exact q
    · rw [max_eq_left h]
      exact p
  have low : 0 ≤ error B U P Q := (nonneg _).trans (le_max_left _ _)
  have z : error B U P Q = 0 := by
    refine le_antisymm (le_of_not_gt fun hg => ?_) low
    linarith [mul_le_mul_of_nonneg_left margin pos,mul_lt_mul_of_pos_right small hg]
  rw [z,mul_zero] at margin
  obtain ⟨r,i⟩ := max_le_iff.mp margin
  exact sub_eq_zero.mp (Complex.ext (abs_nonpos_iff.mp r) (abs_nonpos_iff.mp i))

end SquarePeg.CornerStability
