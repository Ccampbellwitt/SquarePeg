import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SquarePeg.TurnBarrier

/-- At balance even a very uneven split has positive reconstruction height.
Here u is the minimum squared radius and w is the squared radial width. -/
theorem height_margin (u w m n p r : ℝ)
    (hu : 0 < u) (hwidth : w^2 < 4*u*(u+w))
    (hm : u ≤ m) (hm' : m ≤ u+w) (hn : u ≤ n) (hn' : n ≤ u+w)
    (hp : u ≤ p) (hr : u ≤ r) (h : m+n = p+r) :
    (m-n)^2 < 4*p*r := by
  have aux : ∀ d : ℝ, 0 ≤ d → d ≤ w → 2*u+d ≤ p+r → d^2 < 4*p*r := by
    intro d hd hdw hs
    have base : u*(u+d) ≤ p*r := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hr),
        mul_le_mul_of_nonneg_left hs hu.le]
    by_cases hsmall : d ≤ 4*u
    · nlinarith [mul_le_mul_of_nonneg_right hsmall hd, sq_pos_of_pos hu]
    · have hh : 0 ≤ (w-d)*(w+d-4*u) := mul_nonneg (by linarith) (by linarith)
      nlinarith
  rcases le_total n m with hnm | hmn
  · exact aux (m-n) (by linarith) (by linarith) (by linarith)
  · rw [show (m-n)^2 = (n-m)^2 by ring]
    exact aux (n-m) (by linarith) (by linarith) (by linarith)

/-- The two mixed side classes cannot both have zero degree. -/
theorem mixed_degree (d01 d10 d11 : ℤ)
    (cycle : (d10+d11)+(d01+d11) = 1) :
    d10 ≠ 0 ∨ d01 ≠ 0 := by omega

end SquarePeg.TurnBarrier

namespace SquarePeg.TurnBarrier

/-- On either side of a valley, the upward jump charge goes to the
neighbor facing away from the minimum. At a minimum both can contribute. -/
def jumpCharge (l x r : ℝ) : ℝ := max (l-x) 0 + max (r-x) 0

/-- Telescope the directed charges across a list of consecutive turns. -/
def charges (l b : ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => jumpCharge l x (xs.headD b) + charges x b xs

def variation (l b : ℝ) : List ℝ → ℝ
  | [] => |b-l|
  | x :: xs => |x-l| + variation x b xs

theorem charge_identity (xs : List ℝ) (l b : ℝ) :
    max (xs.headD b - l) 0 + charges l b xs + max ((xs.getLast?.getD l) - b) 0 =
      variation l b xs := by
  induction xs generalizing l with
  | nil =>
    simp only [List.headD, List.getLast?_nil, Option.getD_none, charges, variation]
    rcases le_total l b with h|h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
      ring
  | cons x xs ih =>
    have hlast : ((x :: xs).getLast?.getD l) = xs.getLast?.getD x := by
      cases xs <;> simp [List.getLast?_eq_getLast]
    rw [hlast, charges, variation]
    have pair : max (x-l) 0 + max (l-x) 0 = |x-l| := by
      rcases le_total l x with h|h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
        ring
    simp only [List.headD, jumpCharge] at *
    linarith [ih x]

end SquarePeg.TurnBarrier
