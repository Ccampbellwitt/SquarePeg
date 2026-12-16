import SquarePeg.ExteriorFlags
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-!
# Lifts and carries for the exact selector

The four successive chord labels correspond to PC, CD, DB, BP,
in that order. One positive deletion has g(C,B)=g(C,D)+g(D,B).
The swap identities below are evaluated on the boundary of the
exterior chart, where P is also a curve point.
-/
namespace SquarePeg.ExteriorFlags

/-- Sum the two genuine crossing labels. This formula also holds on
the zero-depth face, where the labels are defined by angular lifts. -/
theorem sum_labels (pc pd pb cd cb bc bd db dc g h : ℝ)
    (sc : bc = cb + 1/2 - (g+h))
    (sd : bd = db + 1/2 - h)
    (sr : dc = cd + 1/2 - g) :
    (pb-pd-cb+cd) + (pd-pc-bd+bc) = (pb-pc-1/4) + (dc-db-1/4) := by
  linarith

/-- Sum of four integer labels in any cyclic order. -/
theorem cyclic_sum {a b c d N : ℤ} {A B C D g h i j : ℝ}
    (h₀ : (a:ℝ) = A-B+1/4-g) (h₁ : (b:ℝ) = B-C+1/4-h)
    (h₂ : (c:ℝ) = C-D+1/4-i) (h₃ : (d:ℝ) = D-A+1/4-j)
    (total : g+h+i+j = N) : a+b+c+d = 1-N := by
  have e : (a:ℝ) + b + c + d = 1 - N := by linarith
  exact_mod_cast e

theorem chart {l m r N : ℤ} {pc cd db bp pb dc g h i j : ℝ}
    (left : (l:ℝ) = bp-pc+1/4-j) (middle : (m:ℝ) = pc-cd+1/4-g)
    (right : (r:ℝ) = cd-db+1/4-h)
    (swap₁ : pb = bp+1/2-j) (swap₂ : dc = cd+1/2-h)
    (cg : 0 < g ∧ g < 1) (cj : 0 < j ∧ j < 1)
    (total : g+h+i+j = N) :
    (pb-pc-1/4) + (dc-db-1/4) = (l:ℝ) + r ∧
    ⌊pb-cd⌋ = l+m ∧ ⌊pb-cd+h⌋ = l+m+⌊g+h⌋ ∧
    ⌊pb-cd+(h+i)⌋ = l+m+(N-1) := by
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith [cg.1,cg.2]
  · rw [show pb-cd+h = g+h + ((l+m:ℤ):ℝ) by push_cast; linarith,
      Int.floor_add_intCast, add_comm]
  · apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith [cj.1,cj.2]

/-- The carry in the diagonal lift records exactly whether the middle
parameter occurs on the open positive arc between the other two. -/
theorem carry (g h : ℝ) (cg : 0 < g ∧ g < 1) (ch : 0 < h ∧ h < 1)
    (distinct : g+h ≠ 1) :
    (g+h < 1 ∧ ⌊g+h⌋ = 0) ∨ (1 < g+h ∧ ⌊g+h⌋ = 1) := by
  rcases lt_or_gt_of_ne distinct with e | e
  · exact .inl ⟨e,Int.floor_eq_iff.mpr (by simp only [Int.cast_zero]; constructor <;>
      linarith [cg.1,ch.1])⟩
  · exact .inr ⟨e,Int.floor_eq_iff.mpr (by simp only [Int.cast_one]; constructor <;>
      linarith [cg.2,ch.2])⟩

end SquarePeg.ExteriorFlags
